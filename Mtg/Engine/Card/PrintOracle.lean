import Mtg.Engine.Card.Token
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.ActivatedAbility
import Mtg.Engine.Card.TriggeredAbility
import Mtg.Engine.Card.StaticAbility

/-!
# Unified Canonical `ToOracle` Printer (`Token`, `Instruction`, `Effect`, Abilities)

Consolidates all `Ability`-layer `ToOracle` rendering previously spread across
`Token.lean`, `Effect.lean`, `ActivatedAbility.lean`, `TriggeredAbility.lean`,
and `StaticAbility.lean` into one mutual printer module imported only by
`CardDef.lean` / `Card.lean` (removing printers from the `Parser/*` import path).
-/

namespace Mtg.Engine

/-! ### 1. Non-Mutual Instruction Printing Helpers -/

private def applyCap (ctx : PrintCtx) (s : String) : String :=
  if ctx.capitalize then capitalizeAscii s else s

private def printCountInt (v : ValueExpr) : Option Nat :=
  match v with
  | .const n => if n >= 0 then some n.toNat else none
  | _ => none

private def printVal (ctx : PrintCtx) : ValueExpr → String
  | .const n => toString n
  | .chosenX => "X"
  | .eventAmount => "that much"
  | v => toOracleStr v { ctx with capitalize := false }

private def printSlotRef (targets : TargetSpec) (i : Nat) (fallback : String) : String :=
  let s0 := targets.announcedSlotNoun i
  let s :=
    if !s0.isEmpty && i == 1 &&
        targets.crossSlotConstraints.any (fun c => c.relation == .distinct && c.slots == #[0, 1]) &&
        !(s0.map Char.toLower).startsWith "a second " then
      if (s0.map Char.toLower).startsWith "up to one " then
        s!"up to one other {(s0.drop 10).copy}"
      else
        s!"a second {s0}"
    else s0
  if !s.isEmpty then s else fallback

private partial def printObjRef (ctx : PrintCtx) (targets : TargetSpec) (o : ObjectExpr)
    (anaphor0 : Array Nat := #[]) : String :=
  match o with
  | .this => ctx.selfRef
  | .target i =>
    if anaphor0.contains i then "it"
    else printSlotRef targets i (if i == 0 then "target permanent" else s!"target {i + 1}")
  | .allTargets =>
    if anaphor0.contains 0 then "them"
    else if !targets.isEmpty then targets.noun else "those targets"
  | .attachedHost => "enchanted creature"
  | .triggerSubject => "that permanent"
  | .targetsOf s => s!"objects targeted by {printObjRef ctx targets s anaphor0}"
  | .stepObjects v => if v.idx == 0 then "those cards" else s!"the objects from step {v.idx}"
  | .linkedExile src => s!"a card exiled with {printObjRef ctx targets src anaphor0}"
  | .costPaidObjects => "those exiled cards"
  | .topOfLibrary who n =>
    let whoS :=
      match who with
      | .you => "your"
      | .target i =>
        let pS := if anaphor0.contains i then "that player" else printSlotRef targets i "target player"
        s!"{pS}'s"
      | _ => s!"{toOracleStr who { ctx with capitalize := false }}'s"
    match printCountInt n with
    | some 1 => s!"the top card of {whoS} library"
    | some k => s!"the top {k} cards of {whoS} library"
    | none => s!"the top {printVal ctx n} cards of {whoS} library"
  | .filter objs pred =>
    let base := printObjRef ctx targets objs anaphor0
    let pStr := toOracleStr pred { ctx with capitalize := false }
    s!"{base} matching {pStr}"
  | .extremum dir metric among =>
    let dStr := match dir with | .max => "greatest" | .min => "least"
    let mStr := metric.oracleWord
    s!"the {dStr} {mStr} among {printObjRef ctx targets among anaphor0}"
  | .union xs =>
    String.intercalate " and " (xs.toList.map fun x => printObjRef ctx targets x anaphor0)
  | .diff a b =>
    s!"{printObjRef ctx targets a anaphor0} other than {printObjRef ctx targets b anaphor0}"
  | .inZones { zones := #[.hand], owner := .ofPlayer (.target i) } pred =>
    let pS := toOracleStr pred { ctx with capitalize := false }
    let whoS := if anaphor0.contains i then "that player's" else s!"{printSlotRef targets i "target player"}'s"
    if pred == .anyObject then s!"card in {whoS} hand"
    else if pS.endsWith " card" then s!"{pS} in {whoS} hand"
    else s!"{pS} card in {whoS} hand"
  | .inZones { zones := #[.graveyard], owner := .ofPlayer (.target i) } pred =>
    let gyS :=
      if anaphor0.contains i then "that player's graveyard"
      else
        let slotS := printSlotRef targets i "target player"
        if slotS.endsWith "s" then s!"{slotS}' graveyards" else s!"{slotS}'s graveyard"
    if pred == .anyObject then s!"all cards from {gyS}"
    else
      let pS := toOracleStr pred { ctx with capitalize := false }
      if pS.endsWith " card" then s!"{pS} in {gyS}"
      else s!"{pS} card in {gyS}"
  | o => toOracleStr o { ctx with capitalize := false }

private def printEachObj (ctx : PrintCtx) (targets : TargetSpec) (o : ObjectExpr)
    (anaphor0 : Array Nat := #[]) : String :=
  match o with
  | .inZones zs pred =>
    let s := toOracleStr (ObjectExpr.inZones zs pred) { ctx with plural := false, capitalize := false }
    let s := if s.startsWith "another " then "other " ++ (s.drop 8).copy else s
    s!"each {s}"
  | .allTargets =>
    if anaphor0.contains 0 then "each of them"
    else if targets.slots.size == 1 && targets.slots[0]!.count != .exact 1 then
      s!"each of {targets.noun}"
    else printObjRef ctx targets .allTargets anaphor0
  | o => printObjRef ctx targets o anaphor0

private def printPlayerRef (ctx : PrintCtx) (targets : TargetSpec) (p : PlayerExpr)
    (anaphor0 : Array Nat := #[]) : String :=
  match p with
  | .you => "you"
  | .activePlayer => "the active player"
  | .defendingPlayer => "defending player"
  | .monarch => "the monarch"
  | .target i => if anaphor0.contains i then "that player" else printSlotRef targets i "target player"
  | .controllerOf (.target 0) => "its controller"
  | .controllerOf .triggerSubject => "its controller"
  | .controllerOf obj => s!"{printObjRef ctx targets obj anaphor0}'s controller"
  | .ownerOf (.target i) =>
    if anaphor0.contains i then "its owner"
    else s!"the owner of {printSlotRef targets i "target permanent"}"
  | .ownerOf .triggerSubject => "its owner"
  | .ownerOf obj => s!"{printObjRef ctx targets obj anaphor0}'s owner"
  | .triggerPlayer .giftOpponent => "the opponent who was promised a gift"
  | .triggerPlayer .controllerOfSubject => "its controller"
  | .triggerPlayer .ownerOfSubject => "its owner"
  | .triggerPlayer _ => "that player"
  | .stepPlayers v => if v.idx == 0 then "that player" else s!"the player from step {v.idx}"
  | .matching .opponent .any => "each opponent"
  | .matching .anyPlayer .any => "each player"
  | p => toOracleStr p { ctx with capitalize := false }

private def printPossessivePlayer (ctx : PrintCtx) (targets : TargetSpec) (p : PlayerExpr)
    (anaphor0 : Array Nat := #[]) : String :=
  match p with
  | .you => "your"
  | p => s!"{printPlayerRef ctx targets p anaphor0}'s"

private def printObjectMetric : ObjectMetric → String
  | .one => "count"
  | .stat s => s.oracleWord
  | .counterCount none => "counters"
  | .counterCount (some k) => s!"{k.oracleName} counters"
  | .colorCount => "colors"
  | .name => "names"

private def printExprCount (ctx : PrintCtx) : ExprCountRange → String
  | .exact v =>
    match printCountInt v with
    | some 1 => "a"
    | some n => englishNumber n
    | none => printVal ctx v
  | .upTo v =>
    match printCountInt v with
    | some n => s!"up to {englishNumber n}"
    | none => s!"up to {printVal ctx v}"
  | .between lo hi =>
    s!"{printVal ctx lo} to {printVal ctx hi}"
  | .anyNumber => "any number of"

private def printDestOwner (ctx : PrintCtx) (targets : TargetSpec) : DestOwnerSpec → String
  | .controller => "your"
  | .owner => "its owner's"
  | .player w => printPossessivePlayer ctx targets w

private def printDestZone (ctx : PrintCtx) (targets : TargetSpec) (dest : DestZoneSpec)
    (anaphor0 : Array Nat := #[]) : String :=
  match dest with
  | .battlefield .controller => "onto the battlefield under your control"
  | .battlefield .owner => "onto the battlefield under its owner's control"
  | .battlefield (.player w) => s!"onto the battlefield under {printPossessivePlayer ctx targets w anaphor0} control"
  | .graveyard => "into its owner's graveyard"
  | .hand .controller => "into your hand"
  | .hand .owner => "into its owner's hand"
  | .hand (.player w) => s!"into {printPossessivePlayer ctx targets w anaphor0} hand"
  | .exile => "into exile"
  | .library whose pos opt =>
    let ownerP := printDestOwner ctx targets whose
    if opt then
      match pos with
      | .fromTop (.const 1) => s!"second from the top or on the bottom of {ownerP} library"
      | .fromTop (.const 2) => s!"third from the top or on the bottom of {ownerP} library"
      | _ => s!"on {ownerP} choice of the top or bottom of {ownerP} library"
    else
      match pos with
      | .top => s!"on top of {ownerP} library"
      | .bottom => s!"on the bottom of {ownerP} library"
      | .bottomRandom => s!"on the bottom of {ownerP} library in a random order"
      | .fromTop v => s!"{printVal ctx v} from the top of {ownerP} library"
      | .shuffledIn => s!"into {ownerP} library, then shuffle"

private def printGrantPlayPerm (ctx : PrintCtx) (targets : TargetSpec) (objStr : String)
    (perm : GrantPlayPermSpec) (anaphor0 : Array Nat := #[]) : String :=
  let durS := toOracleStr perm.duration { ctx with capitalize := false }
  let verb := if perm.landsAllowed then "play" else "cast"
  let noun :=
    match perm.filter? with
    | some p => s!"{toOracleStr p { ctx with capitalize := false }} {if perm.landsAllowed then "cards" else "spells"} from among {objStr}"
    | none => objStr
  let countS :=
    match perm.maxCasts? with
    | some n => s!"up to {englishNumber n} of "
    | none => ""
  let mvS :=
    match perm.maxTotalManaValue? with
    | some v => s!" with total mana value {printVal ctx v} or less"
    | none => ""
  let payS :=
    if perm.freeCast then " without paying their mana costs"
    else if perm.payLifeInsteadOfMana then " by paying life equal to their mana value rather than paying their mana cost"
    else if perm.anyManaColor || perm.anyManaType then ", and mana of any type can be spent to cast them"
    else ""
  let taxS :=
    if perm.extraGenericCost > 0 then s!". A spell cast this way costs \{{perm.extraGenericCost}} more to cast"
    else ""
  let fbS := if perm.asFlashback then " (with flashback)" else ""
  let copyPfx := if perm.copyAndCast then s!"copy {objStr}. " else ""
  let nowS := if perm.castNow then " now" else s!" {durS}"
  let exS := if perm.exileOnResolveInstead then ". If a spell cast this way would be put into a graveyard, exile it instead" else ""
  let condS :=
    match perm.condition? with
    | some c => s!" if {toOracleStr c { ctx with capitalize := false }}"
    | none => ""
  let whoS :=
    match perm.beneficiary? with
    | some p => printPlayerRef ctx targets p anaphor0
    | none => "you"
  s!"{copyPfx}{whoS} may {verb} {countS}{noun}{mvS}{nowS}{payS}{fbS}{condS}{taxS}{exS}"

private def printTypeSetMod (m : TypeSetMod) : String :=
  let sups := m.supertypes.toList.map Supertype.englishName
  let subs := m.subtypes.toList.map CardSubtype.englishName
  let tys := m.types.toList.map CardType.oracleWord
  let words := String.intercalate " " (sups ++ subs ++ tys)
  match m.mode with
  | .add | .addDedup => s!"{words} in addition to its other types"
  | .set => words
  | .setAndKeepNoncreatureSubtypes => s!"{words} (loses other creature types)"

private def printMoveSuffix (ctx : PrintCtx) (targets : TargetSpec) (mods : MoveMods)
    (anaphor0 : Array Nat := #[]) : String := Id.run do
  let mut parts : List String := []
  if mods.tapped then parts := parts ++ ["tapped"]
  if mods.attacking then parts := parts ++ ["and attacking"]
  if mods.goaded then parts := parts ++ ["goaded"]
  if mods.enterFaceDown then parts := parts ++ ["face down"]
  if mods.enterAsManifest then parts := parts ++ ["manifested"]
  if mods.assimilateOnEnter then parts := parts ++ ["assimilated"]
  if mods.cantBeRegenerated then parts := parts ++ [". It can't be regenerated"]
  if mods.mayTransformOnEnter then parts := parts ++ ["transformed"]
  if let some host := mods.attachTo? then
    parts := parts ++ [s!"attached to {printObjRef ctx targets host}"]
  for (k, v) in mods.enterCounters do
    let cnt := match printCountInt v with | some n => k.countersPhrase n | none => s!"{printVal ctx v} {k.oracleName} counters"
    parts := parts ++ [s!"with {cnt} on it"]
  for (pred, k, v) in mods.enterCountersIf do
    let cnt := match printCountInt v with | some n => k.countersPhrase n | none => s!"{printVal ctx v} {k.oracleName} counters"
    let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
    parts := parts ++ [s!"with {cnt} on it if it's {indefinite pS} {pS}"]
  if let some tm := mods.enterTypeMod? then
    parts := parts ++ [s!"as {printTypeSetMod tm}"]
  if let some pt := mods.enterAsPredefined? then
    parts := parts ++ [s!"as a {pt.oracleNoun}"]
  if !mods.enterKeywords.isEmpty then
    parts := parts ++ [s!"with {KeywordAbility.joinedAnd mods.enterKeywords}"]
  if mods.enterLoseAllAbilities then
    parts := parts ++ ["with no abilities"]
  if mods.exileUntilSourceLeaves then
    parts := parts ++ [s!"until {ctx.selfRef} leaves the battlefield"]
  if mods.linkToSource then
    parts := parts ++ [s!"linked to {ctx.selfRef}"]
  if let some dr := mods.delayedReturn? then
    let drS := match dr with
      | .immediately tap u =>
        s!". Return it {printDestZone ctx targets (.battlefield u)}{if tap then " tapped" else ""}"
      | .atNextEndStep tap u =>
        s!". Return it {printDestZone ctx targets (.battlefield u)}{if tap then " tapped" else ""} at the beginning of the next end step"
      | .returnThenExileAtEndStep tap u =>
        s!". Return it {printDestZone ctx targets (.battlefield u)}{if tap then " tapped" else ""}, then exile it at the beginning of the next end step"
      | .returnIfThenExileAtEndStep cond tap u =>
        s!". If it is {toOracleStr cond { ctx with capitalize := false }}, return it {printDestZone ctx targets (.battlefield u)}{if tap then " tapped" else ""}, then exile it at the beginning of the next end step"
    parts := parts ++ [drS]
  if let some gp := mods.grantPlayPerm? then
    parts := parts ++ [s!". {capitalizeAscii (printGrantPlayPerm ctx targets "those cards" gp anaphor0)}"]
  if mods.shuffleAfter then
    parts := parts ++ [", then shuffle"]
  if parts.isEmpty then ""
  else
    let joined := String.intercalate " " parts
    if joined.startsWith "." || joined.startsWith "," then joined else s!" {joined}"

private def printMoveChoice (ctx : PrintCtx) (targets : TargetSpec) (ch : MoveChoiceSpec) : String :=
  let chooserS := match ch.chooser with
    | .controller => ""
    | .owner => "its owner chooses "
    | .player w => s!"{printPlayerRef ctx targets w} chooses "
  let cntS := printExprCount ctx ch.count
  let filterS := match ch.filter? with
    | some p => s!" {toOracleStr p { ctx with capitalize := false }}"
    | none => ""
  let gcS := match ch.groupConstraint? with
    | some (.totalManaValueAtMost cap) => s!" with total mana value {printVal ctx cap} or less"
    | some .distinctControllers => " with different controllers"
    | some .distinctNames => " with different names"
    | some .distinctCardTypes => " of each card type"
    | some (.shareCharacteristic c) => s!" sharing {reprStr c}"
    | none => ""
  let invS := if ch.invertSelection then " (move the rest)" else ""
  let randS := if ch.atRandom then " at random" else ""
  let revS := if ch.revealFirst then " (reveal first)" else ""
  let unlessS := match ch.unlessMatching? with
    | some p => s!" unless you discard {toOracleStr p { ctx with capitalize := false }}"
    | none => ""
  let extS := match ch.extremeMetric? with
    | some (true, m) => s!" with greatest {printObjectMetric m}"
    | some (false, m) => s!" with least {printObjectMetric m}"
    | none => ""
  s!"{chooserS}{cntS}{filterS}{gcS}{extS}{randS}{revS}{invS}{unlessS}"

private def printMoveZone (ctx : PrintCtx) (targets : TargetSpec)
    (objs : ObjectExpr) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods)
    (anaphor0 : Array Nat := #[]) : String :=
  let subj := printObjRef ctx targets objs anaphor0
  let sfx := printMoveSuffix ctx targets mods anaphor0
  let base :=
    match verb, dest with
    | .destroy, .graveyard =>
      match mods.choice? with
      | some ch => s!"destroy {printMoveChoice ctx targets ch} among {subj}{sfx}"
      | none => s!"destroy {subj}{sfx}"
    | .exile, .exile =>
      match mods.choice? with
      | some ch =>
        let revealOppHand? : Option String :=
          if ch.revealFirst then
            match objs with
            | .inZones { zones := #[.hand], owner := .ofPlayer who } pred =>
              if who != .you then
                let pS := toOracleStr pred { ctx with capitalize := false }
                let cardS :=
                  if pred == .anyObject then "a card"
                  else if pS.endsWith " card" then s!"{indefinite pS} {pS}"
                  else s!"{indefinite pS} {pS} card"
                some s!"{printPlayerRef ctx targets who anaphor0} reveals their hand. You choose {cardS} from it. Exile that card{sfx}"
              else none
            | _ => none
          else none
        match revealOppHand? with
        | some s => s
        | none => s!"exile {printMoveChoice ctx targets ch} from {subj}{sfx}"
      | none => s!"exile {subj}{sfx}"
    | .returnToHand, .hand .owner =>
      match mods.choice? with
      | some ch => s!"return {printMoveChoice ctx targets ch} from {subj} to its owner's hand{sfx}"
      | none => s!"return {subj} to its owner's hand{sfx}"
    | .returnToHand, .hand .controller =>
      let altDom? : Option (Condition × TargetDomain) :=
        targets.slots[0]?.bind (·.altDomainIf?)
      match objs, mods.choice?, altDom? with
      | .target 0, none, some (.castPred (.wasKicked .this), .object _ altPred) =>
        let altS := toOracleStr altPred { ctx with plural := true, capitalize := false }
        s!"choose {subj}. If this spell was kicked, instead choose any number of target {altS}. Return it to your hand{sfx}"
      | _, some ch, _ => s!"return {printMoveChoice ctx targets ch} from {subj} to your hand{sfx}"
      | _, none, _ => s!"return {subj} to your hand{sfx}"
    | .returnToHand, .hand (.player w) =>
      s!"return {subj} to {printPossessivePlayer ctx targets w} hand{sfx}"
    | .sacrifice, .graveyard =>
      match mods.choice? with
      | some ch =>
        match ch.chooser with
        | .player w =>
          let whoS := printPlayerRef ctx targets w anaphor0
          let verbS := if w == .you then "sacrifice" else "sacrifices"
          let fS := match ch.filter? with
            | some p => toOracleStr p { ctx with capitalize := false }
            | none => subj
          let extS := match ch.extremeMetric? with
            | some (true, m) => s!" with the greatest {printObjectMetric m}"
            | some (false, m) => s!" with the least {printObjectMetric m}"
            | none => ""
          s!"{whoS} {verbS} {printExprCount ctx ch.count} {fS}{extS}{sfx}"
        | _ => s!"sacrifice {printMoveChoice ctx targets ch} among {subj}{sfx}"
      | none => s!"sacrifice {subj}{sfx}"
    | .discard, .graveyard =>
      match mods.choice? with
      | some ch =>
        let revealOppHand? : Option String :=
          if ch.revealFirst then
            match objs with
            | .inZones { zones := #[.hand], owner := .ofPlayer who } pred =>
              if who != .you then
                let pS := toOracleStr pred { ctx with capitalize := false }
                let cardS :=
                  if pred == .anyObject then "a card"
                  else if pS.endsWith " card" then s!"{indefinite pS} {pS}"
                  else s!"{indefinite pS} {pS} card"
                some s!"{printPlayerRef ctx targets who anaphor0} reveals their hand. You choose {cardS} from it. That player discards that card{sfx}"
              else none
            | _ => none
          else none
        match revealOppHand? with
        | some s => s
        | none =>
          let whoPfx :=
            match ch.chooser with
            | .controller => ""
            | .owner => "its owner "
            | .player .you => ""
            | .player w => s!"{printPlayerRef ctx targets w anaphor0} "
          let discVerb := if whoPfx.isEmpty then "discard" else "discards"
          let cardsS :=
            match ch.count, ch.filter? with
            | .exact v, none =>
              match printCountInt v with
              | some n => cardPhrase n
              | none => s!"{printVal ctx v} cards"
            | _, some p => s!"{printExprCount ctx ch.count} {toOracleStr p { ctx with capitalize := false }} card"
            | _, none => s!"{printExprCount ctx ch.count} cards"
          let randS := if ch.atRandom then " at random" else ""
          let revS := if ch.revealFirst then " (reveal hand)" else ""
          let unlessS := match ch.unlessMatching? with
            | some p =>
              let pS := toOracleStr p { ctx with capitalize := false }
              let cardS := if pS.endsWith " card" then s!"{indefinite pS} {pS}" else s!"{indefinite pS} {pS} card"
              s!" unless you discard {cardS}"
            | none => ""
          s!"{whoPfx}{discVerb} {cardsS}{randS}{revS}{unlessS}{sfx}"
      | none =>
        match objs with
        | .inZones (.handOf .you) .anyObject => s!"discard your hand{sfx}"
        | .inZones (.handOf w) .anyObject => s!"{printPlayerRef ctx targets w anaphor0} discards their hand{sfx}"
        | _ => s!"discard {subj}{sfx}"
    | .mill, .graveyard =>
      match objs with
      | .topOfLibrary w v =>
        let cardsS := match printCountInt v with
          | some n => cardPhrase n
          | none => s!"{printVal ctx v} cards"
        match w with
        | .you => s!"mill {cardsS}{sfx}"
        | _ => s!"{printPlayerRef ctx targets w anaphor0} mills {cardsS}{sfx}"
      | _ => s!"mill {subj}{sfx}"
    | .put, .battlefield _ =>
      if mods.enterAsManifest then
        match objs with
        | .topOfLibrary w (.const 1) =>
          if w == .you then "manifest the top card of your library"
          else s!"{printPlayerRef ctx targets w anaphor0} manifests the top card of their library"
        | _ => s!"manifest {subj}"
      else
        let destS := printDestZone ctx targets dest
        let altDom? : Option (Condition × TargetDomain) :=
          targets.slots[0]?.bind (·.altDomainIf?)
        match objs, mods.choice?, altDom? with
        | .target 0, none, some (.castPred (.teamworkPaid .this), altDom) =>
          let altTargets : TargetSpec :=
            { targets with slots := targets.slots.set! 0 { targets.slots[0]! with domain := altDom, altDomainIf? := none } }
          s!"choose {printSlotRef targets 0 "target card"}. If this spell was cast using teamwork, instead choose {printSlotRef altTargets 0 "target card"}. Return the chosen card {destS}{sfx}"
        | _, some ch, _ => s!"put {printMoveChoice ctx targets ch} from {subj} {destS}{sfx}"
        | _, none, _ => s!"return {subj} {destS}{sfx}"
    | .put, .library whose pos opt =>
      let destS := printDestZone ctx targets (.library whose pos opt)
      match mods.choice? with
      | some ch => s!"put {printMoveChoice ctx targets ch} from {subj} {destS}{sfx}"
      | none =>
        if opt && pos == .top then s!"{subj}'s owner puts it on their choice of the top or bottom of their library{sfx}"
        else if opt then s!"{subj}'s owner puts it {destS}{sfx}"
        else s!"put {subj} {destS}{sfx}"
    | .put, .hand _ | .put, .graveyard =>
      let destS := printDestZone ctx targets dest
      match mods.choice?, objs with
      | some { chooser := .controller, count := .exact (.const 1), .. }, .linkedExile _ =>
        s!"put {subj} {destS}{sfx}"
      | some ch, _ => s!"put {printMoveChoice ctx targets ch} from {subj} {destS}{sfx}"
      | none, _ => s!"put {subj} {destS}{sfx}"
    | .shuffleIntoLibrary, _ => s!"shuffle {subj} into its owner's library{sfx}"
    | _, _ => s!"move {subj} {printDestZone ctx targets dest}{sfx}"
  applyCap ctx base

private def printEnterMods (ctx : PrintCtx) (targets : TargetSpec) (mods : EnterMods) : String := Id.run do
  let mut parts : List String := []
  match mods.attacking, mods.attackingPlayer? with
  | _, some pe =>
    parts := parts ++ [s!"attacking {printPlayerRef ctx targets pe} or a planeswalker they control"]
  | true, none => parts := parts ++ ["attacking"]
  | false, none => pure ()
  if mods.goaded then parts := parts ++ ["goaded"]
  if let some host := mods.attachTo? then
    parts := parts ++ [s!"attached to {printObjRef ctx targets host}"]
  for (k, v) in mods.counters do
    let cnt := match printCountInt v with | some n => k.countersPhrase n | none => s!"{printVal ctx v} {k.oracleName} counters"
    parts := parts ++ [s!"with {cnt} on it"]
  if !mods.grantKeywordsUntilEot.isEmpty then
    parts := parts ++ [s!"with {KeywordAbility.joinedAnd mods.grantKeywordsUntilEot} until end of turn"]
  if let some da := mods.delayedAction? then
    let daS := match da with
      | .sacrificeAtEndStep => ". Sacrifice them at the beginning of the next end step"
      | .exileAtEndStep => ". Exile them at the beginning of the next end step"
      | .exileAtEndOfCombat => ". Exile them at end of combat"
      | .sacrificeAtEndStepUnless c =>
        s!". Sacrifice them at the beginning of the next end step unless {toOracleStr c { ctx with capitalize := false }}"
    parts := parts ++ [daS]
  if parts.isEmpty then ""
  else
    let joined := parts.foldl (fun acc p =>
      if acc.isEmpty then p
      else if p.startsWith "." then acc ++ p
      else acc ++ " " ++ p) ""
    if joined.startsWith "." then joined else s!" {joined}"

private def printRuleMod (ctx : PrintCtx) (targets : TargetSpec)
    (dur? : Option DurationExpr := none) (r : RuleModification) (anaphor0 : Array Nat := #[]) : String :=
  match r with
  | .player r =>
    let pRef (pf : PlayerFilter) : String :=
      match pf with
      | { relation := .anyPlayer, pred := .matchesExpr pe } => printPlayerRef ctx targets pe anaphor0
      | _ => toOracleStr pf { ctx with capitalize := false }
    match r with
    | .maxHandSize .you none => "you have no maximum hand size"
    | .maxHandSize .you (some n) => s!"your maximum hand size is {n}"
    | .maxHandSize w none => s!"{pRef w} has no maximum hand size"
    | .maxHandSize w (some n) => s!"{pRef w}'s maximum hand size is {n}"
    | .additionalLands .you 1 => "you may play an additional land this turn"
    | .additionalLands .you n => s!"you may play {englishNumber n} additional lands this turn"
    | .additionalLands w n => s!"{pRef w} may play {englishNumber n} additional land(s)"
    | .cantGainLife w => s!"{pRef w} can't gain life"
    | .cantLoseGame w => s!"{pRef w} can't lose the game"
    | .dontLoseForZeroLife w => s!"{pRef w} don't lose the game for having 0 or less life"
    | .cantWinGame w => s!"{pRef w} can't win the game"
    | .cantSacrifice w pred => s!"{pRef w} can't sacrifice {toOracleStr pred { ctx with plural := true, capitalize := false }}"
    | .cantAttack w => s!"{pRef w} can't attack"
    | .hexproof .you none => "you have hexproof"
    | .hexproof .you (some q) => s!"you have hexproof from {toOracleStr q { ctx with capitalize := false }}"
    | .hexproof w none => s!"{pRef w} has hexproof"
    | .hexproof w (some q) => s!"{pRef w} has hexproof from {toOracleStr q { ctx with capitalize := false }}"
    | .protectionFrom w q => s!"{pRef w} has protection from {toOracleStr q { ctx with capitalize := false }}"
    | .cantCastSpells w p =>
      let wS := if w == .any then "players" else pRef w
      if p == .all #[] || p == .isKind .spell then s!"{wS} can't cast spells"
      else s!"{wS} can't cast {toOracleStr p { ctx with capitalize := false }} spells"
    | .activateAsThoughHaste _ sc => s!"activate abilities of {toOracleStr sc { ctx with capitalize := false }} as though they had haste"
    | .extraAbilityActivation tag sc n =>
      let tagS := match tag with
        | .powerUp => "power-up" | .exhaust => "exhaust" | .boast => "boast"
        | .equip _ => "equip" | .cycling _ => "cycling" | .crew _ => "crew"
        | .station => "station" | .loyalty => "loyalty"
      s!"activate {tagS} abilities of {toOracleStr sc { ctx with capitalize := false }} {n} additional time(s)"
    | .lifeTotalCantChange w => s!"{pRef w}'s life total can't change"
    | .forbidAbilityActivation w tag =>
      let tagS := match tag with
        | .powerUp => "power-up" | .exhaust => "exhaust" | .boast => "boast"
        | .equip _ => "equip" | .cycling _ => "cycling" | .crew _ => "crew"
        | .station => "station" | .loyalty => "loyalty"
      s!"{pRef w} can't activate {tagS} abilities"
    | .gainDesignation .you .citysBlessing => "you get the city's blessing"
    | .gainDesignation .you .enduringStory => "you get enduring story"
    | .gainDesignation w d => s!"{pRef w} gets {reprStr d}"
    | .controlPlayer w => s!"you control {pRef w} during their next turn"
  | .play r =>
    match r with
    | .lookAtTopOfLibrary _ true => "play with the top card of your library revealed"
    | .lookAtTopOfLibrary _ false => "you may look at the top card of your library any time"
    | .mayPlayFrom _ .graveyard (.hasType .land) true false false false false none none false _ =>
      "you may play lands from your graveyard"
    | .mayPlayFrom _ z p lands linked anyC free once z2? enterCtr? asBeam _ =>
      if asBeam then
        "each card in your graveyard has beam me up"
      else
        let zS := match z2? with | some z2 => s!"{z.englishName} or {z2.englishName}" | none => z.englishName
        let onceS := if once then "once during each of your turns, " else ""
        let ctrS := match enterCtr? with | some k => s!" (enters with {k.countersPhrase 1})" | none => ""
        s!"{onceS}you may {if lands then "play" else "cast"} {toOracleStr p { ctx with capitalize := false }} from {zS}{if linked then " exiled with this" else ""}{if anyC then " using mana of any type" else ""}{if free then " without paying their mana costs" else ""}{ctrS}"
    | .castAsThoughFlash _ p ts nth =>
      let nthS := match nth with | some n => s!" (nth={n})" | none => ""
      if ts then "you may cast this spell as though it had flash"
      else s!"you may cast {toOracleStr p { ctx with capitalize := false }} spells as though they had flash{nthS}"
    | .spellCantBeCountered none => "this spell can't be countered"
    | .spellCantBeCountered (some p) => s!"{toOracleStr p { ctx with capitalize := false }} spells can't be countered"
    | .nextSpellCantBeCountered _ p => s!"the next {toOracleStr p { ctx with capitalize := false }} spell you cast can't be countered"
    | .grantKeywordToSpells _ p kw nextOnly =>
      let kwS := KeywordAbility.toOracleStr { capitalize := false } kw
      let pS := if p == .anyObject then "" else s!"{toOracleStr p { ctx with capitalize := false }} "
      if nextOnly then s!"the next {pS}spell you cast has {kwS}"
      else s!"{pS}spells you cast have {kwS}"
    | .castRestriction c => s!"cast this spell only if {toOracleStr c { ctx with capitalize := false }}"
    | .mayBeginOnBattlefield => "you may begin the game with this card on the battlefield"
    | .canBeCommander => "this card can be your commander"
    | .activateLoyaltyAsInstant _ p => s!"you may activate loyalty abilities of {toOracleStr p { ctx with capitalize := false }} any time you could cast an instant"
  | .combat r =>
    let subjStr : StaticSubject → String
      | .self => ctx.selfRef
      | .matching f => toOracleStr f { ctx with plural := true, capitalize := false }
    match r with
    | .cantAttack s => s!"{subjStr s} can't attack"
    | .cantAttackAlone s => s!"{subjStr s} can't attack alone"
    | .cantAttackUnless s c => s!"{subjStr s} can't attack unless {toOracleStr c { ctx with capitalize := false }}"
    | .attackTax ap _ cs => s!"{toOracleStr ap { ctx with capitalize := false }} creatures can't attack you unless their controller pays {cs.toNotation}"
    | .attackPlaneswalkerTax ap pp cs => s!"{toOracleStr ap { ctx with capitalize := false }} can't attack {toOracleStr pp { ctx with capitalize := false }} unless their controller pays {cs.toNotation}"
    | .cantAttackPlayer ap _ none => s!"{toOracleStr ap { ctx with capitalize := false }} can't attack you"
    | .cantAttackPlayer ap _ (some pp) => s!"{toOracleStr ap { ctx with capitalize := false }} can't attack you or {toOracleStr pp { ctx with capitalize := false }}"
    | .attacksEachCombatIfAble s => s!"{subjStr s} attacks each combat if able"
    | .goaded s => s!"{subjStr s} is goaded"
    | .mayExertAsItAttacks s _ => s!"you may exert {subjStr s} as it attacks"
    | .attackDespiteDefender s => s!"{subjStr s} can attack as though it didn't have defender"
    | .maxAttackersPerPermanent s n => s!"no more than {n} creature(s) can attack {subjStr s} each combat"
    | .cantBlock s none => s!"{subjStr s} can't block{if dur? == some .untilEndOfTurn then " this turn" else ""}"
    | .cantBlock s (some c) => s!"{subjStr s} can't block unless {toOracleStr c { ctx with capitalize := false }}"
    | .cantBlockMatching bp ap => s!"{toOracleStr bp { ctx with capitalize := false }} can't block {toOracleStr ap { ctx with capitalize := false }}"
    | .cantBeBlocked s => s!"{subjStr s} can't be blocked"
    | .cantBeBlockedBy s bp => s!"{subjStr s} can't be blocked by {toOracleStr bp { ctx with capitalize := false }}"
    | .minBlockers s n => s!"{subjStr s} can't be blocked except by {englishNumber n} or more creatures"
    | .maxBlockers s n => s!"{subjStr s} can't be blocked by more than {englishNumber n} creature(s)"
    | .assignCombatDamageByToughness sc onlyGt =>
      s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} assign combat damage equal to toughness{if onlyGt then " if greater" else ""}"
    | .assignNegativePowerAsPositive s => s!"{subjStr s} assigns negative power as positive"
  | .trigger r =>
    match r with
    | .extraTrigger sc n _ =>
      match sc.pred with
      | .sameAs (.target i) =>
        s!"if a triggered ability of {printObjRef ctx targets (.target i) anaphor0} triggers, that ability triggers {if n == 1 then "an additional time" else s!"{englishNumber n} additional times"}"
      | _ =>
        s!"triggered abilities of {toOracleStr sc { ctx with plural := true, capitalize := false }} trigger {n} additional time(s)"
    | .suppressEnteringTriggers sc => s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} entering don't cause abilities to trigger"
  | .game r =>
    let subjStr : StaticSubject → String
      | .self => ctx.selfRef
      | .matching f => toOracleStr f { ctx with plural := true, capitalize := false }
    match r with
    | .doesntUntapDuringUntapStep s none => s!"{subjStr s} doesn't untap during its controller's untap step"
    | .doesntUntapDuringUntapStep s (some c) => s!"{subjStr s} doesn't untap unless {toOracleStr c { ctx with capitalize := false }}"
    | .untapDuringOthersUntapStep sc => s!"untap all {toOracleStr sc { ctx with plural := true, capitalize := false }} during each other player's untap step"
    | .mayChooseNotToUntap s => s!"you may choose not to untap {subjStr s} during your untap step"
    | .cantBecomeUntapped s => s!"{subjStr s} can't become untapped"
    | .crewStationPowerMultiplier s factor =>
      s!"{subjStr s} stations Spacecraft and crews Vehicles as though its power were multiplied by {factor}"
    | .cantBeBeamedUp s => s!"{subjStr s} can't be beamed up"
    | .cantPhaseIn sc =>
      if sc.pred == .anyObject then "permanents can't phase in"
      else s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} can't phase in"
    | .cantBeTargetedBy s srcPred ctrl abOnly =>
      let kS := if abOnly then "abilities" else "spells or abilities"
      let srcS := match srcPred with
        | .hasType t => s!"{t.oracleWord} sources"
        | .hasColor (.literal c) => s!"{c.englishName} sources"
        | p => s!"{toOracleStr p { ctx with plural := false, capitalize := false }} sources"
      let ctrlS := match ctrl with
        | .opponent => " your opponents control"
        | .you => " you control"
        | .any => ""
        | pf => s!" {toOracleStr pf { ctx with capitalize := false }} control"
      s!"{subjStr s} can't be the target of {kS} from {srcS}{ctrlS}"
    | .lockNonManaDuringPhase ph w => s!"during {ph.englishName}, {toOracleStr w { ctx with capitalize := false }} can't cast spells or activate non-mana abilities"
    | .planeswalkersSurviveZeroLoyalty sc => s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} don't die for having 0 loyalty"
    | .cantHaveCountersPutOn sc none => s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} can't have counters put on them"
    | .cantHaveCountersPutOn sc (some k) => s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} can't have {k.oracleName} counters put on them"
    | .legendRuleDisabled _ => "the legend rule doesn't apply to permanents you control"
  | .costMod appliesTo mod nextOnly =>
    let subjS :=
      match appliesTo with
      | .thisSpell => "this spell"
      | .spells _ p nth notFrom _ =>
        let pS :=
          match p with
          | .hasSupertype s => s.oracleWord
          | .hasType t => t.oracleWord
          | .hasColor (.literal c) => c.englishName
          | .hasSubtype (.literal s) => s.englishName
          | .not (.hasType t) => s!"non{t.oracleWord}"
          | _ => toOracleStr p { ctx with capitalize := false }
        let pref := if nextOnly then "the next " else ""
        let nthS := match nth with | some n => s!" (nth={n})" | none => ""
        let nfS := match notFrom with | some z => s!" not from {z.englishName}" | none => ""
        let turnS := if dur? == some DurationExpr.untilEndOfTurn then " this turn" else ""
        s!"{pref}{pS} spells you cast{turnS}{nthS}{nfS}"
      | .abilities _ tag? sc _ nth =>
        let tS := match tag? with | some (.equip _) => "equip" | _ => "activated"
        let nthS := match nth with | some n => s!" (nth={n})" | none => ""
        s!"{tS} abilities of {toOracleStr sc { ctx with capitalize := false }}{nthS}"
    match mod with
    | .reduceGeneric (.const n) => s!"{subjS} cost \{{n.toNat}} less to cast"
    | .reduceGeneric v => s!"{subjS} cost \{{printVal ctx v}} less to cast"
    | .increaseGeneric (.const n) => s!"{subjS} cost \{{n.toNat}} more to cast"
    | .increaseGeneric v => s!"{subjS} cost \{{printVal ctx v}} more to cast"
    | .alternativeFree => s!"{subjS} can be cast without paying its mana cost"
  | .all rs =>
    String.intercalate ". " (rs.attach.toList.map fun ⟨r, _⟩ => printRuleMod ctx targets dur? r)


private def printInspectLibrary (ctx : PrintCtx) (targets : TargetSpec) (spec : InspectLibrarySpec) : String :=
  let srcS :=
    match spec.source with
    | .topCards w cnt rev =>
      let verb := if rev then "reveal" else "look at"
      let cntS := match printCountInt cnt with
        | some 1 => "the top card"
        | some n => s!"the top {englishNumber n} cards"
        | none => s!"the top {printVal ctx cnt} cards"
      s!"{verb} {cntS} of {printPossessivePlayer ctx targets w} library"
    | .revealUntil w pred cnt ex =>
      let verb := if ex then "exile" else "reveal"
      let rawP := toOracleStr pred { ctx with capitalize := false }
      let pS := if rawP.endsWith " card" then (rawP.dropEnd 5).copy else rawP
      let cntS := match printCountInt cnt with
        | some 1 =>
          s!"{indefinite pS} {pS} card"
        | some n => s!"{englishNumber n} {pS} cards"
        | none => s!"{printVal ctx cnt} {pS} cards"
      s!"{verb} cards from the top of {printPossessivePlayer ctx targets w} library until you {verb} {cntS}"
    | .millCards w cnt =>
      let cntS := match printCountInt cnt with | some n => cardPhrase n | none => s!"{printVal ctx cnt} cards"
      match w with
      | .you => s!"mill {cntS}"
      | _ => s!"{printPlayerRef ctx targets w} mills {cntS}"
    | .allButBottom w =>
      if spec.action == .moveAll .exile && spec.rest == .leaveInPlace then
        s!"exile all but the bottom card of {printPossessivePlayer ctx targets w} library"
      else
        s!"exile all cards from {printPossessivePlayer ctx targets w} library except the bottom card"
    | .outsideTheGame _ n =>
      s!"choose {englishNumber n} card(s) from outside the game"
  let actS :=
    match spec.action with
    | .takeMatching pred cnt dest mods rev rand =>
      let revS := if rev then "reveal it and " else ""
      let randS := if rand then " at random" else ""
      let sfx := printMoveSuffix ctx targets mods
      let whatS :=
        if pred == .all #[] || pred == .isKind .card then
          s!"{printExprCount ctx cnt} card(s)"
        else
          let rawP := toOracleStr pred { ctx with capitalize := false }
          let pS := if rawP.endsWith " card" then (rawP.dropEnd 5).copy else rawP
          if pS.contains " permanent card" || pS.contains " card " then
            s!"{printExprCount ctx cnt} {pS}"
          else
            s!"{printExprCount ctx cnt} {pS} card(s)"
      s!"{revS}put {whatS} from among them{randS} {printDestZone ctx targets dest}{sfx}"
    | .splitIntoPiles sp ch n d1 d2 =>
      let pilesS :=
        if sp == .you && ch == .opponents && n == 2 then
          "a face-down pile and a face-up pile"
        else s!"{englishNumber n} piles"
      let chS :=
        if ch == .opponents then "An opponent"
        else capitalizeAscii (printPlayerRef ctx targets ch)
      let d2S :=
        if d2 == .graveyard && d1 == .hand .controller then "into your graveyard"
        else printDestZone ctx targets d2
      s!"separate them into {pilesS}. {chS} chooses one of the piles. Put that pile {printDestZone ctx targets d1} and the other {d2S}"
    | .distributeEachOpponent dest mods =>
      s!"put one of those cards {printDestZone ctx targets dest} for each opponent{printMoveSuffix ctx targets mods}"
    | .moveAll dest mods =>
      match spec.source, dest with
      | .allButBottom _, .exile =>
        if spec.rest == .leaveInPlace && mods == {} then ""
        else s!"put all of them {printDestZone ctx targets dest}{printMoveSuffix ctx targets mods}"
      | _, _ => s!"put all of them {printDestZone ctx targets dest}{printMoveSuffix ctx targets mods}"
    | .none => ""
  let restS :=
    match spec.rest with
    | .leaveInPlace => ""
    | .topAnyOrder => "put them back in any order"
    | .bottomRandom => "put the rest on the bottom of your library in a random order"
    | .bottomAnyOrder => "put the rest on the bottom of your library in any order"
    | .graveyard => "put the rest into your graveyard"
    | .exile => "exile the rest"
    | .shuffleIntoLibrary => "shuffle the rest into your library"
  let combined :=
    if !srcS.isEmpty && actS.startsWith "separate" then
      let head := s!"{srcS} and {actS}"
      if restS.isEmpty then head else s!"{head}. {capitalizeAscii restS}"
    else
      let parts := ([srcS, actS, restS]).filter (· != "")
      match parts with
      | [] => ""
      | [p] => p
      | first :: rest => String.intercalate ". " (first :: rest.map capitalizeAscii)
  applyCap ctx combined

private def mergeSlots (a b : Array Nat) : Array Nat :=
  b.foldl (fun acc x => if acc.contains x then acc else acc.push x) a

private partial def predMentionedSlots : ObjectPred → Array Nat
  | .all xs | .any xs => xs.foldl (fun acc p => mergeSlots acc (predMentionedSlots p)) #[]
  | .not p => predMentionedSlots p
  | .controlledBy pf | .ownedBy pf => playerPredMentionedSlots pf.pred
  | .sameAs (.target i) | .otherThan (.target i) => #[i]
  | _ => #[]
where
  playerPredMentionedSlots : PlayerPred → Array Nat
    | .matchesExpr (.target i) => #[i]
    | .all xs | .anyOf xs => xs.foldl (fun acc p => mergeSlots acc (playerPredMentionedSlots p)) #[]
    | .not p => playerPredMentionedSlots p
    | _ => #[]

private partial def objMentionedSlots : ObjectExpr → Array Nat
  | .target i => #[i]
  | .allTargets => #[0]
  | .inZones zs pred =>
    let zSlots := match zs.owner with | .ofPlayer (.target i) => #[i] | _ => #[]
    mergeSlots zSlots (predMentionedSlots pred)
  | .topOfLibrary w _ =>
    match w with | .target i => #[i] | _ => #[]
  | .targetsOf o | .linkedExile o | .linkedObjects o | .filter o _ | .extremum _ _ o =>
    objMentionedSlots o
  | .union xs => xs.foldl (fun acc x => mergeSlots acc (objMentionedSlots x)) #[]
  | .diff a b => mergeSlots (objMentionedSlots a) (objMentionedSlots b)
  | _ => #[]

private def playerMentionedSlots : PlayerExpr → Array Nat
  | .target i => #[i]
  | .controllerOf o | .ownerOf o => objMentionedSlots o
  | _ => #[]

private def printSearchLibrary (ctx : PrintCtx) (targets : TargetSpec) (spec : SearchLibrarySpec)
    (anaphor0 : Array Nat := #[]) : String :=
  let libOwner : PlayerExpr :=
    match spec.zones.owner with
    | .ofPlayer p => p
    | _ => spec.searcher
  let seenSearcher := mergeSlots anaphor0 (playerMentionedSlots spec.searcher)
  let zonesS :=
    if spec.zones == .yourLibrary || spec.zones == .libraryOf .you || spec.zones.zones == #[.library] then
      s!"{printPossessivePlayer ctx targets libOwner seenSearcher} library"
    else
      let zs := String.intercalate " and/or " (spec.zones.zones.toList.map ZoneKind.englishName)
      s!"{printPossessivePlayer ctx targets libOwner seenSearcher} {zs}"
  let isAnyCard := spec.filter == .all #[] || spec.filter == .isKind .card
  let filterS := if isAnyCard then "" else toOracleStr spec.filter { ctx with capitalize := false }
  let isSingle :=
    match spec.count with
    | .upTo (.const 1) | .exact (.const 1) => true
    | _ => false
  let cntS :=
    if isSingle then indefinite (if filterS.isEmpty then "card" else filterS)
    else printExprCount ctx spec.count
  let cardWord := if isSingle then "card" else "cards"
  let pronWord := if isSingle then "it" else "them"
  let filterAndCard := if filterS.isEmpty then cardWord else s!"{filterS} {cardWord}"
  let gcS := match spec.groupConstraint? with
    | some .distinctNames => " with different names"
    | some (.totalManaValueAtMost v) => s!" with total mana value {printVal ctx v} or less"
    | some .distinctCardTypes => " of different card types"
    | some .distinctControllers => " with different controllers"
    | some (.shareCharacteristic c) => s!" sharing {reprStr c}"
    | none => ""
  let revS := if spec.reveal then s!", reveal {pronWord}," else ","
  let destS :=
    if spec.zones == .libraryOf .you || spec.zones == .yourLibrary then
      match spec.dest with
      | .battlefield .controller => "onto the battlefield"
      | .graveyard => "into your graveyard"
      | d => printDestZone ctx targets d seenSearcher
    else printDestZone ctx targets spec.dest seenSearcher
  let sfx := printMoveSuffix ctx targets spec.mods
  let secondS := match spec.secondDest? with
    | some (d2, m2) => s!" and one {printDestZone ctx targets d2}{printMoveSuffix ctx targets m2}"
    | none => ""
  let shufS := if spec.shuffle then ", then shuffle" else ""
  let untapS := match spec.untapIf? with
    | some c => s!". If {toOracleStr c { ctx with capitalize := false }}, untap it"
    | none => ""
  let whoPfx := match spec.searcher with
    | .you => "search"
    | w => s!"{printPlayerRef ctx targets w anaphor0} searches"
  if spec.dest == .library .owner .top false && spec.shuffle && secondS.isEmpty && sfx.isEmpty then
    applyCap ctx s!"{whoPfx} {zonesS} for {cntS} {filterAndCard}{gcS}{revS} then shuffle and put that card on top{untapS}"
  else
    applyCap ctx s!"{whoPfx} {zonesS} for {cntS} {filterAndCard}{gcS}{revS} put {pronWord} {destS}{sfx}{secondS}{shufS}{untapS}"

private def printDividedAmong (maxTargets : Nat) : String :=
  if maxTargets == 3 then "one, two, or three targets"
  else if maxTargets == 2 then "one or two targets"
  else if maxTargets == 1 then "one target"
  else s!"up to {maxTargets} targets"

private def ruleModMentionedSlots : RuleModification → Array Nat
  | .player (.maxHandSize w _) | .player (.additionalLands w _) | .player (.cantGainLife w)
  | .player (.cantLoseGame w) | .player (.dontLoseForZeroLife w) | .player (.cantWinGame w)
  | .player (.cantSacrifice w _) | .player (.cantAttack w) | .player (.hexproof w _)
  | .player (.protectionFrom w _) | .player (.cantCastSpells w _)
  | .player (.lifeTotalCantChange w) | .player (.forbidAbilityActivation w _)
  | .player (.gainDesignation w _) | .player (.controlPlayer w) =>
    predMentionedSlots.playerPredMentionedSlots w.pred
  | .trigger (.extraTrigger sc _ _) => predMentionedSlots sc.pred
  | _ => #[]

private partial def trigPatMentionedSlots : TriggerPattern → Array Nat
  | .zoneChange p _ _ _ _ | .sacrifice _ p | .becomesTapped p _ _ _ | .becomesUntapped p
  | .phasesOut p | .becomesUnattached p _ | .controlLost p _ | .putCounters _ _ p
  | .attacks p _ _ _ _ | .blocks p | .becomesBlocked p | .damageDealt p _ _ _ _
  | .castSpell _ p _ _ _ _ _ | .activateAbility _ p _ | .spellCountered p
  | .stackObjectResolves p | .abilityTriggers p => predMentionedSlots p
  | .whenCond inner _ => trigPatMentionedSlots inner
  | .or a b => mergeSlots (trigPatMentionedSlots a) (trigPatMentionedSlots b)
  | _ => #[]

private partial def instrMentionedSlots : Instruction → Array Nat
  | .moveZone o _ _ mods =>
    let base := objMentionedSlots o
    let chSlots := match mods.choice? with
      | some ch => match ch.chooser with | .player p => playerMentionedSlots p | _ => #[]
      | none => #[]
    let gpSlots := match mods.grantPlayPerm?.bind (·.beneficiary?) with
      | some p => playerMentionedSlots p
      | none => #[]
    mergeSlots (mergeSlots base chSlots) gpSlots
  | .permanent (.setTapped o _ _) | .permanent (.modifyCounters _ o _)
  | .permanent (.transform o) | .permanent (.turnFaceUp o)
  | .permanent (.phaseOut o _) | .permanent (.setDesignation o _ _)
  | .permanent (.assimilate o _ _) | .permanent (.reselectAttackTarget o _)
  | .permanent (.shareKeywords _ o _ _) => objMentionedSlots o
  | .permanent (.attach a b _) => mergeSlots (objMentionedSlots a) (objMentionedSlots b)
  | .damage (.deal s to amt _) =>
    let base := objMentionedSlots s
    let _ := amt
    match to with
    | .targetSlot i => mergeSlots base #[i]
    | .objects o => mergeSlots base (objMentionedSlots o)
    | .players p => mergeSlots base (playerMentionedSlots p)
    | .both o p => mergeSlots (mergeSlots base (objMentionedSlots o)) (playerMentionedSlots p)
    | .allTargets => mergeSlots base #[0]
  | .damage (.fight a b _) => mergeSlots (objMentionedSlots a) (objMentionedSlots b)
  | .life (.gain p _) | .life (.lose p _) | .life (.set p _) => playerMentionedSlots p
  | .player (.drawCards p _) | .player (.scry p _) | .player (.surveil p _)
  | .player (.shuffle p) | .player (.discover p _) | .player (.setStatus p _ _) => playerMentionedSlots p
  | .player (.searchLibrary spec) =>
    let zSlots := match spec.zones.owner with | .ofPlayer p => playerMentionedSlots p | _ => #[]
    mergeSlots (playerMentionedSlots spec.searcher) zSlots
  | .player (.reveal p o _) => mergeSlots (playerMentionedSlots p) (objMentionedSlots o)
  | .player (.explore o) | .player (.connive o) => objMentionedSlots o
  | .create (.tokens p _ spec _) =>
    let refSlots := match spec with | .copyOf ref _ => objMentionedSlots ref | _ => #[]
    mergeSlots (playerMentionedSlots p) refSlots
  | .stack (.counterStack o _ _) | .stack (.copyStackObject o _ _)
  | .stack (.chooseNewTargets o _) => objMentionedSlots o
  | .stack (.mayCastOrPlay o gp) =>
    let gpSlots := match gp.beneficiary? with | some p => playerMentionedSlots p | none => #[]
    mergeSlots (objMentionedSlots o) gpSlots
  | .installEffect (.applyContinuous _ aff _) => objMentionedSlots aff
  | .installEffect (.applyRule _ r) => ruleModMentionedSlots r
  | .installEffect (.createDelayedTrigger spec) =>
    mergeSlots (trigPatMentionedSlots spec.pattern) (instrMentionedSlots spec.effect.body)
  | .seq steps => steps.foldl (fun acc s => mergeSlots acc (instrMentionedSlots s)) #[]
  | .bind _ s c => mergeSlots (instrMentionedSlots s) (instrMentionedSlots c)
  | .ifCond _ t e => mergeSlots (instrMentionedSlots t) (instrMentionedSlots e)
  | .optional p _ y n _ =>
    mergeSlots (mergeSlots (playerMentionedSlots p) (instrMentionedSlots y)) (instrMentionedSlots n)
  | .unlessPays p _ u => mergeSlots (playerMentionedSlots p) (instrMentionedSlots u)
  | _ => #[]


/-- Shared modal header string used by spell, activated, triggered, and `CardDef` printing. -/
def ModalSpec.modalHeader (ctx : PrintCtx := { capitalize := true }) (ms : ModalSpec) : String :=
  let raw :=
    match ms.altCountIf? with
    | some (.castPred (.teamworkPaid .this), _, _) =>
      "choose one. If this spell was cast using teamwork, choose both instead —"
    | some (.playerPred .you (.controls { zones := .battlefield, pred := .hasSubtype (.literal sub) } (.const 1)), _, _)
    | some (.exists (.inZones { zones := #[.battlefield], .. } (.all #[.hasSubtype (.literal sub), .controlledBy _])), _, _) =>
      s!"choose one. If you control a {sub}, you may choose two instead —"
    | some (cond, .const 1, .const n) =>
      if n >= 3 then
        s!"choose one. If {toOracleStr cond { ctx with capitalize := false }}, choose one or more instead —"
      else
        s!"choose one. If {toOracleStr cond { ctx with capitalize := false }}, you may choose two instead —"
    | some (cond, _, .const 2) =>
      s!"choose one. If {toOracleStr cond { ctx with capitalize := false }}, you may choose two instead —"
    | _ =>
      if ms.minModes == .const 0 && ms.maxModes == .chosenX then
        "choose up to X —"
      else if ms.unusedThisTurn then
        "choose one that hasn't been chosen this turn —"
      else if ms.unusedEver then
        "choose one that hasn't been chosen —"
      else
        match ms.minModes, ms.maxModes with
        | .const 1, .const 1 => "choose one —"
        | .const 1, .const 2 => "choose one or both —"
        | .const 2, .const 2 => "choose two —"
        | .const 0, .eventAmount => "choose up to that many —"
        | _, _ =>
          s!"choose {printVal ctx ms.minModes} to {printVal ctx ms.maxModes} —"
  if ctx.capitalize then capitalizeAscii raw else raw


/-! ### 2. Non-Mutual Activated-Ability Printing Helpers -/

private def renderCostReduction (ctx : PrintCtx) (r : ActivationCostReduction) : String :=
  match r.amount, r.condition? with
  | .const n, some (.exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you]))) =>
    if n > 0 then
      s!"This ability costs \{{n.toNat}} less to activate if you control a legendary creature."
    else ""
  | .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal s), .controlledBy .you])), none =>
    if s == .equipment then
      "This ability costs {1} less to activate for each Equipment you control."
    else
      s!"This ability costs \{X} less to activate, where X is {toOracleStr r.amount { ctx with capitalize := false }}."
  | .binary .mul (.const n) (.aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal s), .controlledBy .you]))), none =>
    if s == .equipment then
      if n > 0 then
        s!"This ability costs \{{n.toNat}} less to activate for each Equipment you control."
      else ""
    else
      s!"This ability costs \{X} less to activate, where X is {toOracleStr r.amount { ctx with capitalize := false }}."
  | .const n, some (.all #[.exists (.target 0), .forAll (.target 0) (.all #[.hasType .creature, .stat .power .le (.const maxP)])]) =>
    if n > 0 then
      s!"This ability costs \{{n.toNat}} less to activate if it targets a creature with power {maxP} or less."
    else ""
  | .counterCount (some .plusOnePlusOne) (.target 0), none =>
    "This ability costs {1} less to activate for each +1/+1 counter on that creature."
  | .const n, none =>
    s!"This ability costs \{{n.toNat}} less to activate."
  | amt, none =>
    s!"This ability costs \{X} less to activate, where X is {toOracleStr amt { ctx with capitalize := false }}."
  | .const n, some c =>
    s!"This ability costs \{{n.toNat}} less to activate if {toOracleStr c { ctx with capitalize := false }}."
  | amt, some c =>
    s!"This ability costs \{X} less to activate if {toOracleStr c { ctx with capitalize := false }}, where X is {toOracleStr amt { ctx with capitalize := false }}."


/-! ### 3. Non-Mutual Triggered-Ability Prefix & Intervening-If Helpers -/

namespace TriggeredAbility

private def renderDefaultEventPrefix (word : TriggerWord) (grouping : BatchGrouping)
    (limit : TriggerLimit) (p : TriggerPattern) : String :=
  let ctx : PrintCtx :=
    match p with
    | .attacks (.sameAs .this) .. | .blocks (.sameAs .this) | .becomesBlocked (.sameAs .this)
    | .zoneChange (.sameAs .this) (.inZones { zones := #[.battlefield], .. }) (.inZones { zones := #[.graveyard], .. }) _ _
    | .zoneChange (.sameAs .this) (.inZones { zones := #[.battlefield], .. }) (.notIn .battlefield) _ _ =>
      { selfRef := "this creature", capitalize := false }
    | .damageDealt (.sameAs .this) .. | .damageDealt _ (.object { pred := .sameAs .this, .. }) ..
    | .becomesTapped (.sameAs .this) .. =>
      { selfRef := "this", capitalize := false }
    | .becomesTarget (.object (.sameAs .this)) .. =>
      { selfRef := "this creature", capitalize := false }
    | _ => { selfRef := "this permanent", capitalize := false }
  let w := word.toOracleStr
  s!"{w} {p.renderClause ctx grouping limit}"

/-- Leading `"When / Whenever / At …"` prefix rendered from `word`, `pattern`,
`grouping`, and `limit`. -/
private def eventPrefixPattern (word : TriggerWord) (grouping : BatchGrouping)
    (limit : TriggerLimit) : TriggerPattern → String
  | .or (.zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none)
        (.attacks (.sameAs .this) .any false 1 none) =>
    "Whenever this creature enters or attacks"
  | p@(.or (.castSpell { relation := .you, pred := .any } (.hasColor (.literal .green)) none none false none none)
        (.zoneChange (.all #[.hasSubtype (.literal s), .controlledBy { relation := .you, pred := .any }])
          (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none)) =>
    if s == .forest then
      "Whenever you cast a green spell and whenever a Forest you control enters"
    else renderDefaultEventPrefix word grouping limit p
  | .zoneChange (.any #[.sameAs .this, .all #[.hasSubtype (.literal s), .controlledBy _]])
      (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none =>
    s!"Whenever this or another {s} you control enters"
  | .zoneChange (.any #[.sameAs .this, .all #[.isToken false, .hasSubtype (.literal s), .controlledBy _]])
      (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none =>
    s!"Whenever this or another nontoken {s} you control enters"
  | p@(.zoneChange (.all #[.otherThan .this, .controlledBy _,
      .any #[.hasSubtype (.literal s), .all #[.hasType .artifact, .hasSubtype (.literal eq)]]])
      (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none) =>
    if eq == .equipment then
      s!"Whenever another {s} or Equipment you control enters"
    else renderDefaultEventPrefix word grouping limit p
  | .zoneChange (.all #[.otherThan .this, .hasType .creature, .controlledBy _, .stat .power .le (.const n)])
      (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none =>
    s!"Whenever another creature you control with power {n} or less enters"
  | .zoneChange (.all #[.otherThan .this, .hasSubtype (.literal s), .controlledBy _])
      (.notIn .battlefield) (.inZones { zones := #[.battlefield], .. }) none none =>
    s!"Whenever another {s} you control enters"
  | .whenCond inner (.exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy _, .stat .power .ge (.const n)]))) =>
    let base := eventPrefixPattern word grouping limit inner
    s!"{base} while you control a creature with power {n} or greater"
  | .whenCond inner (.all #[.exists .this, .forAll .this (.hasDesignation .harnessed)]) =>
    s!"∞ — {eventPrefixPattern word grouping limit inner}"
  | p => renderDefaultEventPrefix word grouping limit p

/-- Leading `"When / Whenever / At …"` prefix rendered from `ab.word`,
`ab.pattern`, `ab.grouping`, and `ab.limit`. -/
def eventPrefix (ab : TriggeredAbility) : String :=
  eventPrefixPattern ab.word ab.grouping ab.limit ab.pattern

/-- Intervening `"if …"` clause rendered from `ab.interveningIf?`, or empty. -/
def interveningClause (ab : TriggeredAbility) : String :=
  match ab.interveningIf? with
  | none => ""
  | some cond =>
    match cond with
    | .exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy _, .stat .power .ge (.const n)])) =>
      s!", if you control a creature with power {n} or greater"
    | .cmp .ge (.playerMetric .lifeGainedThisTurn .you) (.const n) =>
      s!", if you gained {n} or more life this turn"
    | .cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[
        .hasType .land, .controlledBy _]))) (.const 6) =>
      ", if you control six or more lands"
    | .cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[
        .otherThan .triggerSubject, .hasSubtype (.literal s), .controlledBy _]))) (.const 5) =>
      if s == .forest then ", if you control at least five other Forests"
      else s!", if {ToOracle.toOracle { selfRef := "this permanent", capitalize := false } cond}"
    | .any #[
        .turnHistory (.eventOccurredThisTurn _ (.attackedWith (.hasSubtype (.literal sub)) 1)),
        .turnHistory (.eventOccurredThisTurn _ (.permanentEntered (.hasSubtype (.literal _))))] =>
      let a := if sub == .hero then "a Hero" else s!"a {sub}"
      s!", if you attacked with {a} this turn or {a} entered the battlefield under your control this turn"
    | _ =>
      s!", if {ToOracle.toOracle { selfRef := "this permanent", capitalize := false } cond}"

/-- Oracle clause for putting `n` counters of `kind` on `noun`. -/
def counterOn (noun : String) (kind : CounterKind) (n : Nat) : String :=
  match kind with
  | .plusOnePlusOne => s!"put {plusOnePlusOneCountersPhrase n} on {noun}"
  | k => s!"put {k.countersPhrase n} on {noun}"


end TriggeredAbility

/-! ### 4. Non-Mutual Static-Ability Printing Helpers -/

private def unwrapScaled (v : ValueExpr) : Int × ValueExpr :=
  match v with
  | .binary .mul (.const k) inner => (k, inner)
  | other => (1, other)

private def renderConditionClause (ctx : PrintCtx) (c : Condition) : String :=
  if c == .isYourTurn then "during your turn"
  else if c == StaticAbility.condEnduringStory then "you have an enduring story"
  else if c == StaticAbility.condScriedOrSurveilledThisTurn then "you've scried or surveilled this turn"
  else if c == StaticAbility.condCreatureDiedThisTurn then "a creature died this turn"
  else if c == StaticAbility.condCastNoncreatureThisTurn then "you've cast a noncreature spell this turn"
  else if c == StaticAbility.condOpponentCastSpellThisTurn then "an opponent has cast a spell this turn"
  else if c == StaticAbility.condOpponentDealtNoncombatDamageThisTurn then
    "an opponent was dealt noncombat damage this turn"
  else if c == StaticAbility.condControlLegendaryCreature then "you control a legendary creature"
  else if c == StaticAbility.condControlPlaneswalker then "you control a planeswalker"
  else if c == StaticAbility.condControlCommander then "you control a commander"
  else if c == StaticAbility.condSelfHasCounter .shield then "this has a shield counter on it"
  else if c == (.forAll .this (.history (.receivedCounterThisTurn (some .plusOnePlusOne) (some .you)))) then
    "you've put one or more +1/+1 counters on this creature this turn"
  else if c == (.forAll .this (.not (.history (.dealtDamageThisTurn true none false)))) then
    "they haven't dealt combat damage yet"
  else if c == (.exists (.inZones .battlefield (.all #[
      .any #[.all #[.hasType .artifact, .hasType .creature], .hasSubtype (.literal .plan)],
      .controlledBy .you]))) then
    "you control an artifact creature or a Plan"
  else
    match c with
    | .cmp .ge (.playerMetric .graveyardSize .you) (.const n) =>
      s!"there are {englishNumber n.toNat} or more cards in your graveyard"
    | .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.otherThan .this))) (.const n) =>
      s!"there are {englishNumber n.toNat} or more other cards in your graveyard"
    | .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isCard, .hasType .creature]))) (.const n) =>
      if n == 1 then "there is a creature card in your graveyard"
      else s!"there are {n.toNat} or more creature cards in your graveyard"
    | .exists (.inZones .battlefield (.all #[.otherThan .this, .hasSubtype (.literal sub), .controlledBy .you])) =>
      s!"you control another {sub}"
    | .exists (.inZones .battlefield (.all #[.hasSubtype (.literal sub), .controlledBy .you])) =>
      s!"you control {indefinite sub.englishName} {sub}"
    | .exists (.inZones .battlefield (.all #[.hasType .planeswalker, .hasSubtype (.literal sub), .controlledBy .you])) =>
      s!"you control {indefinite sub.englishName} {sub} planeswalker"
    | .exists (.inZones .battlefield (.all #[.hasType .land, .any ps, .controlledBy .you])) =>
      let subs := ps.toList.filterMap fun | .hasSubtype (.literal s) => some s | _ => none
      if subs.length == ps.size && !subs.isEmpty then
        let phr := String.intercalate " or " (subs.map fun s => s!"{indefinite s.englishName} {s}")
        s!"you control {phr}"
      else toOracleStr c { ctx with capitalize := false }
    | .exists (.inZones .battlefield (.all #[.any ps, .controlledBy .you])) =>
      let subs := ps.toList.filterMap fun | .hasSubtype (.literal s) => some s | _ => none
      if subs.length == ps.size && !subs.isEmpty then
        s!"you control a {String.intercalate " or " (subs.map CardSubtype.englishName)}"
      else toOracleStr c { ctx with capitalize := false }
    | .cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasSubtype (.literal sub), .controlledBy .you]))) (.const n) =>
      s!"you control {englishNumber n.toNat} or more other {sub.pluralName}"
    | .cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you]))) (.const n) =>
      s!"you control {englishNumber n.toNat} or more other lands"
    | .cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.hasSupertype .basic, .hasType .land, .controlledBy .you]))) (.const n) =>
      s!"you control {englishNumber n.toNat} or more basic lands"
    | .cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .land, .controlledBy .opponent]))) (.const n) =>
      s!"your opponents control {englishNumber n.toNat} or more lands"
    | .cmp .ge (.aggregate .sum (.counterCount (some .lore))
        (.inZones .battlefield (.all #[.hasSubtype (.literal s), .controlledBy .you]))) (.const n) =>
      if s == .saga then
        s!"there are {englishNumber n.toNat} or more lore counters among Sagas you control"
      else toOracleStr c { ctx with capitalize := false }
    | .playerPred (.matching .opponent (.metric .poisonCounters .ge (.const n))) .any =>
      s!"an opponent has {englishNumber n.toNat} or more poison counters"
    | .forAll .this (.stat .power .le (.const n)) =>
      s!"its power is {n} or less"
    | .all #[.exists (.target 0), .forAll (.target 0) (.all #[.hasType .creature, pred])] =>
      match pred with
      | .history .wasDealtDamageThisTurn => "it targets a creature that was dealt damage this turn"
      | .tapped true => "it targets a tapped creature"
      | .all #[.combatRole .attacking, .isToken false] => "it targets an attacking nontoken creature"
      | .combatRole .attacking => "it targets an attacking creature"
      | _ =>
        let noun := toOracleStr pred { ctx with plural := false, capitalize := false }
        s!"it targets {indefinite noun} {noun}"
    | _ => toOracleStr c { ctx with capitalize := false }

private def renderCda (ctx : PrintCtx) : CdaSpec → String
  | .setPT (some p) (some t) =>
    if p == t then
      s!"This creature's power and toughness are each equal to {toOracleStr p { ctx with capitalize := false }}."
    else
      match p, t with
      | n, .binary .add n2 (.const 1) =>
        if n == n2 then
          s!"This creature's power is equal to {toOracleStr n { ctx with capitalize := false }} and its toughness is equal to that number plus 1."
        else
          s!"This creature's power is equal to {toOracleStr p { ctx with capitalize := false }} and its toughness is equal to {toOracleStr t { ctx with capitalize := false }}."
      | _, _ =>
        s!"This creature's power is equal to {toOracleStr p { ctx with capitalize := false }} and its toughness is equal to {toOracleStr t { ctx with capitalize := false }}."
  | .setPT (some p) none =>
    match p with
    | .playerMetric .handSize .you => "This power is equal to the number of cards in your hand."
    | .aggregate .count .one (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) =>
      "This power is equal to the number of creatures you control."
    | .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal sub), .controlledBy .you])) =>
      s!"This creature's power is equal to the number of {sub.pluralName} you control."
    | .aggregate .count .one (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you])) =>
      "This creature's power is equal to the number of legendary creatures you control."
    | .basicLandTypeCount (.inZones .battlefield (.all #[.hasType .land, .controlledBy .you])) =>
      "This creature's power is equal to the number of basic land types among lands you control."
    | _ =>
      s!"This creature's power is equal to {toOracleStr p { ctx with capitalize := false }}."
  | .setPT none (some t) =>
    s!"This creature's toughness is equal to {toOracleStr t { ctx with capitalize := false }}."
  | .setPT none none => ""
  | .setTypes m =>
    let subStr := String.intercalate " " (m.subtypes.toList.map CardSubtype.englishName)
    let typStr := String.intercalate " " (m.types.toList.map CardType.oracleWord)
    let combined := String.intercalate " " ([subStr, typStr].filter (!·.isEmpty))
    s!"This card is {indefinite combined} {combined}."
  | .allCreatureTypes => "This card is every creature type."
  | .setColors cs =>
    if cs.isColorless then "This card is colorless."
    else
      let names := Color.all.filter cs.contains |>.map Color.englishName
      s!"This card is {String.intercalate " and " names}."

private def renderSubjectPhrase (ctx : PrintCtx) (subj : StaticSubject) (pluralDefault : Bool := false) :
    String × Bool :=
  match subj with
  | .self => ("This creature", false)
  | .matching f =>
    if f == StaticAbility.scopeEnchantedCreature then ("Enchanted creature", false)
    else if f == StaticAbility.scopeEquippedCreature then ("Equipped creature", false)
    else if f == StaticAbility.scopeEnchantedPermanent then ("Enchanted permanent", false)
    else
      (toOracleStr f { ctx with plural := pluralDefault, capitalize := true }, pluralDefault)

private def renderScopeSubject (ctx : PrintCtx) (sc : ObjectFilter) : String × Bool :=
  if sc == StaticAbility.scopeSelf then ("this creature", false)
  else if sc == StaticAbility.scopeEquippedCreature then ("equipped creature", false)
  else if sc == StaticAbility.scopeEnchantedCreature then ("enchanted creature", false)
  else if sc == StaticAbility.scopeEnchantedPermanent then ("enchanted permanent", false)
  else if sc == StaticAbility.scopeCreaturesYouControl then ("creatures you control", true)
  else if sc == StaticAbility.scopeOtherCreaturesYouControl then ("other creatures you control", true)
  else if sc == StaticAbility.scopeOpponentsCreatures then ("creatures your opponents control", true)
  else if sc == StaticAbility.scopeLandsYouControl then ("lands you control", true)
  else if sc == StaticAbility.scopePlaneswalkersYouControl then ("planeswalkers you control", true)
  else if sc == StaticAbility.scopePermanentsYouControl then ("permanents you control", true)
  else if sc == StaticAbility.scopeInstantSorcerySpellsYouControl then ("instant and sorcery spells you control", true)
  else if sc == StaticAbility.scopeNoncreatureSpellsYouControl then ("noncreature spells you cast", true)
  else
    match sc.zones.zones.toList, sc.pred with
    | [.battlefield], .all #[.otherThan .this, .hasType .creature, .hasSubtype (.literal s), .controlledBy .you] =>
      (s!"other {s} creatures you control", true)
    | [.battlefield], .all #[.otherThan .this, .hasType .creature, .any ps, .controlledBy .you] =>
      let subs := ps.toList.filterMap fun | .hasSubtype (.literal s) => some s | _ => none
      if subs.length == ps.size && !subs.isEmpty then
        (s!"other {joinedSubtypes subs.toArray} creatures you control", true)
      else (toOracleStr sc { ctx with plural := true, capitalize := false }, true)
    | [.battlefield], .all #[.otherThan .this, .hasSubtype (.literal s), .controlledBy .you] =>
      (s!"other {s.pluralName} you control", true)
    | [.battlefield], .all #[.otherThan .this, .any ps, .controlledBy .you] =>
      let subs := ps.toList.filterMap fun | .hasSubtype (.literal s) => some s | _ => none
      if subs.length == ps.size && !subs.isEmpty then
        (s!"other {joinedSubtypes subs.toArray CardSubtype.pluralName} you control", true)
      else (toOracleStr sc { ctx with plural := true, capitalize := false }, true)
    | [.battlefield], .all #[.hasType .creature, .hasSubtype (.literal s), .controlledBy .you] =>
      (s!"{s.pluralName} you control", true)
    | [.battlefield], .all #[.hasSubtype (.literal s), .controlledBy .you] =>
      (s!"{s.pluralName} you control", true)
    | [.battlefield], .all #[.hasType .creature, .hasSubtype .chosenOnSource, .controlledBy .you] =>
      ("creatures you control of the chosen type", true)
    | [.battlefield], .all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you] =>
      ("legendary creatures you control", true)
    | [.battlefield], .all #[.not (.hasSupertype .legendary), .hasType .creature, .controlledBy .you] =>
      ("nonlegendary creatures you control", true)
    | [.battlefield], .all #[.hasType .artifact, .hasType .creature, .controlledBy .you] =>
      ("artifact creatures you control", true)
    | [.battlefield], .all #[.any #[.hasType .artifact, .hasType .creature], .controlledBy .you] =>
      ("artifacts and creatures you control", true)
    | [.battlefield], .all #[.hasType .creature, .isToken true, .controlledBy .you] =>
      ("creature tokens you control", true)
    | [.battlefield], .all #[.combatRole .attacking, .hasType .creature, .isToken true, .controlledBy .you] =>
      ("attacking creature tokens you control", true)
    | [.battlefield], .all #[.hasType .creature, .controlledBy .you, .counterCount (some .plusOnePlusOne) .ge (.const 1)] =>
      ("each creature you control with a +1/+1 counter on it", false)
    | [.battlefield], .all #[.otherThan .this, .hasType .creature, .controlledBy .you, .counterCount (some .plusOnePlusOne) .ge (.const 1)] =>
      ("each other creature you control with a +1/+1 counter on it", false)
    | [.battlefield], .all #[.hasType .creature, .controlledBy .you, .history (.receivedCounterThisTurn (some .plusOnePlusOne) (some .you))] =>
      ("each creature you control that you've put one or more +1/+1 counters on this turn", false)
    | [.battlefield], .all #[.hasType .creature, .controlledBy .you, .hasKeyword (.param .toxic)] =>
      ("creatures you control with toxic", true)
    | [.battlefield], .all #[.hasType .creature, .controlledBy .you, .hasAttachment { zones := { zones := #[.battlefield], owner := .any }, pred := .hasSubtype (.literal s) }] =>
      if s == .equipment then ("creatures you control that are equipped", true)
      else (toOracleStr sc { ctx with plural := true, capitalize := false }, true)
    | _, _ => (toOracleStr sc { ctx with plural := true, capitalize := false }, true)

private def renderDynamicModifyPT (ctx : PrintCtx) (verb : String) (p t : ValueExpr) : String :=
  match p, t with
  | .const pv, .const tv => s!"{verb} {signedStat pv}/{signedStat tv}"
  | .playerMetric .unspentMana .you, .playerMetric .unspentMana .you =>
    s!"{verb} +1/+1 for each unspent mana you have"
  | .binary .mul (.const 2) (.binary .divFloor (.playerMetric .graveyardSize .you) (.const 7)), .const 0 =>
    s!"{verb} +2/+0 for every seven cards in your graveyard"
  | pExpr, .const 0 =>
    let (k, inner) := unwrapScaled pExpr
    let perPhrase :=
      match inner with
      | .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal s), .controlledBy .you])) =>
        if s == CardSubtype.mountain then "each Mountain you control"
        else toOracleStr inner { ctx with capitalize := false }
      | .aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .artifact, .controlledBy .you])) =>
        "each other artifact you control"
      | .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal s), .attachedTo .this])) =>
        if s == CardSubtype.equipment then "each Equipment attached to it"
        else toOracleStr inner { ctx with capitalize := false }
      | .aggregate .count .one (.inZones .battlefield (.all #[.hasType .artifact, .isToken true, .controlledBy .you])) =>
        "each artifact token you control"
      | .aggregate .count .one (.inZones .yourGraveyard (.all #[.isCard, .any #[.hasType .instant, .hasType .sorcery]])) =>
        "each instant and sorcery card in your graveyard"
      | .aggregate .count .one (.inZones .yourGraveyard (.all #[.isCard, .any #[.hasType .creature, .hasType .planeswalker]])) =>
        "each creature and planeswalker card in your graveyard"
      | .playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7))) =>
        "each graveyard with seven or more cards in it"
      | other => toOracleStr other { ctx with capitalize := false }
    s!"{verb} {signedStat k}/+0 for {perPhrase}"
  | pExpr, tExpr =>
    if pExpr == tExpr then
      s!"{verb} +X/+X, where X is {toOracleStr pExpr { ctx with capitalize := false }}"
    else
      s!"{verb} +{toOracleStr pExpr { ctx with capitalize := false }}/+{toOracleStr tExpr { ctx with capitalize := false }}"

private def renderKeywordsAndWards (ks : Array KeywordAbility) : String :=
  if ks.size == 2 && KeywordAbility.hasFirstStrike ks && KeywordAbility.hasVigilance ks then
    "first strike and vigilance"
  else
    let nonWards := ks.filter fun | .ward _ => false | _ => true
    let wards := ks.filter fun | .ward _ => true | _ => false
    if wards.isEmpty then KeywordAbility.joinedAnd ks
    else if nonWards.isEmpty then KeywordAbility.joinedAnd wards
    else s!"{KeywordAbility.joinedAnd nonWards} and {KeywordAbility.joinedAnd wards}"

private def renderRuleMod (ctx : PrintCtx) (cond? : Option Condition) (rule : RuleModification) : String :=
  let flat := rule.flatten
  -- Special compound rules
  let special? : Option String :=
    if flat == #[.player (.cantLoseGame .you), .player (.cantWinGame .opponent)] then
      some "You can't lose the game and your opponents can't win the game."
    else if flat.size == 2 then
      match flat[0]!, flat[1]! with
      | .combat (.cantAttackPlayer (.all #[.hasType .creature, .hasKeyword (.simple .flying)]) .you),
        .combat (.cantBlockMatching (.all #[.hasType .creature, .hasKeyword (.simple .flying)])
          (.all #[.hasType .creature, .controlledBy .you])) =>
        some "Creatures with flying can't attack you or block creatures you control."
      | .combat (.cantAttack s1), .combat (.cantBlock s2 none) =>
        if s1 == s2 then
          let (subj, _) := renderSubjectPhrase ctx s1
          some s!"{subj} can't attack or block."
        else none
      | _, _ => none
    else none
  let body :=
    match special? with
    | some s => s
    | none =>
      let renderOne : RuleModification → String
        | .player (.maxHandSize _ none) => "You have no maximum hand size."
        | .player (.maxHandSize _ (some n)) => s!"Your maximum hand size is {n}."
        | .player (.additionalLands _ n) =>
          let cnt := if n == 1 then "an additional land" else s!"{englishNumber n} additional lands"
          s!"You may play {cnt} on each of your turns."
        | .player (.cantGainLife { relation := .opponent, pred := .any }) =>
          "Your opponents can't gain life."
        | .player (.cantGainLife pf) =>
          s!"{toOracleStr pf { ctx with plural := true, capitalize := true }} can't gain life."
        | .player (.cantLoseGame { relation := .you, pred := .any }) => "You can't lose the game."
        | .player (.cantLoseGame pf) =>
          s!"{toOracleStr pf { ctx with capitalize := true }} can't lose the game."
        | .player (.dontLoseForZeroLife { relation := .you, pred := .any }) =>
          "You don't lose the game for having 0 or less life."
        | .player (.dontLoseForZeroLife pf) =>
          s!"{toOracleStr pf { ctx with capitalize := true }} don't lose the game for having 0 or less life."
        | .player (.cantWinGame { relation := .opponent, pred := .any }) =>
          "Your opponents can't win the game."
        | .player (.cantWinGame pf) =>
          s!"{toOracleStr pf { ctx with plural := true, capitalize := true }} can't win the game."
        | .player (.cantSacrifice { relation := .you, pred := .any } pred) =>
          s!"You can't sacrifice {toOracleStr pred { ctx with plural := true, capitalize := false }}."
        | .player (.cantSacrifice pf pred) =>
          s!"{toOracleStr pf { ctx with plural := true, capitalize := true }} can't sacrifice {toOracleStr pred { ctx with plural := true, capitalize := false }}."
        | .player (.cantAttack { relation := .you, pred := .any }) =>
          "You can't attack."
        | .player (.cantAttack pf) =>
          s!"{toOracleStr pf { ctx with capitalize := true }} can't attack."
        | .player (.hexproof { relation := .you, pred := .any } none) => "You have hexproof."
        | .player (.hexproof pf none) =>
          s!"{toOracleStr pf { ctx with capitalize := true }} have hexproof."
        | .player (.hexproof pf (some q)) =>
          s!"{toOracleStr pf { ctx with capitalize := true }} have hexproof from {toOracleStr q { ctx with capitalize := false }}."
        | .player (.protectionFrom { relation := .you, pred := .any } q) =>
          s!"You have protection from {toOracleStr q { ctx with capitalize := false }}."
        | .player (.protectionFrom pf q) =>
          s!"{toOracleStr pf { ctx with capitalize := true }} have protection from {toOracleStr q { ctx with capitalize := false }}."
        | .player (.cantCastSpells { relation := .opponent, pred := .any } (.all #[])) =>
          "Your opponents can't cast spells."
        | .player (.cantCastSpells { relation := .anyPlayer, pred := .any } (.named .chosenOnSource)) =>
          "Spells with the chosen name can't be cast."
        | .player (.cantCastSpells pf pred) =>
          let sp := if pred == .anyObject then "spells" else toOracleStr pred { ctx with plural := true, capitalize := false }
          s!"{toOracleStr pf { ctx with plural := true, capitalize := true }} can't cast {sp}."
        | .player (.activateAsThoughHaste _ sc) =>
          let (subj, _) := renderScopeSubject ctx sc
          s!"You may activate abilities of {subj} as though those creatures had haste."
        | .player (.extraAbilityActivation .powerUp sc 1) =>
          let (subj, _) := renderScopeSubject ctx sc
          s!"Each power-up ability of {subj} can be activated an additional time."
        | .player (.extraAbilityActivation _ sc n) =>
          let (subj, _) := renderScopeSubject ctx sc
          s!"Activated abilities of {subj} can be activated {englishNumber n} additional time(s)."
        | .player (.lifeTotalCantChange pf) =>
          s!"{toOracleStr pf { ctx with capitalize := true }}'s life total can't change."
        | .player (.forbidAbilityActivation _ .powerUp) =>
          "Power-up abilities can't be activated."
        | .player (.forbidAbilityActivation _ .loyalty) =>
          "Players can't activate planeswalkers' loyalty abilities."
        | .player (.forbidAbilityActivation _ _) =>
          "Abilities can't be activated."
        | .player (.gainDesignation _ .citysBlessing) =>
          "You get the city's blessing for the rest of the game."
        | .player (.gainDesignation _ .enduringStory) =>
          "You get an enduring story for the rest of the game."
        | .player (.controlPlayer who) =>
          s!"You control {toOracleStr who { ctx with capitalize := false }}."
        | .play (.lookAtTopOfLibrary _ true) =>
          "Play with the top card of your library revealed."
        | .play (.lookAtTopOfLibrary _ false) =>
          "You may look at the top card of your library any time."
        | .play (.mayPlayFrom _ .library (.hasType .creature) false false false false false none none false _) =>
          "You may cast creature spells from the top of your library."
        | .play (.mayPlayFrom _ .library (.hasType .land) true false false false false none none false _) =>
          "You may play lands from the top of your library."
        | .play (.mayPlayFrom _ .graveyard (.hasType .land) true false false false false none none false _) =>
          "You may play lands from your graveyard."
        | .play (.mayPlayFrom _ .exile _ false true true false false none none false _) =>
          "You may cast the exiled card, and mana of any type can be spent to cast that spell."
        | .play (.mayPlayFrom _ .hand (.stat .manaValue .le (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])))) false false false true false none none false _) =>
          "You may cast spells with mana value less than or equal to the number of creatures you control from your hand without paying their mana costs."
        | .play (.mayPlayFrom _ .graveyard .anyObject false false false false false none none true cantRetSrc) =>
          let tail := if cantRetSrc then s!" {capitalizeAscii ctx.selfRef} can't be beamed up to cast a spell this way." else ""
          s!"Each card in your graveyard has beam me up. The beam me up cost is equal to that spell's mana cost.{tail}"
        | .play (.mayPlayFrom _ z (.sameAs .this) lands _ anyC free once z2? enterCtr? _ _) =>
          let verb := if lands then "play" else "cast"
          let zonePhrase (zk : ZoneKind) : String := match zk with
            | .library => "the top of your library"
            | .graveyard => "your graveyard"
            | .hand => "your hand"
            | .exile => "exile"
            | .outside => "outside the game"
            | _ => zk.englishName
          let fromS := match z2? with
            | some z2 => s!"{zonePhrase z} or from {zonePhrase z2}"
            | none => zonePhrase z
          let oncePfx := if once then "Once during each of your turns, you" else "You"
          let freeS := if free then " without paying its mana cost" else ""
          let anyS := if anyC then ", and mana of any type can be spent to cast it" else ""
          let ctrS := match enterCtr? with
            | some k => s!" If you do, it enters with {k.countersPhrase 1} on it."
            | none => ""
          s!"{oncePfx} may {verb} this card from {fromS}{freeS}{anyS}.{ctrS}"
        | .play (.mayPlayFrom _ z pred lands _ anyC free once z2? enterCtr? asBeam cantRetSrc) =>
          if asBeam then
            let what := if pred == .anyObject then "each card" else s!"each {toOracleStr pred { ctx with plural := false, capitalize := false }} card"
            let tail := if cantRetSrc then s!" {capitalizeAscii ctx.selfRef} can't be beamed up to cast a spell this way." else ""
            s!"{capitalizeAscii what} in your graveyard has beam me up. The beam me up cost is equal to that spell's mana cost.{tail}"
          else
            let verb := if lands then "play" else "cast"
            let what :=
              if once then
                if pred == .anyObject then (if lands then "a card" else "a spell")
                else if pred == .isKind .permanentCard then "a permanent card"
                else
                  let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
                  let noun := if lands then (if pS.contains "card" then pS else s!"{pS} card") else if pS.endsWith " spell" then pS else s!"{pS} spell"
                  s!"{indefinite noun} {noun}"
              else
                if pred == .anyObject then (if lands then "lands" else "spells")
                else toOracleStr pred { ctx with plural := true, capitalize := false }
            let zonePhrase (zk : ZoneKind) : String := match zk with
              | .library => "the top of your library"
              | .graveyard => "your graveyard"
              | .hand => "your hand"
              | .exile => "exile"
              | .outside => "outside the game"
              | _ => zk.englishName
            let fromS := match z2? with
              | some z2 => s!"{zonePhrase z} or from {zonePhrase z2}"
              | none => zonePhrase z
            let oncePfx := if once then "Once during each of your turns, you" else "You"
            let freeS := if free then " without paying their mana costs" else ""
            let anyS := if anyC then ", and mana of any type can be spent to cast them" else ""
            let ctrS := match enterCtr? with
              | some k => s!" If you cast a spell this way, it enters with {k.countersPhrase 1} on it."
              | none => ""
            s!"{oncePfx} may {verb} {what} from {fromS}{freeS}{anyS}.{ctrS}"
        | .play (.castAsThoughFlash _ _ true _) =>
          "You may cast this spell as though it had flash."
        | .play (.castAsThoughFlash _ (.hasType .creature) false (some 1)) =>
          "The first creature spell you cast each turn can be cast as though it had flash."
        | .play (.castAsThoughFlash _ (.all #[]) false none) =>
          "You may cast spells as though they had flash."
        | .play (.castAsThoughFlash _ pred false _) =>
          s!"You may cast {toOracleStr pred { ctx with plural := true, capitalize := false }} spells as though they had flash."
        | .play (.spellCantBeCountered none) => "This spell can't be countered."
        | .play (.spellCantBeCountered (some pred)) =>
          s!"{toOracleStr pred { ctx with plural := true, capitalize := true }} spells can't be countered."
        | .play (.nextSpellCantBeCountered _ _) =>
          "The next spell you cast can't be countered."
        | .play (.grantKeywordToSpells _ pred kw nextOnly) =>
          let kwS := KeywordAbility.toOracleStr { capitalize := false } kw
          let predS := if pred == .anyObject then "" else s!"{toOracleStr pred { ctx with plural := false, capitalize := false }} "
          if nextOnly then
            s!"The next {predS}spell you cast has {kwS}."
          else
            s!"{capitalizeAscii predS}spells you cast have {kwS}."
        | .play (.castRestriction c) =>
          s!"You can't cast this spell unless {renderConditionClause ctx c}."
        | .play .mayBeginOnBattlefield =>
          "If this card is in your opening hand, you may begin the game with it on the battlefield."
        | .play .canBeCommander =>
          "This planeswalker can be your commander."
        | .play (.activateLoyaltyAsInstant _ _) =>
          "You may activate loyalty abilities of planeswalkers you control on any player's turn any time you could cast an instant."
        | .combat (.cantAttack s) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"{subj} can't attack."
        | .combat (.cantAttackAlone s) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"{subj} can't attack alone."
        | .combat (.cantAttackUnless s c) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"{subj} can't attack unless {renderConditionClause ctx c}."
        | .combat (.attackTax _ _ cost) =>
          s!"Creatures can't attack you unless their controller pays {cost.toNotation} for each of those creatures."
        | .combat (.attackPlaneswalkerTax _ _ cost) =>
          s!"Creatures can't attack planeswalkers you control unless their controller pays {cost.toNotation} for each of those creatures."
        | .combat (.cantAttackPlayer ap _ _) =>
          s!"{toOracleStr ap { ctx with plural := true, capitalize := true }} can't attack you."
        | .combat (.attacksEachCombatIfAble s) =>
          let (subj, pl) := renderSubjectPhrase ctx s
          s!"{subj} {if pl then "attack" else "attacks"} each combat if able."
        | .combat (.goaded s) =>
          let (subj, pl) := renderSubjectPhrase ctx s
          s!"{subj} {if pl then "are" else "is"} goaded."
        | .combat (.mayExertAsItAttacks s onlyOnce) =>
          let (subj, _) := renderSubjectPhrase ctx s
          if onlyOnce then
            s!"If {subj.toLower} hasn't been exerted this turn, you may exert it as it attacks."
          else
            s!"You may exert {subj.toLower} as it attacks."
        | .combat (.attackDespiteDefender .self) =>
          "This creature can attack as though it didn't have defender."
        | .combat (.attackDespiteDefender (.matching sc)) =>
          let (subj, _) := renderScopeSubject ctx sc
          s!"{capitalizeAscii subj} can attack as though they didn't have defender."
        | .combat (.maxAttackersPerPermanent .self n) =>
          let word := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
          s!"No more than {word} can attack this planeswalker each combat."
        | .combat (.maxAttackersPerPermanent (.matching sc) n) =>
          let (subj, _) := renderScopeSubject ctx sc
          let word := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
          s!"No more than {word} can attack {subj} each combat."
        | .combat (.cantBlock s none) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"{subj} can't block."
        | .combat (.cantBlock s (some c)) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"{subj} can't block unless {renderConditionClause ctx c}."
        | .combat (.cantBlockMatching bp ap) =>
          s!"{toOracleStr bp { ctx with plural := true, capitalize := true }} can't block {toOracleStr ap { ctx with plural := true, capitalize := false }}."
        | .combat (.cantBeBlocked .self) =>
          "This creature can't be blocked."
        | .combat (.cantBeBlocked (.matching sc)) =>
          s!"{toOracleStr sc { ctx with plural := true, capitalize := true }} can't be blocked."
        | .combat (.cantBeBlockedBy s (.isToken true)) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"{subj} can't be blocked by tokens."
        | .combat (.cantBeBlockedBy s bp) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"{subj} can't be blocked by {toOracleStr bp { ctx with plural := true, capitalize := false }}."
        | .combat (.minBlockers s n) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"{subj} can't be blocked except by {englishNumber n} or more creatures."
        | .combat (.maxBlockers s n) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"{subj} can't be blocked by more than {englishNumber n} creature(s)."
        | .combat (.assignCombatDamageByToughness sc true) =>
          let (subj, _) := renderScopeSubject ctx sc
          let head := if subj == "creatures you control" then "Each creature you control" else capitalizeAscii subj
          s!"{head} with toughness greater than its power assigns combat damage equal to its toughness rather than its power."
        | .combat (.assignCombatDamageByToughness sc false) =>
          let (subj, _) := renderScopeSubject ctx sc
          s!"{capitalizeAscii subj} assign combat damage equal to their toughness rather than their power."
        | .combat (.assignNegativePowerAsPositive _) =>
          "If this creature's power is negative, it assigns combat damage as though its power were positive."
        | .trigger (.extraTrigger sc _ (some (.gainedLife _))) =>
          let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
          s!"If you gaining life causes a triggered ability of {indefinite noun} {noun} to trigger, that ability triggers an additional time."
        | .trigger (.extraTrigger sc _ (some (.permanentEntered pred))) =>
          let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
          let entS := toOracleStr pred { ctx with plural := false, capitalize := false }
          s!"If {indefinite entS} {entS} entering causes a triggered ability of {indefinite noun} {noun} to trigger, that ability triggers an additional time."
        | .trigger (.extraTrigger sc _ (some ev)) =>
          let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
          let evS := toOracleStr (Condition.turnHistory (.eventOccurredThisTurn .you ev)) { ctx with capitalize := false }
          s!"If {evS} causes a triggered ability of {indefinite noun} {noun} to trigger, that ability triggers an additional time."
        | .trigger (.extraTrigger sc _ none) =>
          if sc == StaticAbility.scopeEquippedCreature then
            "If a triggered ability of equipped creature triggers, that ability triggers an additional time."
          else
            match sc.pred with
            | .all #[.hasSubtype (.literal sub), .controlledBy .you] =>
              s!"If a triggered ability of {indefinite sub.englishName} {sub} you control triggers, that ability triggers an additional time."
            | .all #[.otherThan .this, .any ps, .controlledBy .you] =>
              let parts := ps.toList.filterMap fun
                | .hasSubtype (.literal s) => some s.englishName
                | .hasType t => some t.oracleWord
                | _ => none
              let joined :=
                match parts with
                | [a] => a
                | [a, b] => s!"{a} or {b}"
                | xs => String.intercalate ", " xs
              s!"If a triggered ability of another {joined} you control triggers, that ability triggers an additional time."
            | _ =>
              let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
              s!"If a triggered ability of {noun} triggers, that ability triggers an additional time."
        | .trigger (.suppressEnteringTriggers sc) =>
          let predStr :=
            if sc.pred == .any #[.hasType .artifact, .hasType .creature] then
              "Artifacts and creatures"
            else toOracleStr sc { ctx with plural := true, capitalize := true }
          s!"{predStr} entering the battlefield don't cause abilities to trigger."
        | .game (.doesntUntapDuringUntapStep s none) =>
          let (subj, pl) := renderSubjectPhrase ctx s
          let verb := if pl then "don't" else "doesn't"
          let poss := if s == .self then "your" else "its controller's"
          s!"{subj} {verb} untap during {poss} untap step."
        | .game (.doesntUntapDuringUntapStep s (some c)) =>
          let (subj, pl) := renderSubjectPhrase ctx s
          let verb := if pl then "don't" else "doesn't"
          s!"{subj} {verb} untap during your untap step unless {renderConditionClause ctx c}."
        | .game (.untapDuringOthersUntapStep sc) =>
          let (subj, _) := renderScopeSubject ctx sc
          s!"Untap all {subj} during each other player's untap step."
        | .game (.mayChooseNotToUntap s) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"You may choose not to untap {subj.toLower} during your untap step."
        | .game (.cantBecomeUntapped s) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"{subj} can't become untapped."
        | .game (.crewStationPowerMultiplier s factor) =>
          let (subj, _) := renderSubjectPhrase ctx s
          let multWord := match factor with | 2 => "doubled" | 3 => "tripled" | n => s!"multiplied by {n}"
          s!"{subj} stations Spacecraft and crews Vehicles as though its power were {multWord}."
        | .game (.cantBeBeamedUp s) =>
          let (subj, _) := renderSubjectPhrase ctx s
          s!"{subj} can't be beamed up."
        | .game (.cantPhaseIn sc) =>
          if sc.pred == .anyObject then "Permanents can't phase in."
          else
            let (subj, _) := renderScopeSubject ctx sc
            s!"{capitalizeAscii subj} can't phase in."
        | .game (.cantBeTargetedBy s srcPred ctrl abOnly) =>
          let (subj, _) := renderSubjectPhrase ctx s
          let kS := if abOnly then "abilities" else "spells or abilities"
          let srcS := match srcPred with
            | .hasType t => s!"{t.oracleWord} sources"
            | .hasColor (.literal c) => s!"{c.englishName} sources"
            | p => s!"{toOracleStr p { ctx with plural := false, capitalize := false }} sources"
          let ctrlS := match ctrl with
            | .opponent => " your opponents control"
            | .you => " you control"
            | .any => ""
            | pf => s!" {toOracleStr pf { ctx with capitalize := false }} control"
          s!"{subj} can't be the target of {kS} from {srcS}{ctrlS}."
        | .game (.lockNonManaDuringPhase ph _) =>
          s!"During {ph.englishName}, players can't cast spells or activate abilities that aren't mana abilities."
        | .game (.planeswalkersSurviveZeroLoyalty sc) =>
          let (subj, _) := renderScopeSubject ctx sc
          s!"{capitalizeAscii subj} aren't put into their owners' graveyards for having 0 loyalty."
        | .game (.cantHaveCountersPutOn sc (some k)) =>
          let (subj, _) := renderScopeSubject ctx sc
          s!"{capitalizeAscii subj} can't have {k.oracleName} counters put on them."
        | .game (.cantHaveCountersPutOn sc none) =>
          let (subj, _) := renderScopeSubject ctx sc
          s!"{capitalizeAscii subj} can't have counters put on them."
        | .game (.legendRuleDisabled _) =>
          "The \"legend rule\" doesn't apply to permanents you control."
        | .costMod _ _ _ =>
          "Spells and abilities cost different mana."
        | .all _ => ""
      match flat.toList with
      | [.game (.doesntUntapDuringUntapStep s none), .game (.cantBeBeamedUp s')] =>
        if s == s' then
          let (subj, pl) := renderSubjectPhrase ctx s
          let verb := if pl then "don't" else "doesn't"
          let poss := if s == .self then "your" else "its controller's"
          s!"{subj} {verb} untap during {poss} untap step and can't be beamed up."
        else String.intercalate " " (flat.toList.map renderOne)
      | _ => String.intercalate " " (flat.toList.map renderOne)
  match cond? with
  | none => body
  | some .isYourTurn =>
    if body == "Your opponents can't cast spells." then
      "Your opponents can't cast spells during your turn."
    else
      let lowBody := match body.toList with
        | [] => ""
        | c :: cs => String.ofList (c.toLower :: cs)
      s!"During your turn, {lowBody}"
  | some (.all #[.isYourTurn, .any #[.duringPhase .precombatMain, .duringPhase .postcombatMain]]) =>
    let lowBody := match body.toList with
      | [] => ""
      | c :: cs => String.ofList (c.toLower :: cs)
    s!"During your main phase, {lowBody}"
  | some c =>
    match rule with
    | .play (.castAsThoughFlash _ _ true _) =>
      s!"You may cast this spell as though it had flash if {renderConditionClause ctx c}."
    | .combat (.cantBeBlocked .self) =>
      match c with
      | .forAll .this (.stat .power .le (.const n)) =>
        s!"This creature can't be blocked if its power is {n} or less."
      | _ =>
        let lowBody := match body.toList with
          | [] => ""
          | ch :: cs => String.ofList (ch.toLower :: cs)
        s!"As long as {renderConditionClause ctx c}, {lowBody}"
    | _ =>
      let lowBody := match body.toList with
        | [] => ""
        | ch :: cs => String.ofList (ch.toLower :: cs)
      s!"As long as {renderConditionClause ctx c}, {lowBody}"

private def renderCostMod (ctx : PrintCtx) (cond? : Option Condition) (tgt : CostTargetSpec)
    (mod : CostModification) : String :=
  match tgt, mod with
  | .thisSpell, .alternativeFree =>
    match cond? with
    | some c => s!"If {renderConditionClause ctx c}, you may cast this spell without paying its mana cost."
    | none => "You may cast this spell without paying its mana cost."
  | .thisSpell, .reduceGeneric amt =>
    let (amtSym, whereClause) :=
      match amt with
      | .const n => (s!"\{{n.toNat}}", "")
      | _ => ("{X}", s!", where X is {toOracleStr amt { ctx with capitalize := false }}")
    let condClause :=
      match cond? with
      | none => ""
      | some c => s!" if {renderConditionClause ctx c}"
    s!"This spell costs {amtSym} less to cast{condClause}{whereClause}."
  | .thisSpell, .increaseGeneric amt =>
    let amtSym := match amt with | .const n => s!"\{{n.toNat}}" | _ => "{X}"
    s!"This spell costs {amtSym} more to cast."
  | .spells caster pred nth? notFrom? az, mod =>
    let dir := match mod with
      | .reduceGeneric _ => "less"
      | .increaseGeneric _ => "more"
      | .alternativeFree => "free"
    let (amtSym, whereClause) :=
      match mod with
      | .reduceGeneric (.const n) | .increaseGeneric (.const n) => (s!"\{{n.toNat}}", "")
      | .reduceGeneric (.objectStat .power .attachedHost) =>
        ("{X}", ", where X is equipped creature's power")
      | .reduceGeneric (.objectStat .power .this) =>
        ("{X}", ", where X is this creature's power")
      | .reduceGeneric v | .increaseGeneric v =>
        ("{X}", s!", where X is {toOracleStr v { ctx with capitalize := false }}")
      | .alternativeFree => ("{0}", "")
    let whoS :=
      match caster with
      | { relation := .you, pred := .any } => "you cast"
      | { relation := .opponent, pred := .any } => "your opponents cast"
      | pf => s!"{toOracleStr pf { ctx with capitalize := false }} casts"
    let isEminence := az.contains .command
    let (subj, isSing) :=
      match nth?, notFrom?, pred with
      | some 1, none, .hasType .creature => (s!"The first creature spell {whoS} each turn", true)
      | none, some .hand, .all #[] => (s!"Spells {whoS} from anywhere other than your hand", false)
      | none, none, .all #[] => (s!"Spells {whoS}", false)
      | none, none, .all #[.otherThan .this, .hasSubtype (.literal s)] =>
        (s!"Other {s} spells {whoS}", false)
      | none, none, .hasSubtype (.literal s) => (s!"{s} spells {whoS}", false)
      | none, none, .hasType t => (s!"{t} spells {whoS}", false)
      | none, none, .hasSupertype s => (s!"{s} spells {whoS}", false)
      | none, none, .not (.hasType .creature) => (s!"Noncreature spells {whoS}", false)
      | none, none, .any #[.hasType .instant, .hasType .sorcery] =>
        (s!"Instant and sorcery spells {whoS}", false)
      | none, none, .all #[.any #[.hasType .instant, .hasType .sorcery], .stat .manaValue .ge (.const n)] =>
        (s!"Instant and sorcery spells {whoS} with mana value {n} or greater", false)
      | _, _, _ =>
        let pS := toOracleStr pred { ctx with plural := false, capitalize := true }
        (s!"{pS} spells {whoS}", false)
    let verb := if isSing then "costs" else "cost"
    let eminPrefix := if isEminence then "Eminence — " else ""
    let eminSuffix :=
      if isEminence then " as long as this creature is in the command zone or on the battlefield"
      else ""
    s!"{eminPrefix}{subj} {verb} {amtSym} {dir} to cast{whereClause}{eminSuffix}."
  | .abilities _ tag? sc tgt? nth?, mod =>
    match tag?, tgt?, nth?, mod with
    | some (.equip _), some (.sameAs .this), none, .reduceGeneric (.const n) =>
      s!"Equip abilities you activate that target this creature cost \{{n.toNat}} less to activate."
    | some (.equip _), none, some 1, .alternativeFree =>
      let prefixS := match cond? with
        | some c => s!"As long as {renderConditionClause ctx c}, "
        | none => ""
      s!"{prefixS}you may pay \{0} rather than pay the equip cost of the first equip ability you activate each turn."
    | some .powerUp, none, none, .reduceGeneric (.const n) =>
      let (scS, _) := renderScopeSubject ctx sc
      s!"Power-up abilities of {scS} cost \{{n.toNat}} less to activate."
    | _, _, _, .reduceGeneric (.const n) =>
      let (scS, _) := renderScopeSubject ctx sc
      s!"Activated abilities of {scS} cost \{{n.toNat}} less to activate."
    | _, _, _, .increaseGeneric (.const n) =>
      let (scS, _) := renderScopeSubject ctx sc
      s!"Activated abilities of {scS} cost \{{n.toNat}} more to activate."
    | _, _, _, _ => "Activated abilities cost different mana to activate."

private def renderEnchant (ctx : PrintCtx) (slot : TargetSlot) : String :=
  match slot.domain with
  | .object zs pred@(.any #[.hasType .artifact, .all #[.not (.hasSubtype (.literal s)), .hasType .enchantment]])
  | .object zs pred@(.any #[.hasType .artifact, .all #[.hasType .enchantment, .not (.hasSubtype (.literal s))]]) =>
    if s == .aura then "Enchant artifact or non-Aura enchantment"
    else s!"Enchant {toOracleStr ({ zones := zs, pred } : ObjectFilter) { ctx with plural := false, capitalize := false }}"
  | .object _ (.all #[.hasType .creature, .controlledBy { relation := .you, pred := .any }]) =>
    "Enchant creature you control"
  | .object zs pred =>
    s!"Enchant {toOracleStr ({ zones := zs, pred } : ObjectFilter) { ctx with plural := false, capitalize := false }}"
  | .player pf =>
    s!"Enchant {toOracleStr pf { ctx with plural := false, capitalize := false }}"
  | other => s!"Enchant {toOracleStr other { ctx with capitalize := false }}"

/-! ### 5. Unified Mutual `ToOracle` Printer Block -/

mutual

private partial def printGrantedAbilityQuote? : GrantedAbility → Option String
  | .activated ab =>
    if ab.cost == CostSpec.tapOnly &&
        ab.effect.body == .player (.addMana .you { spec := .oneOf .anyColor (.const 1) }) then
      some "{T}: Add one mana of any color."
    else if ab.cost == CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self] &&
        ab.effect.body == .player (.addMana .you { spec := .oneOf .anyColor (.const 1) }) then
      some "{T}, Sacrifice this token: Add one mana of any color."
    else if ab.cost == CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self] then
      match ab.effect.body with
      | .player (.addMana .you { spec := .oneOf .anyColor (.const n), .. }) =>
        some s!"\{T}, Sacrifice this token: Add {englishNumber n.toNat} mana of any one color."
      | _ => some (printActivatedAbility { selfRef := "this token" } ab)
    else if ab.tag? == some (.equip none) then
      some s!"Equip {ab.cost.mana}"
    else
      some (printActivatedAbility { selfRef := "this token" } ab)
  | .triggered ab =>
    match ab.pattern, ab.effect.body with
    | .thisAttacks, .optional .you none
        (.moveZone (.topOfLibrary .you (.const n)) .graveyard .mill _) .noop 1 =>
      if n == 1 then some "Whenever this token attacks, you may mill a card."
      else some s!"Whenever this token attacks, you may mill {n.toNat} cards."
    | .thisAttacks, .player (.scry .you (.const n)) =>
      some s!"Whenever this token attacks, scry {n.toNat}."
    | .thisAttacks, .player (.surveil .you (.const n)) =>
      some s!"Whenever this token attacks, surveil {n.toNat}."
    | .thisAttacks, .moveZone (.target 0) .graveyard .destroy _ =>
      if ab.effect.targets == .land then
        some "Whenever this token attacks, destroy target land."
      else some (printTriggeredAbility ab)
    | .gainLife .you, .permanent (.modifyCounters (.put .plusOnePlusOne (.const n)) .this none) =>
      if n == 1 then some "Whenever you gain life, put a +1/+1 counter on this token."
      else some s!"Whenever you gain life, put {plusOnePlusOneCountersPhrase n.toNat} on this token."
    | .landYouControlEnters, .permanent (.modifyCounters (.put .plusOnePlusOne (.const n)) .this none) =>
      if n == 1 then some "Whenever a land you control enters, put a +1/+1 counter on this token."
      else some s!"Whenever a land you control enters, put {plusOnePlusOneCountersPhrase n.toNat} on this token."
    | .stepBegins .end (.player .any), .moveZone .this .graveyard .sacrifice _ =>
      match ab.interveningIf? with
      | some c => some s!"At the beginning of the end step, if {toOracleStr c { capitalize := false }}, sacrifice this token."
      | none => some "At the beginning of the end step, sacrifice this token."
    | _, _ => some (printTriggeredAbility ab)
  | .static sa =>
    match sa with
    | .ruleModifying none (.combat (.cantBlock .self none)) =>
      some "This token can't block."
    | .ruleModifying none (.combat (.attacksEachCombatIfAble .self)) =>
      some "This token attacks each combat if able."
    | .ruleModifying none (.combat (.maxBlockers .self n)) =>
      let w := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
      some s!"This token can't be blocked by more than {w}."
    | .ruleModifying none (.game (.cantPhaseIn _)) =>
      some "Permanents can't phase in."
    | .continuous none _ (.modifyPT (.const p) (.const t)) =>
      let ps := if p >= 0 then s!"+{p}" else s!"{p}"
      let ts := if t >= 0 then s!"+{t}" else s!"{t}"
      some s!"Equipped creature gets {ps}/{ts}"
    | .characteristicDefining (.setPT (some p) (some t)) =>
      if p == t then
        some s!"This creature's power and toughness are each equal to {toOracleStr p { capitalize := false }}."
      else
        some s!"This creature's power is equal to {toOracleStr p { capitalize := false }} and its toughness is equal to {toOracleStr t { capitalize := false }}."
    | _ => some (printStaticAbility { selfRef := "this token" } sa)
  | .keyword _ => none

private partial def printCopyModPhrase? : CopyModification → Option String
  | .setName name => some s!"its name is {name}"
  | .setBasePT p t => some s!"it's {p}/{t}"
  | .addSupertypes sups =>
    if sups.isEmpty then none
    else some s!"it's {String.intercalate " " (sups.toList.map Supertype.oracleWord)}"
  | .addTypes tys =>
    if tys.isEmpty then none
    else some s!"it's {String.intercalate " " (tys.toList.map CardType.oracleWord)} in addition to its other types"
  | .addSubtypes subs =>
    if subs.isEmpty then none
    else some s!"it's a {String.intercalate " " (subs.toList.map CardSubtype.englishName)} in addition to its other types"
  | .replaceCreatureSubtypes subs =>
    if subs.isEmpty then none
    else some s!"its creature types are {String.intercalate " " (subs.toList.map CardSubtype.englishName)}"
  | .addColors cols =>
    let cs := cols.toList.map Color.englishName
    if cs.isEmpty then none
    else some s!"it's {String.intercalate " and " cs} in addition to its other colors"
  | .removeSupertype s => some s!"it isn't {s.oracleWord}"
  | .addKeywords kws =>
    if kws.isEmpty then none
    else some s!"it has {KeywordAbility.joinedAnd kws}"
  | .addAbilities abs =>
    let qs := abs.toList.filterMap printGrantedAbilityQuote?
    if qs.isEmpty then none
    else some s!"it has {String.intercalate " and " (qs.map fun q => s!"\"{q}\"")}"

private partial def printCustomTokenNoun (s : CustomTokenSpec) : String :=
  let supParts := s.supertypes.toList.map Supertype.oracleWord
  let ptParts :=
    match s.power?, s.toughness? with
    | some p, some t => [s!"{toOracleStr p}/{toOracleStr t}"]
    | _, _ => []
  let colorParts :=
    if s.colors.isColorless then ["colorless"]
    else [String.intercalate " and " (s.colors.toList.map Color.englishName)]
  let subtypeParts := s.subtypes.toList.map CardSubtype.englishName
  let typeParts := s.types.toList.map CardType.oracleWord
  let extraKws := s.abilities.filterMap fun | .keyword k => some k | _ => none
  let kwList := KeywordAbility.toOracleList (s.keywords ++ extraKws)
  let kwSuffix :=
    if kwList.isEmpty then []
    else ["with " ++ String.intercalate " and " kwList]
  let defaultName := String.intercalate " " subtypeParts
  let nameSuffix :=
    match s.name? with
    | some n => if n == defaultName then [] else [s!"named {n}"]
    | none => []
  let abilityQuotes := s.abilities.toList.filterMap printGrantedAbilityQuote?
  let abilitySuffix :=
    if abilityQuotes.isEmpty then []
    else ["with " ++ String.intercalate " and " (abilityQuotes.map fun q => s!"\"{q}\"")]
  String.intercalate " "
    (supParts ++ ptParts ++ colorParts ++ subtypeParts ++ typeParts ++
      ["token"] ++ kwSuffix ++ nameSuffix ++ abilitySuffix)

private partial def printTokenNoun : TokenSpec → String
  | .predefined p => p.oracleNoun
  | .custom s => printCustomTokenNoun s
  | .copyOf ref mods =>
    let refS := toOracleStr ref { capitalize := false }
    let modParts := mods.toList.filterMap printCopyModPhrase?
    if modParts.isEmpty then s!"token that's a copy of {refS}"
    else s!"token that's a copy of {refS}, except {String.intercalate ", " modParts}"

private partial def printTokenPluralNoun (t : TokenSpec) : String :=
  (printTokenNoun t).replace "token" "tokens"

private partial def printTokenCreatePhrase (t : TokenSpec) (n : Nat) (tapped := false) : String :=
  let tappedS := if tapped then "tapped " else ""
  if n == 1 then
    s!"create a {tappedS}{printTokenNoun t}"
  else
    s!"create {englishNumber n} {tappedS}{printTokenPluralNoun t}"


private partial def printReplSpec (ctx : PrintCtx) (targets : TargetSpec) : StaticReplacementSpec → String
  | .entersTapped s none =>
    let sStr := match s with | .self => ctx.selfRef | .matching f => toOracleStr f { ctx with capitalize := false }
    s!"{sStr} enters tapped"
  | .entersTapped s (some c) =>
    let sStr := match s with | .self => ctx.selfRef | .matching f => toOracleStr f { ctx with capitalize := false }
    s!"{sStr} enters tapped unless {toOracleStr c { ctx with capitalize := false }}"
  | .entersTappedUnlessPay cs => s!"{ctx.selfRef} enters tapped unless you pay {cs.toNotation}"
  | .entersUntapped sc => s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} enter untapped"
  | .entersTappedAndAttacking sc => s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} enter tapped and attacking"
  | .entersWithCounters s k v add =>
    let sStr := match s with | .self => ctx.selfRef | .matching f => toOracleStr f { ctx with capitalize := false }
    let cnt := match printCountInt v with | some n => k.countersPhrase n | none => s!"{printVal ctx v} {k.oracleName} counters"
    s!"{sStr} enters with {if add then "additional " else ""}{cnt} on it"
  | .entersWithDesignation tag => s!"{ctx.selfRef} enters {reprStr tag}"
  | .asEntersChoose kind => s!"as {ctx.selfRef} enters, choose {reprStr kind}"
  | .asEntersMayCopy f _ _ _ => s!"as {ctx.selfRef} enters, you may have it enter as a copy of {toOracleStr f { ctx with capitalize := false }}"
  | .exileInsteadOfDying sc bonus? =>
    let bS := match bonus? with | some tok => s!" and {printTokenCreatePhrase tok 1}" | none => ""
    if sc == { zones := .battlefield, pred := .sameAs (.target 0) } then
      s!"if that creature would die this turn, exile it instead{bS}"
    else
      s!"if {toOracleStr sc { ctx with capitalize := false }} would die, exile it instead{bS}"
  | .saveFromDestroyRemoveCounters sc k =>
    s!"if {toOracleStr sc { ctx with capitalize := false }} would be destroyed, instead remove all {k.oracleName} counters from it and all damage already dealt to it is healed"
  | .multiplyTokens _ factor => s!"if one or more tokens would be created under your control, {factor} times that many are created instead"
  | .extraTokenWith _ pred tok cnt => s!"when creating {toOracleStr pred { ctx with capitalize := false }} tokens, also {printTokenCreatePhrase tok cnt}"
  | .replaceTokens _ fromP repl => s!"replace {toOracleStr fromP { ctx with capitalize := false }} tokens with {printTokenNoun repl}"
  | .extraDraw _ n exc => s!"draw {n} cards instead{if exc then " except first draw step" else ""}"
  | .extraDrawOnConnive _ sc n => s!"when {toOracleStr sc { ctx with capitalize := false }} connives, draw {n} extra card(s)"
  | .modifyCountersPut sc k? _ add mult =>
    let kS := match k? with | some k => s!"{k.oracleName} " | none => ""
    let scS := toOracleStr sc { ctx with plural := false, capitalize := false }
    if mult > 1 && add == 0 then
      s!"if one or more {kS}counters would be put on {indefinite scS} {scS}, put {timesPhrase mult} that many instead"
    else if k?.isNone && add == 1 && mult == 1 then
      s!"if one or more counters would be put on {indefinite scS} {scS}, that many plus one of each of those kinds of counters are put on it instead"
    else
      s!"if one or more {kS}counters would be put on {indefinite scS} {scS}, that many plus {englishNumber add} {kS}counters are put on it instead"
  | .preventDamage s none =>
    let sStr :=
      match s with
      | .self => ctx.selfRef
      | .matching { pred := .sameAs (.target i), .. } => printObjRef ctx targets (.target i)
      | .matching f => toOracleStr f { ctx with capitalize := false }
    s!"prevent all damage that would be dealt by {sStr}"
  | .preventDamage s (some amt) =>
    let sStr :=
      match s with
      | .self => ctx.selfRef
      | .matching { pred := .sameAs (.target i), .. } => printObjRef ctx targets (.target i)
      | .matching f => toOracleStr f { ctx with capitalize := false }
    s!"prevent the next {printVal ctx amt} damage that would be dealt to {sStr}"
  | .preventDamageToPlayer w none =>
    let wS := if w == .you then "you" else toOracleStr w { ctx with capitalize := false }
    s!"prevent all damage that would be dealt to {wS}"
  | .preventDamageToPlayer w (some amt) =>
    let wS := if w == .you then "you" else toOracleStr w { ctx with capitalize := false }
    s!"prevent the next {printVal ctx amt} damage that would be dealt to {wS}"
  | .modifyDamage sc noncombat _ mult add =>
    s!"{if noncombat then "noncombat " else ""}damage from {toOracleStr sc { ctx with capitalize := false }} is multiplied by {mult} plus {printVal ctx add}"
  | .healOtherDamageWhenDealt _ => "prevent damage and gain that much life"
  | .unspentManaBecomesColorless _ => "you don't lose unspent mana; it becomes colorless"
  | .exileOnLeaveStack => "if this spell would leave the stack, exile it instead"
  | .entersTappedAndAttackingSameDefender => "enters tapped and attacking the same defender"
  | .modifyLifeGain _ 0 2 => "if you would gain life, you gain twice that much life instead"
  | .modifyLifeGain _ add mult =>
    if mult > 1 then s!"if you would gain life, you gain {timesPhrase mult} that much life instead"
    else s!"if you would gain life, you gain that much life plus {add} instead"
  | .replaceDrawWithRevealUntil _ opt =>
    s!"if you would draw a card, you {if opt then "may instead" else "instead"} choose land or nonland and reveal cards from the top of your library until you reveal a card of the chosen kind"
  | .all xs =>
    String.intercalate ". " (xs.toList.map fun x => printReplSpec ctx targets x)


partial def printInstructionWith (ctx : PrintCtx) (targets : TargetSpec) (i : Instruction)
    (anaphor0 : Array Nat := #[]) : String :=
  match i with
  | .noop => ""
  | .seq steps =>
    let joined :=
      match steps.toList with
      | [.player (.drawCards .you n),
         .moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard { choice? := some ch, .. }] =>
        let a := printInstructionWith { ctx with capitalize := false } targets (.player (.drawCards .you n)) anaphor0
        let b := printInstructionWith { ctx with capitalize := false } targets
          (.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard { choice? := some ch }) anaphor0
        if ch.unlessMatching?.isSome then s!"{a}. Then {b}"
        else s!"{a}, then {b}"
      | [.player (.drawCards who n), .life (.lose who2 m)] =>
        if who == who2 then
          let cardsS := match printCountInt n with | some k => cardPhrase k | none => s!"{printVal ctx n} cards"
          match who with
          | .you => s!"you draw {cardsS} and lose {printVal ctx m} life"
          | p => s!"{printPlayerRef ctx targets p anaphor0} draws {cardsS} and loses {printVal ctx m} life"
        else
          let a := printInstructionWith { ctx with capitalize := false } targets (.player (.drawCards who n)) anaphor0
          let seen1 := mergeSlots anaphor0 (playerMentionedSlots who)
          let b := printInstructionWith { ctx with capitalize := false } targets (.life (.lose who2 m)) seen1
          s!"{a}. {capitalizeAscii b}"
      | [.player (.drawCards who n), .life (.gain who2 m)] =>
        if who == who2 then
          let cardsS := match printCountInt n with | some k => cardPhrase k | none => s!"{printVal ctx n} cards"
          match who with
          | .you => s!"you draw {cardsS} and gain {printVal ctx m} life"
          | p => s!"{printPlayerRef ctx targets p anaphor0} draws {cardsS} and gains {printVal ctx m} life"
        else
          let a := printInstructionWith { ctx with capitalize := false } targets (.player (.drawCards who n)) anaphor0
          let seen1 := mergeSlots anaphor0 (playerMentionedSlots who)
          let b := printInstructionWith { ctx with capitalize := false } targets (.life (.gain who2 m)) seen1
          s!"{a}. {capitalizeAscii b}"
      | [.installEffect (.applyContinuous dur1 aff1 m1),
         .installEffect (.applyContinuous dur2 aff2 m2)] =>
        if dur1 == dur2 && aff1 == aff2 then
          printInstructionWith { ctx with capitalize := false } targets
            (.installEffect (.applyContinuous dur1 aff1 (.all #[m1, m2]))) anaphor0
        else
          let a := printInstructionWith { ctx with capitalize := false } targets (.installEffect (.applyContinuous dur1 aff1 m1)) anaphor0
          let seen1 := mergeSlots anaphor0 (objMentionedSlots aff1)
          let b := printInstructionWith { ctx with capitalize := false } targets (.installEffect (.applyContinuous dur2 aff2 m2)) seen1
          s!"{a}. {capitalizeAscii b}"
      | _ =>
        let parts : List String := Id.run do
          let mut out : List String := []
          let mut seen := anaphor0
          for st in steps do
            let s := printInstructionWith { ctx with capitalize := false } targets st seen
            if !s.isEmpty then out := out ++ [s]
            seen := mergeSlots seen (instrMentionedSlots st)
          return out
        match parts with
        | [] => ""
        | [p] => p
        | first :: rest =>
          String.intercalate ". " (first :: rest.map capitalizeAscii)
    applyCap ctx joined
  | .bind _ step cont =>
    let a := printInstructionWith { ctx with capitalize := false } targets step anaphor0
    let seen1 := mergeSlots anaphor0 (instrMentionedSlots step)
    let b := printInstructionWith { ctx with capitalize := false } targets cont seen1
    let joined := if a.isEmpty then b else if b.isEmpty then a else s!"{a}. {capitalizeAscii b}"
    applyCap ctx joined
  | .ifCond cond t e =>
    let condS := toOracleStr cond { ctx with capitalize := false }
    let tTargets : TargetSpec :=
      match targets.slots[0]?.bind (·.altDomainIf?) with
      | some (altC, altDom) =>
        if altC == cond then
          { targets with slots := targets.slots.set! 0 { targets.slots[0]! with domain := altDom, altDomainIf? := none } }
        else targets
      | none => targets
    let rec renderScoped (tgts : TargetSpec) (instr : Instruction) (seen : Array Nat) : String :=
      match instr with
      | .seq xs =>
        if xs.size >= 2 then
          let parts : List String := Id.run do
            let mut out : List String := []
            let mut s := seen
            for st in xs do
              let str := renderScoped tgts st s
              if !str.isEmpty then out := out ++ [str]
              s := mergeSlots s (instrMentionedSlots st)
            return out
          String.intercalate "; " parts
        else if xs.size == 1 then renderScoped tgts xs[0]! seen
        else ""
      | .bind _ st c =>
        let a := renderScoped tgts st seen
        let s1 := mergeSlots seen (instrMentionedSlots st)
        let b := renderScoped tgts c s1
        if a.isEmpty then b else if b.isEmpty then a else s!"{a}; {b}"
      | .queueReflexiveTrigger ab =>
        s!"when you do, {renderScoped ab.effect.targets ab.effect.body #[]}"
      | _ => printInstructionWith { ctx with capitalize := false } tgts instr seen
    let base :=
      match cond, t, e with
      | .stepSucceeded _, .queueReflexiveTrigger ab, .noop =>
        let bodyS := printInstructionWith { ctx with capitalize := false } ab.effect.targets ab.effect.body
        let isMulti : Bool :=
          bodyS.contains ". " ||
          match ab.effect.body with
          | .seq xs => decide (xs.size ≥ 2)
          | .bind _ _ _ => true
          | _ => false
        if isMulti then
          s!"when you do, {bodyS}"
        else
          let tS := renderScoped tTargets t anaphor0
          s!"if {condS}, {tS}"
      | _, _, .noop =>
        let tS := renderScoped tTargets t anaphor0
        s!"if {condS}, {tS}"
      | _, _, _ =>
        match cond with
        | .castPred _ =>
          let eS := renderScoped targets e anaphor0
          let hasAltDom :=
            match targets.slots[0]?.bind (·.altDomainIf?) with
            | some (altC, _) => altC == cond
            | none => false
          let seenAfterE := if hasAltDom then anaphor0 else mergeSlots anaphor0 (instrMentionedSlots e)
          let tS := renderScoped tTargets t seenAfterE
          s!"{eS}. If {condS}, {tS} instead"
        | _ =>
          let tS := renderScoped tTargets t anaphor0
          let seenAfterT := mergeSlots anaphor0 (instrMentionedSlots t)
          let eS := renderScoped targets e seenAfterT
          s!"if {condS}, {tS}. Otherwise, {eS}"
    applyCap ctx base
  | .optional who cost? onYes onNo maxTimes =>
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
    let timesS := if maxTimes > 1 then s!" up to {englishNumber maxTimes} times" else ""
    let rec renderScopedOpt (tgts : TargetSpec) (instr : Instruction) (seen : Array Nat) : String :=
      match instr with
      | .seq xs =>
        if xs.size >= 2 then
          let parts : List String := Id.run do
            let mut out : List String := []
            let mut s := seen
            for st in xs do
              let str := renderScopedOpt tgts st s
              if !str.isEmpty then out := out ++ [str]
              s := mergeSlots s (instrMentionedSlots st)
            return out
          String.intercalate "; " parts
        else if xs.size == 1 then renderScopedOpt tgts xs[0]! seen
        else ""
      | .bind _ st c =>
        let a := renderScopedOpt tgts st seen
        let s1 := mergeSlots seen (instrMentionedSlots st)
        let b := renderScopedOpt tgts c s1
        if a.isEmpty then b else if b.isEmpty then a else s!"{a}; {b}"
      | .queueReflexiveTrigger ab =>
        s!"when you do, {renderScopedOpt ab.effect.targets ab.effect.body #[]}"
      | .player (.searchLibrary spec) =>
        if spec.searcher == who && who != .you then
          let s := printSearchLibrary { ctx with capitalize := false } tgts spec seen
          let pfx := s!"{printPlayerRef ctx tgts who seen} searches "
          if s.startsWith pfx then "search " ++ (s.drop pfx.length).copy else s
        else printInstructionWith { ctx with capitalize := false } tgts instr seen
      | _ => printInstructionWith { ctx with capitalize := false } tgts instr seen
    let base :=
      match cost? with
      | some cs =>
        let costPhrase :=
          match cs.items.toList with
          | [.mana _] => s!"pay {cs.toInlinePhrase}"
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
            match onNo with
            | .noop => baseYes
            | _ => s!"{baseYes}. Otherwise, {renderScopedOpt targets onNo seenWho}"
      | none =>
        let baseYes :=
          match onYes with
          | .seq steps =>
            if steps.size == 2 then
              match steps[1]! with
              | .queueReflexiveTrigger ab =>
                let first := printInstructionWith { ctx with capitalize := false } targets steps[0]! seenWho
                let reflS := renderScopedOpt ab.effect.targets ab.effect.body #[]
                s!"{whoS} may {first}{timesS}. When you do, {reflS}"
              | _ =>
                let first := printInstructionWith { ctx with capitalize := false } targets steps[0]! seenWho
                let seen1 := mergeSlots seenWho (instrMentionedSlots steps[0]!)
                let rest := renderScopedOpt targets (.seq (steps.extract 1 steps.size)) seen1
                if rest.isEmpty then s!"{whoS} may {first}{timesS}"
                else s!"{whoS} may {first}{timesS}. If {whoS} {doS}, {rest}"
            else if steps.size >= 2 then
              let first := printInstructionWith { ctx with capitalize := false } targets steps[0]! seenWho
              let seen1 := mergeSlots seenWho (instrMentionedSlots steps[0]!)
              let rest := renderScopedOpt targets (.seq (steps.extract 1 steps.size)) seen1
              if rest.isEmpty then s!"{whoS} may {first}{timesS}"
              else s!"{whoS} may {first}{timesS}. If {whoS} {doS}, {rest}"
            else
              s!"{whoS} may {renderScopedOpt targets onYes seenWho}{timesS}"
          | .bind _ step (.queueReflexiveTrigger ab) =>
            let first := printInstructionWith { ctx with capitalize := false } targets step seenWho
            let reflS := renderScopedOpt ab.effect.targets ab.effect.body #[]
            s!"{whoS} may {first}{timesS}. When you do, {reflS}"
          | .bind _ step cont =>
            let first := printInstructionWith { ctx with capitalize := false } targets step seenWho
            let seen1 := mergeSlots seenWho (instrMentionedSlots step)
            let rest := renderScopedOpt targets cont seen1
            if rest.isEmpty then s!"{whoS} may {first}{timesS}"
            else s!"{whoS} may {first}{timesS}. If {whoS} {doS}, {rest}"
          | _ =>
            s!"{whoS} may {renderScopedOpt targets onYes seenWho}{timesS}"
        match onNo with
        | .noop => baseYes
        | _ => s!"{baseYes}. Otherwise, {renderScopedOpt targets onNo seenWho}"
    let fullBase := if choosePfx.isEmpty then base else s!"{choosePfx}{capitalizeAscii base}"
    applyCap ctx fullBase
  | .unlessPays payer cost ifUnpaid =>
    let payerS := printPlayerRef ctx targets payer anaphor0
    let uS := printInstructionWith { ctx with capitalize := false } targets ifUnpaid anaphor0
    let base := s!"{uS} unless {payerS} pays {cost.toNotation}"
    applyCap ctx base
  | .chooseModes spec =>
    let header := ModalSpec.modalHeader ctx spec
    let modeLines := spec.modes.toList.map fun m =>
      let txt := printInstructionWith { ctx with capitalize := true } m.targets m.body
      let txt := if txt.endsWith "." then txt else s!"{txt}."
      s!"• {txt}"
    String.intercalate " " (header :: modeLines)
  | .forEach iter _ body =>
    let pref :=
      match iter with
      | .eachPlayer pf => s!"for each {toOracleStr pf { ctx with capitalize := false }}"
      | .eachObject o => s!"for each {printObjRef ctx targets o anaphor0}"
      | .eachTargetSlot => "for each target"
      | .repeatTimes c => s!"repeat {printVal ctx c} times"
    applyCap ctx s!"{pref}, {printInstructionWith { ctx with capitalize := false } targets body anaphor0}"
  | .moveZone objs dest verb mods =>
    printMoveZone ctx targets objs dest verb mods anaphor0
  | .create (.tokens who count spec mods) =>
    let n? := printCountInt count
    let tapS := if mods.tapped then "tapped " else ""
    let phrase :=
      match spec with
      | .copyOf ref copyMods =>
        let refS := printObjRef ctx targets ref anaphor0
        let modParts := copyMods.toList.filterMap printCopyModPhrase?
        let exceptS :=
          if modParts.isEmpty then ""
          else s!", except {String.intercalate ", " modParts}"
        match n? with
        | some 1 => s!"create a {tapS}token that's a copy of {refS}{exceptS}"
        | some n => s!"create {englishNumber n} {tapS}tokens that are copies of {refS}{exceptS}"
        | none => s!"create {printVal ctx count} {tapS}tokens that are copies of {refS}{exceptS}"
      | _ =>
        match n? with
        | some n => printTokenCreatePhrase spec n mods.tapped
        | none => s!"create {printVal ctx count} {tapS}{printTokenPluralNoun spec}"
    let enterSfx := printEnterMods ctx targets mods
    let base :=
      match who with
      | .you => s!"{phrase}{enterSfx}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} creates {phrase.drop 7}{enterSfx}"
    applyCap ctx base
  | .create (.emblem who emb) =>
    let parts : List String :=
      (emb.staticAbilities.toList.map fun ab =>
        match ab with
        | .continuous _ _ (.all #[.modifyPT (.const p) (.const t), .grantKeywords ks]) =>
          s!"Creatures you control get {signedStat p}/{signedStat t} and have {KeywordAbility.joinedAnd ks}."
        | .continuous _ _ (.modifyPT (.const p) (.const t)) =>
          s!"Creatures you control get {signedStat p}/{signedStat t}."
        | .ruleModifying none r =>
          s!"{capitalizeAscii (printRuleMod ctx targets none r)}."
        | .replacement none spec =>
          s!"{capitalizeAscii (printReplSpec ctx targets spec)}."
        | ab => printStaticAbility { ctx with capitalize := true } ab) ++
      (emb.triggeredAbilities.toList.map fun ab =>
        s!"{toOracleStr ab.pattern { ctx with capitalize := true }}, {printInstructionWith { ctx with capitalize := false } ab.effect.targets ab.effect.body}.") ++
      (emb.activatedAbilities.toList.map fun ab =>
        s!"{ab.cost.toNotation}: {printInstructionWith { ctx with capitalize := true } ab.effect.targets ab.effect.body}.")
    let bodyS := if parts.isEmpty then "" else s!" with \"{String.intercalate " " parts}\""
    let whoS := match who with | .you => "you get" | p => s!"{printPlayerRef ctx targets p anaphor0} gets"
    applyCap ctx s!"{whoS} an emblem{bodyS}"
  | .permanent (.setTapped objs tap ch?) =>
    let verb := if tap then "tap" else "untap"
    let base := match ch? with
      | some ch => s!"{verb} {printMoveChoice ctx targets ch} among {printObjRef ctx targets objs anaphor0}"
      | none => s!"{verb} {printObjRef ctx targets objs anaphor0}"
    applyCap ctx base
  | .permanent (.modifyCounters mode objs ch?) =>
    let subj := match ch? with
      | some ch => s!"{printMoveChoice ctx targets ch} among {printObjRef ctx targets objs anaphor0}"
      | none => printEachObj ctx targets objs anaphor0
    let base :=
      match mode with
      | .put k v =>
        match v with
        | .aggregate .count .one (.inZones _ (.all #[.hasType .creature, .controlledBy { relation := _, pred := .matchesExpr (.target i) }])) =>
          s!"put {k.countersPhrase 1} on {subj} for each creature {printPlayerRef ctx targets (.target i) anaphor0} controls"
        | _ =>
          let cntS :=
            match printCountInt v with
            | some n => k.countersPhrase n
            | none => s!"{printVal ctx v} {k.oracleName} counters"
          s!"put {cntS} on {subj}"
      | .distribute k v =>
        let cntS :=
          match printCountInt v with
          | some n => k.countersPhrase n
          | none => s!"{printVal ctx v} {k.oracleName} counters"
        s!"distribute {cntS} among {printObjRef ctx targets objs anaphor0}"
      | .remove k? c =>
        let kindS := match k? with | some k => s!"{k.oracleName} " | none => ""
        s!"remove {printExprCount ctx c} {kindS}counter(s) from {subj}"
      | .moveAll fromObj k? =>
        let kindS := match k? with | some k => s!"{k.oracleName} " | none => ""
        s!"move all {kindS}counters from {printObjRef ctx targets fromObj anaphor0} onto {subj}"
      | .moveOne fromObj k =>
        s!"move a {k.oracleName} counter from {printObjRef ctx targets fromObj anaphor0} onto {subj}"
      | .copyFromLki fromObj =>
        s!"put counters matching {printObjRef ctx targets fromObj anaphor0}'s counters on {subj}"
      | .copyMissingKeywords fromObj =>
        s!"put each keyword counter on {subj} for each keyword {printObjRef ctx targets fromObj anaphor0} has"
      | .double k? =>
        let kindS := match k? with | some k => s!"{k.oracleName} " | none => ""
        s!"double the number of {kindS}counters on {subj}"
      | .putAnotherOfChosen =>
        s!"choose a counter on {subj}. Put another counter of that kind on it"
    applyCap ctx base
  | .permanent (.attach a b chooseFromPool) =>
    let aS := printObjRef ctx targets a anaphor0
    let bS := printObjRef ctx targets b anaphor0
    let base := if chooseFromPool then s!"attach {aS} (chosen) to {bS}" else s!"attach {aS} to {bS}"
    applyCap ctx base
  | .permanent (.transform objs) =>
    applyCap ctx s!"transform {printObjRef ctx targets objs anaphor0}"
  | .permanent (.turnFaceUp objs) =>
    applyCap ctx s!"turn {printObjRef ctx targets objs anaphor0} face up"
  | .permanent (.phaseOut objs untilP?) =>
    let untilS := match untilP? with
      | some p => s!" until {printPossessivePlayer ctx targets p} next turn"
      | none => ""
    applyCap ctx s!"{printObjRef ctx targets objs anaphor0} phases out{untilS}"
  | .permanent (.setDesignation objs tag val) =>
    let subj := printObjRef ctx targets objs anaphor0
    let base :=
      match tag, val with
      | .prepared, true => s!"{subj} becomes prepared"
      | .prepared, false => s!"{subj} becomes unprepared"
      | .harnessed, true => s!"harness {subj}"
      | .harnessed, false => s!"unharness {subj}"
      | .goaded, _ => s!"goad {subj}"
      | .ringBearer, _ => s!"{subj} becomes your Ring-bearer"
    applyCap ctx base
  | .permanent (.assimilate objs ch? link) =>
    let linkS := if link then s!" (linked to {ctx.selfRef})" else ""
    let base := match ch? with
      | some ch => s!"assimilate {printMoveChoice ctx targets ch} among {printObjRef ctx targets objs anaphor0}{linkS}"
      | none => s!"assimilate {printObjRef ctx targets objs anaphor0}{linkS}"
    applyCap ctx base
  | .permanent (.reselectAttackTarget objs opt) =>
    let mayS := if opt then "you may " else ""
    applyCap ctx s!"{mayS}reselect which player or permanent {printObjRef ctx targets objs anaphor0} is attacking"
  | .permanent (.shareKeywords fromSc toObjs kws dur) =>
    let kwNames := kws.toList.map KeywordTag.oracleName
    let toS := printObjRef { ctx with plural := true } targets toObjs anaphor0
    let durS := toOracleStr dur { ctx with capitalize := false }
    let fromS := toOracleStr fromSc { ctx with plural := false, capitalize := false }
    applyCap ctx s!"{toS} gain shared {String.intercalate ", " kwNames} {durS} if {indefinite fromS} {fromS} has it"
  | .damage (.deal src to amt flags) =>
    let possOf (obj : ObjectExpr) : String :=
      if obj == src then "its" else s!"{printObjRef ctx targets obj anaphor0}'s"
    let amtS :=
      match amt with
      | .objectStat .power obj => s!"damage equal to {possOf obj} power"
      | .binary .mul (.const 2) (.objectStat .power obj) =>
        s!"damage equal to twice {possOf obj} power"
      | .binary .mul (.const k) (.objectStat .power obj) =>
        s!"damage equal to {k} times {possOf obj} power"
      | _ => s!"{printVal ctx amt} damage"
    let divS :=
      if flags.divided then
        let maxT := (targets.dividedDamage?.map Prod.snd).getD (max 1 targets.maxTargetCount)
        s!" divided as you choose among {printDividedAmong maxT}"
      else
        let toS :=
          match to with
          | .targetSlot i =>
            if anaphor0.contains i then "it"
            else printSlotRef targets i (if i == 0 then "any target" else "that target")
          | .objects o => printEachObj ctx targets o anaphor0
          | .players p => printPlayerRef ctx targets p anaphor0
          | .both o p => s!"{printEachObj ctx targets o anaphor0} and {printPlayerRef ctx targets p anaphor0}"
          | .allTargets => if !targets.isEmpty then targets.noun else "those targets"
        s!" to {toS}"
    let cantPrev := if flags.cantBePrevented then ". Damage can't be prevented" else ""
    let base :=
      if src == .this && ctx.selfRef == "this permanent" then
        s!"deals {amtS}{divS}{cantPrev}"
      else
        s!"{printObjRef ctx targets src anaphor0} deals {amtS}{divS}{cantPrev}"
    applyCap ctx base
  | .damage (.fight a b oneWay) =>
    let aS := printObjRef ctx targets a anaphor0
    let bS := printObjRef ctx targets b anaphor0
    let base :=
      if oneWay then s!"{aS} deals damage equal to its power to {bS}"
      else s!"{aS} fights {bS}"
    applyCap ctx base
  | .life (.gain who amt) =>
    let lifePhrase :=
      match amt with
      | .stepMetric .lifeChanged _ => "that much life"
      | .const _ | .chosenX | .eventAmount => s!"{printVal ctx amt} life"
      | _ => s!"life equal to {printVal ctx amt}"
    let base :=
      match who with
      | .you => s!"you gain {lifePhrase}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} gains {lifePhrase}"
    applyCap ctx base
  | .life (.lose who amt) =>
    let lifePhrase :=
      match amt with
      | .stepMetric .lifeChanged _ => "that much life"
      | .const _ | .chosenX | .eventAmount | .counterCount _ _ => s!"{printVal ctx amt} life"
      | _ => s!"life equal to {printVal ctx amt}"
    let base :=
      match who with
      | .you => s!"you lose {lifePhrase}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} loses {lifePhrase}"
    applyCap ctx base
  | .life (.set .you (.binary .mul (.playerMetric .life .you) (.const 2))) =>
    applyCap ctx "double your life total"
  | .life (.set who amt) =>
    let amtS := printVal ctx amt
    let base :=
      match who with
      | .you => s!"your life total becomes {amtS}"
      | p => s!"{printPlayerRef ctx targets p anaphor0}'s life total becomes {amtS}"
    applyCap ctx base
  | .player (.drawCards who amt) =>
    let base :=
      match amt with
      | .aggregate .count .one objs =>
        let eachS := toOracleStr objs { ctx with plural := false, capitalize := false }
        match who with
        | .you => s!"draw a card for each {eachS}"
        | p => s!"{printPlayerRef ctx targets p anaphor0} draws a card for each {eachS}"
      | .playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const n))) =>
        let gS := s!"for each graveyard with {englishNumber n.toNat} or more cards in it"
        match who with
        | .you => s!"draw a card {gS}"
        | p => s!"{printPlayerRef ctx targets p anaphor0} draws a card {gS}"
      | _ =>
        let cardsS := match printCountInt amt with
          | some n => cardPhrase n
          | none => s!"{printVal ctx amt} cards"
        match who with
        | .you => s!"draw {cardsS}"
        | p => s!"{printPlayerRef ctx targets p anaphor0} draws {cardsS}"
    applyCap ctx base
  | .player (.scry who amt) =>
    let base := match who with
      | .you => s!"scry {printVal ctx amt}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} scries {printVal ctx amt}"
    applyCap ctx base
  | .player (.surveil who amt) =>
    let base := match who with
      | .you => s!"surveil {printVal ctx amt}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} surveils {printVal ctx amt}"
    applyCap ctx base
  | .player (.inspectLibrary spec) =>
    printInspectLibrary ctx targets spec
  | .player (.searchLibrary spec) =>
    printSearchLibrary ctx targets spec anaphor0
  | .player (.reveal who objs cnt?) =>
    let base :=
      match objs, cnt? with
      | .inZones { zones := #[.hand], owner := .ofPlayer who' } .anyObject, none =>
        if who == who' then
          match who with
          | .you => "reveal your hand"
          | p => s!"{printPlayerRef ctx targets p anaphor0} reveals their hand"
        else
          match who with
          | .you => s!"reveal {printObjRef ctx targets objs anaphor0}"
          | p => s!"{printPlayerRef ctx targets p anaphor0} reveals {printObjRef ctx targets objs anaphor0}"
      | .inZones { zones := #[.hand], owner := .ofPlayer who' } .anyObject, some (.exact cnt) =>
        if who == who' then
          match who with
          | .you => s!"reveal a number of cards from your hand equal to {printVal ctx cnt}"
          | p => s!"{printPlayerRef ctx targets p anaphor0} reveals a number of cards from their hand equal to {printVal ctx cnt}"
        else
          let cntS := s!"{printExprCount ctx (.exact cnt)} of "
          match who with
          | .you => s!"reveal {cntS}{printObjRef ctx targets objs anaphor0}"
          | p => s!"{printPlayerRef ctx targets p anaphor0} reveals {cntS}{printObjRef ctx targets objs anaphor0}"
      | _, _ =>
        let cntS := match cnt? with | some c => s!"{printExprCount ctx c} of " | none => ""
        match who with
        | .you => s!"reveal {cntS}{printObjRef ctx targets objs anaphor0}"
        | p => s!"{printPlayerRef ctx targets p anaphor0} reveals {cntS}{printObjRef ctx targets objs anaphor0}"
    applyCap ctx base
  | .player (.shuffle who) =>
    let base := match who with
      | .you => "shuffle"
      | p => s!"{printPlayerRef ctx targets p anaphor0} shuffles"
    applyCap ctx base
  | .player (.addMana _ mp) =>
    let rawS := mp.toOracleSentence ctx
    let noDot := if rawS.endsWith "." then (rawS.dropEnd 1).copy else rawS
    if !ctx.capitalize && noDot.startsWith "Add " then "add " ++ (noDot.drop 4).copy
    else if !ctx.capitalize && noDot.startsWith "Choose " then "choose " ++ (noDot.drop 7).copy
    else noDot
  | .player (.proliferate _ (.const 1) none) =>
    applyCap ctx "proliferate"
  | .player (.proliferate _ amt tgt?) =>
    let tgtS := match tgt? with | some o => s!" on {printObjRef ctx targets o anaphor0}" | none => ""
    applyCap ctx s!"proliferate {printVal ctx amt} times{tgtS}"
  | .player (.temptWithRing _) =>
    applyCap ctx "the Ring tempts you"
  | .player (.explore objs) =>
    applyCap ctx s!"{printObjRef ctx targets objs anaphor0} explores"
  | .player (.amass who sub amt) =>
    let base := match who with
      | .you => s!"amass {pluralizeName sub.englishName} {printVal ctx amt}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} amasses {pluralizeName sub.englishName} {printVal ctx amt}"
    applyCap ctx base
  | .player (.connive objs) =>
    applyCap ctx s!"{printObjRef ctx targets objs anaphor0} connives"
  | .player (.empowerPlaneswalker sub amt) =>
    applyCap ctx s!"empower {sub.englishName} {printVal ctx amt}"
  | .player (.discover who amt) =>
    let base := match who with
      | .you => s!"discover {printVal ctx amt}"
      | p => s!"{printPlayerRef ctx targets p anaphor0} discovers {printVal ctx amt}"
    applyCap ctx base
  | .player (.setStatus who kind cond?) =>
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
    applyCap ctx base
  | .player (.choose _ .creatureType) => applyCap ctx "choose a creature type"
  | .player (.choose _ .color) => applyCap ctx "choose a color"
  | .player (.choose _ .oddOrEven) => applyCap ctx "choose odd or even"
  | .player (.choose _ (.keyword ks)) =>
    let kwNames := ks.toList.map fun k => KeywordAbility.toOracleStr { capitalize := false } k
    applyCap ctx s!"it gains your choice of {String.intercalate " or " kwNames} until end of turn"
  | .player (.choose _ .playerWithMostLife) =>
    applyCap ctx "choose a player with the most life or tied for most life"
  | .turn (.extraTurn who rule?) =>
    let whoS := match who with | .you => "take" | p => s!"{printPlayerRef ctx targets p anaphor0} takes"
    let rS := match rule? with
      | some r => s!" ({printRuleMod ctx targets none r})"
      | none => ""
    applyCap ctx s!"{whoS} an extra turn after this one{rS}"
  | .turn (.extraPhase .combat afterCur afterPhase? followedByMain untapAtStart) =>
    let anchorS :=
      match afterPhase? with
      | some .postcombatMain => "after the second main phase this turn, "
      | some ph => s!"after the {ph.englishName} this turn, "
      | none => if afterCur then "after this phase, " else ""
    let mainS := if followedByMain then " followed by an additional main phase" else ""
    let untapS := if untapAtStart then ". At the beginning of that combat, untap all creatures that attacked this turn" else ""
    applyCap ctx s!"{anchorS}there is an additional combat phase{mainS}{untapS}"
  | .turn (.extraPhase ph afterCur _ _ _) =>
    applyCap ctx s!"{if afterCur then "after this phase, " else ""}there is an additional {ph.englishName} phase"
  | .turn (.extraStep st afterCur) =>
    applyCap ctx s!"{if afterCur then "after this step, " else ""}there is an additional {reprStr st} step"
  | .turn (.endPhase ph) =>
    applyCap ctx s!"end the {ph.englishName}"
  | .stack (.counterStack objs exileInstead ifPermCastFree) =>
    let exS := if exileInstead then ". If that spell is countered this way, exile it instead of putting it into its owner's graveyard" else ""
    let castS := if ifPermCastFree then ". If it's a permanent card, you may cast it without paying its mana cost" else ""
    applyCap ctx s!"counter {printObjRef ctx targets objs anaphor0}{exS}{castS}"
  | .stack (.copyStackObject objs copies mayRetarget) =>
    let subj := match objs with | .triggerSubject => "that spell" | _ => printObjRef ctx targets objs anaphor0
    let cntS := match printCountInt copies with
      | some 1 => ""
      | some n => s!" {englishNumber n} times"
      | none => s!" X times, where X is {printVal ctx copies}"
    let retS := if mayRetarget then ". You may choose new targets for the copy" else ""
    applyCap ctx s!"copy {subj}{cntS}{retS}"
  | .stack (.chooseNewTargets objs opt) =>
    let mayS := if opt then "you may " else ""
    applyCap ctx s!"{mayS}choose new targets for {printObjRef ctx targets objs anaphor0}"
  | .stack (.mayCastOrPlay objs perm) =>
    applyCap ctx (printGrantPlayPerm ctx targets (printObjRef ctx targets objs anaphor0) perm anaphor0)
  | .installEffect (.applyContinuous dur aff mod) =>
    let isPlural := match aff with | .inZones _ _ | .union _ => true | _ => false
    let subj :=
      if aff == .inZones .battlefield (.hasType .creature) then "all creatures"
      else if isPlural then printObjRef { ctx with plural := true } targets aff anaphor0
      else printObjRef ctx targets aff anaphor0
    let durS := toOracleStr dur { ctx with capitalize := false }
    let durSp := if durS.isEmpty then "" else s!" {durS}"
    let vGet := if isPlural then "get" else "gets"
    let vGain := if isPlural then "gain" else "gains"
    let vLose := if isPlural then "lose" else "loses"
    let vHave := if isPlural then "have" else "has"
    let vBecome := if isPlural then "become" else "becomes"
    let rec renderMod : ContinuousModification → String
      | .modifyPT (.const p) (.const t) => s!"{vGet} {signedStat p}/{signedStat t}"
      | .modifyPT .eventAmount .eventAmount =>
        s!"{vGet} +1/+1 for each card looked at while scrying this way"
      | .modifyPT p t => s!"{vGet} +{printVal ctx p}/+{printVal ctx t}"
      | .grantKeywords ks => s!"{vGain} {KeywordAbility.joinedAnd ks}"
      | .loseKeywords ks => s!"{vLose} {KeywordAbility.joinedAnd ks}"
      | .grantActivated abs =>
        let parts := abs.toList.map fun ab => Id.run do
          let mut extra : List String := []
          if ab.timing == .sorcery then extra := extra ++ ["Activate only as a sorcery."]
          if ab.condition? == some .isYourTurn && ab.activeZones == #[.exile] then
            extra := extra ++ ["Activate only during your turn and only if this card is exiled."]
          else
            if ab.condition? == some .isYourTurn then extra := extra ++ ["Activate only during your turn."]
            if ab.activeZones == #[.exile] then extra := extra ++ ["Activate only if this card is exiled."]
          if ab.turnLimit? == some 1 then extra := extra ++ ["Activate only once each turn."]
          let bodyS := printInstructionWith { ctx with capitalize := true } ab.effect.targets ab.effect.body
          let bodyDot := if bodyS.endsWith "." then bodyS else s!"{bodyS}."
          let tail := if extra.isEmpty then "" else " " ++ String.intercalate " " extra
          return s!"\"{ab.cost.toNotation}: {bodyDot}{tail}\""
        s!"{vGain} {String.intercalate " and " parts}"
      | .grantTriggered trs =>
        let parts := trs.toList.map fun ab =>
          s!"\"{toOracleStr ab.pattern { ctx with capitalize := true }}, {printInstructionWith { ctx with capitalize := false } ab.effect.targets ab.effect.body}.\""
        s!"{vGain} {String.intercalate " and " parts}"
      | .grantStatic sas =>
        let renderGrantedStatic : StaticAbility → String
          | .characteristicDefining (.setPT (some p) (some t)) =>
            if p == t then s!"\"This creature's power and toughness are each equal to {printVal ctx p}.\""
            else s!"\"This creature's power is equal to {printVal ctx p} and its toughness is equal to {printVal ctx t}.\""
          | .characteristicDefining (.setPT (some p) none) =>
            s!"\"This creature's power is equal to {printVal ctx p}.\""
          | .characteristicDefining (.setPT none (some t)) =>
            s!"\"This creature's toughness is equal to {printVal ctx t}.\""
          | .continuous (some .isYourTurn) _ (.grantKeywords ks) =>
            s!"\"During your turn, this creature has {KeywordAbility.joinedAnd ks}.\""
          | .continuous none _ (.modifyPT p t) =>
            s!"\"This creature gets +{printVal ctx p}/+{printVal ctx t}.\""
          | .continuous (some c) _ (.grantKeywords ks) =>
            s!"\"As long as {toOracleStr c { ctx with capitalize := false }}, this creature has {KeywordAbility.joinedAnd ks}.\""
          | .ruleModifying none (.player (.additionalLands { relation := .you, pred := .any } 1)) =>
            "\"You may play an additional land on each of your turns.\""
          | .ruleModifying none (.player (.additionalLands { relation := .you, pred := .any } n)) =>
            s!"\"You may play {englishNumber n} additional lands on each of your turns.\""
          | .ruleModifying none r =>
            s!"\"{capitalizeAscii (printRuleMod ctx targets none r)}.\""
          | .ruleModifying (some c) r =>
            s!"\"As long as {toOracleStr c { ctx with capitalize := false }}, {printRuleMod ctx targets none r}.\""
          | .replacement none spec =>
            s!"\"{capitalizeAscii (printReplSpec ctx targets spec)}.\""
          | sa => s!"\"{printStaticAbility { ctx with capitalize := true } sa}\""
        let parts := sas.toList.map renderGrantedStatic
        s!"{vGain} {String.intercalate " and " parts}"
      | .copyActivatedFrom src => s!"{vHave} all activated abilities of {toOracleStr src { ctx with capitalize := false }}"
      | .loseAllAbilities => s!"{vLose} all abilities"
      | .setBasePT (some p) (some t) => s!"{vHave} base power and toughness {printVal ctx p}/{printVal ctx t}"
      | .setBasePT (some p) none => s!"{vHave} base power {printVal ctx p}"
      | .setBasePT none (some t) => s!"{vHave} base toughness {printVal ctx t}"
      | .setBasePT none none => "keeps base power and toughness"
      | .modifyTypes tm => s!"{vBecome} {printTypeSetMod tm}"
      | .addAllCreatureTypes => s!"{vHave} all creature types"
      | .modifyColors cm =>
        let cols := cm.colors.toList.map Color.englishName
        let colStr := if cols.isEmpty then "colorless" else String.intercalate " and " cols
        if cm.mode == .add then s!"{vBecome} {colStr} in addition to its other colors"
        else s!"{vBecome} {colStr}"
      | .gainControl w =>
        match w with
        | .you => s!"gain control of {subj}"
        | p => s!"{printPlayerRef ctx targets p anaphor0} gains control of {subj}"
      | .exchangeControl other => s!"exchange control of {subj} and {printObjRef ctx targets other anaphor0}"
      | .becomeCopyOf src mods =>
        let modParts := mods.toList.filterMap printCopyModPhrase?
        let mS := if modParts.isEmpty then "" else s!", except {String.intercalate ", " modParts}"
        s!"{vBecome} a copy of {printObjRef ctx targets src anaphor0}{mS}"
      | .applyRule (.combat (.cantBeBlocked .self)) => "can't be blocked"
      | .applyRule (.combat (.cantBlock .self none)) => "can't block"
      | .applyRule r => printRuleMod ctx targets (some dur) r
      | .all ms => String.intercalate " and " (ms.toList.map renderMod)
    let base :=
      match dur, mod with
      | _, .modifyPT (.objectStat .power pObj) (.const 0) =>
        if pObj == aff then s!"double {subj}'s power{durSp}"
        else s!"{subj} {renderMod mod}{durSp}"
      | .untilEndOfTurn, .all ms =>
        match ms.toList with
        | .modifyTypes tm :: .setBasePT (some p) (some t) :: rest =>
          let sups := tm.supertypes.toList.map Supertype.englishName
          let subs := tm.subtypes.toList.map CardSubtype.englishName
          let tys := tm.types.toList.map CardType.oracleWord
          let words := String.intercalate " " (sups ++ subs ++ tys)
          let tailS :=
            if rest.isEmpty then ""
            else " and " ++ String.intercalate " and " (rest.map renderMod)
          let addS := if tm.mode == .add || tm.mode == .addDedup then " in addition to its other types" else ""
          s!"until end of turn, {subj} {vBecome} {indefinite words} {words} with base power and toughness {printVal ctx p}/{printVal ctx t}{addS}{tailS}"
        | _ => s!"{subj} {renderMod mod}{durSp}"
      | _, .gainControl _ | _, .exchangeControl _ => s!"{renderMod mod}{durSp}"
      | _, .applyRule (.combat (.cantBeBlocked .self)) => s!"{subj} can't be blocked this turn"
      | _, .applyRule (.combat (.cantBlock .self none)) => s!"{subj} can't block this turn"
      | _, .applyRule (.combat (.cantBeBlockedBy .self bp)) =>
        s!"{subj} can't be blocked{durSp} by {toOracleStr bp { ctx with capitalize := false }}"
      | _, .applyRule (.combat (.goaded .self)) =>
        s!"{subj} {if isPlural then "are" else "is"} goaded{durSp}"
      | _, .applyRule (.combat (.cantAttackPlayer .anyObject .you (some pp))) =>
        s!"{subj} can't attack you or {toOracleStr pp { ctx with capitalize := false }}{durSp}"
      | _, .applyRule (.combat (.cantAttackPlayer .anyObject .you none)) =>
        s!"{subj} can't attack you{durSp}"
      | _, .applyRule (.game (.cantBecomeUntapped .self)) =>
        s!"{subj} can't become untapped{durSp}"
      | _, .applyRule (.game (.doesntUntapDuringUntapStep .self none)) =>
        s!"{subj} doesn't untap during its controller's untap step{durSp}"
      | _, _ => s!"{subj} {renderMod mod}{durSp}"
    applyCap ctx base
  | .installEffect (.applyRule dur rule) =>
    let rS := printRuleMod ctx targets (some dur) rule anaphor0
    let seenAfterRule := mergeSlots anaphor0 (ruleModMentionedSlots rule)
    let durS : String :=
      match dur with
      | .untilNextTurnOf p => s!"until {printPossessivePlayer ctx targets p seenAfterRule} next turn"
      | .untilEndOfNextTurnOf p => s!"until the end of {printPossessivePlayer ctx targets p seenAfterRule} next turn"
      | _ => toOracleStr dur { ctx with capitalize := false }
    let base :=
      match dur with
      | .whileTapped _ => s!"{durS}, {rS}"
      | _ =>
        if durS.isEmpty || rS.contains durS || (dur == .untilEndOfTurn && rS.contains "this turn") ||
            (match rule with | .player (.controlPlayer ..) => true | _ => false) then rS
        else s!"{rS} {durS}"
    applyCap ctx base
  | .installEffect (.applyReplacement dur spec) =>
    let sS := printReplSpec ctx targets spec
    let durS := toOracleStr dur { ctx with capitalize := false }
    let base :=
      if durS.isEmpty || sS.contains durS || (dur == .untilEndOfTurn && sS.contains "this turn") then sS
      else if dur == .untilEndOfTurn && sS.startsWith "if " then s!"until end of turn, {sS}"
      else s!"{sS} {durS}"
    applyCap ctx base
  | .installEffect (.createDelayedTrigger spec) =>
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
    let rec renderDel (tgts : TargetSpec) (instr : Instruction) (seen : Array Nat) : String :=
      match instr with
      | .seq xs =>
        if xs.size >= 2 then
          let parts : List String := Id.run do
            let mut out : List String := []
            let mut s := seen
            for st in xs do
              let str := renderDel tgts st s
              if !str.isEmpty then out := out ++ [str]
              s := mergeSlots s (instrMentionedSlots st)
            return out
          String.intercalate "; " parts
        else if xs.size == 1 then renderDel tgts xs[0]! seen
        else ""
      | .bind _ st c =>
        let a := renderDel tgts st seen
        let s1 := mergeSlots seen (instrMentionedSlots st)
        let b := renderDel tgts c s1
        if a.isEmpty then b else if b.isEmpty then a else s!"{a}; {b}"
      | _ => printInstructionWith { ctx with capitalize := false } tgts instr seen
    let effS := renderDel effTargets spec.effect.body effAnaphor
    let base :=
      if spec.oneShot && clauseS.startsWith "you " then
        let dur := if spec.duration == .untilEndOfTurn then " this turn"
                   else if durS.isEmpty then "" else s!" {durS}"
        s!"when you next {clauseS.drop 4}{dur}, {effS}"
      else if spec.oneShot && spec.pattern == .stepEachEndStep then
        s!"at the beginning of the next end step, {effS}"
      else if spec.oneShot && spec.pattern == .stepYourEndStep then
        s!"at the beginning of your next end step, {effS}"
      else if spec.oneShot && spec.pattern == .stepEachBeginCombat then
        s!"at the beginning of the next combat this turn, {effS}"
      else if spec.oneShot && spec.pattern == .stepEachUpkeep then
        s!"at the beginning of the next upkeep, {effS}"
      else if spec.duration == .untilEndOfTurn then
        s!"until end of turn, {patS}, {effS}"
      else if durS.isEmpty then s!"{patS}, {effS}"
      else s!"{patS} {durS}, {effS}"
    let fullBase := if choosePfx.isEmpty then base else s!"{choosePfx}{capitalizeAscii base}"
    applyCap ctx fullBase
  | .queueReflexiveTrigger ab =>
    let rec renderRefl (tgts : TargetSpec) (instr : Instruction) (seen : Array Nat) : String :=
      match instr with
      | .seq xs =>
        if xs.size >= 2 then
          let parts : List String := Id.run do
            let mut out : List String := []
            let mut s := seen
            for st in xs do
              let str := renderRefl tgts st s
              if !str.isEmpty then out := out ++ [str]
              s := mergeSlots s (instrMentionedSlots st)
            return out
          String.intercalate "; " parts
        else if xs.size == 1 then renderRefl tgts xs[0]! seen
        else ""
      | .bind _ st c =>
        let a := renderRefl tgts st seen
        let s1 := mergeSlots seen (instrMentionedSlots st)
        let b := renderRefl tgts c s1
        if a.isEmpty then b else if b.isEmpty then a else s!"{a}; {b}"
      | _ => printInstructionWith { ctx with capitalize := false } tgts instr seen
    let effS := renderRefl ab.effect.targets ab.effect.body #[]
    applyCap ctx s!"when you do, {effS}"


partial def printEffect (ctx : PrintCtx) (e : Effect) : String :=
  let base :=
    match e.targets.slots.toList with
    | [slot] =>
      match slot.forEach? with
      | some pf =>
        let who :=
          if pf == PlayerFilter.opponent then "each opponent"
          else if pf == PlayerFilter.any then "each player"
          else s!"each {ToOracle.toOracle { ctx with capitalize := false } pf}"
        let innerDom :=
          if pf == PlayerFilter.opponent then slot.domain.substituteOpponent .thatPlayer
          else slot.domain
        let innerTargets : TargetSpec := {
          e.targets with slots := #[{ slot with domain := innerDom, forEach? := none }]
        }
        let bodyS := printInstructionWith { ctx with capitalize := false } innerTargets e.body
        let full := s!"for {who}, {bodyS}"
        if ctx.capitalize then capitalizeAscii full else full
      | none => printInstructionWith ctx e.targets e.body
    | _ => printInstructionWith ctx e.targets e.body
  match e.targets.slots.findSome? (·.xBound?) with
  | some xv =>
    if (base.map Char.toLower).contains "where x is " then base
    else s!"{base}, where X is {ToOracle.toOracle { ctx with capitalize := false } xv}"
  | none => base

partial def printTriggeredAbility (ab : TriggeredAbility) : String :=
  if ab.isSagaChapter then
    s!"When a lore counter is put on this Saga, {printEffect { capitalize := false } ab.effect}."
  else if ab.isManaSpentCastScry then
    let n :=
      match ab.effect.body with
      | .player (.scry _ (.const k)) => k.toNat
      | _ => 1
    s!"When that mana is spent to cast a creature spell that shares a creature type with your commander, scry {n}."
  else if ab.isModal then
    let once := if ab.onceEachTurn then " This ability triggers only once each turn." else ""
    match ab.effect.body with
    | .chooseModes spec =>
      if spec.chooseAtResolution && spec.modes.size == 2 && ab.effect.targets.isEmpty then
        s!"{TriggeredAbility.eventPrefix ab}{TriggeredAbility.interveningClause ab}, {printEffect { capitalize := false } spec.modes[0]!} or {printEffect { capitalize := false } spec.modes[1]!}.{once}"
      else
        let modeTexts := ab.modeEffects.toList.map fun m =>
          let txt := capitalizeAscii (printEffect { capitalize := false } m)
          let txt := if txt.endsWith "." then txt else s!"{txt}."
          s!"• {txt}"
        let hdr := ModalSpec.modalHeader { capitalize := false } spec
        s!"{TriggeredAbility.eventPrefix ab}{TriggeredAbility.interveningClause ab}, {hdr} {" ".intercalate modeTexts}{once}"
    | _ =>
      let modeTexts := ab.modeEffects.toList.map fun m =>
        let txt := capitalizeAscii (printEffect { capitalize := false } m)
        let txt := if txt.endsWith "." then txt else s!"{txt}."
        s!"• {txt}"
      s!"{TriggeredAbility.eventPrefix ab}{TriggeredAbility.interveningClause ab}, choose one — {" ".intercalate modeTexts}{once}"
  else
    let once :=
      if ab.onceEachTurn then " This ability triggers only once each turn."
      else if ab.optionalOnceEachTurn then " Do this only once each turn."
      else ""
    let clause0 :=
      match ab.interveningIf?, ab.effect.body with
      | none, .ifCond cond t .noop =>
        let tS := printInstructionWith { capitalize := false } ab.effect.targets t
        let cS := ToOracle.toOracle { selfRef := "this permanent", capitalize := false } cond
        if !tS.isEmpty && !tS.contains '.' then s!"{tS} if {cS}"
        else printEffect { capitalize := false } ab.effect
      | _, _ => printEffect { capitalize := false } ab.effect
    let clause :=
      if ab.activeZones == #[.graveyard] && !(clause0.map Char.toLower).contains "graveyard" then
        clause0.replace "return this permanent " "return this card from your graveyard "
      else clause0
    let inter :=
      if (clause.map Char.toLower).startsWith "if " then ""
      else TriggeredAbility.interveningClause ab
    let dot := if clause.endsWith "." then "" else "."
    s!"{TriggeredAbility.eventPrefix ab}{inter}, {clause}{dot}{once}"


partial def printActivatedAbility (ctx : PrintCtx) (ab : ActivatedAbility) : String :=
  match ab.tag? with
  | some (.crew n) => s!"Crew {n}"
  | some .station => "Station"
  | _ =>
  if ab.isEquip then
    let pay := if ab.cost.payLife != 0 then s!", Pay {ab.cost.payLife} life" else ""
    let subtype? :=
      ab.equipSubtype?.orElse fun _ => ab.effect.targetSpec.creatureYouControlSubtype?
    let worthy := ab.isEquipWorthy || ab.effect.targetSpec.isWorthyCreatureYouControl
    let base :=
      match subtype? with
      | some t => s!"Equip {t} {ab.cost.mana}{pay}"
      | none =>
        if worthy then s!"Equip worthy {ab.cost.mana}{pay}"
        else if pay != "" then s!"Equip—{ab.cost.mana}{pay}"
        else s!"Equip {ab.cost.mana}"
    if ab.costReductions.isEmpty then base
    else
      let reds := ab.costReductions.toList.map (renderCostReduction ctx) |>.filter (!·.isEmpty)
      if reds.isEmpty then base else s!"{base}. {String.intercalate " " reds}"
  else
  match ab.typecyclingLabel? with
  | some t => s!"{t}cycling {ab.cost.mana}"
  | none =>
    let actCtx : PrintCtx := { ctx with capitalize := true }
    let fixDeals (s : String) : String :=
      if s.startsWith "Deals " then s!"{capitalizeAscii ctx.selfRef} deals{s.drop 5}"
      else s
    let rawBody0 :=
      match ab.manaProduction? with
      | some mp => mp.toOracleSentence ctx
      | none =>
        if ab.isModal then
          let modes := ab.allModes.toList.map fun (m : Effect) =>
            let s : String := fixDeals (printEffect actCtx m)
            let s := if s.endsWith "." then s else s!"{s}."
            s!"• {s}"
          s!"Choose one — {String.intercalate " " modes}"
        else
          let s := fixDeals (printEffect actCtx ab.effect)
          if s.isEmpty || s.endsWith "." || s.endsWith "\"" then s else s!"{s}."
    let rawBody :=
      if ab.activeZones == #[.graveyard] then
        let retOwnerHand := s!"Return {ctx.selfRef} to its owner's hand"
        let retSelf := s!"Return {ctx.selfRef} "
        let putBf := s!"Put {ctx.selfRef} onto the battlefield"
        if rawBody0.startsWith retOwnerHand then
          s!"Return this card from your graveyard to your hand{rawBody0.drop retOwnerHand.length}"
        else if rawBody0.startsWith retSelf then
          s!"Return this card from your graveyard {rawBody0.drop retSelf.length}"
        else if rawBody0.startsWith putBf then
          s!"Return this card from your graveyard to the battlefield{rawBody0.drop putBf.length}"
        else
          rawBody0
      else
        rawBody0
    let prefixTag :=
      match ab.tag? with
      | some .exhaust => "Exhaust — "
      | some .boast => "Boast — "
      | some .powerUp => "Power-up — "
      | _ => ""
    let clauses : List String := Id.run do
      let mut clauses : List String := []
      for r in ab.costReductions do
        let rs := renderCostReduction ctx r
        if !rs.isEmpty then clauses := clauses ++ [rs]
      if ab.timing == .sorcery && !ab.isPowerUp then
        clauses := clauses ++ ["Activate only as a sorcery."]
      if let some cond := ab.condition? then
        if !ab.isBoast || cond != ActivatedAbility.condSourceAttackedThisTurn then
          if cond == .isYourTurn then
            clauses := clauses ++ ["Activate only during your turn."]
          else if cond == ActivatedAbility.condEnteredThisTurnOrControlBasicLand then
            clauses := clauses ++ ["Activate only if this land entered this turn or if you control a basic land."]
          else if cond == ActivatedAbility.condControlsLegendaryCreature then
            clauses := clauses ++ ["Activate only if you control a legendary creature."]
          else if cond == ActivatedAbility.condAttackedWithCreaturesAtLeast 2 then
            clauses := clauses ++ ["Activate only if you attacked with two or more creatures this turn."]
          else if cond == ActivatedAbility.condOpponentDealtNoncombatDamageThisTurn then
            clauses := clauses ++ ["Activate only if an opponent has been dealt noncombat damage this turn."]
          else if cond == ActivatedAbility.condJaceLoyaltyAtLeast 25 then
            clauses := clauses ++ ["Activate only if there are twenty-five or more loyalty counters among Jaces you control."]
          else
            match cond with
            | .exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .stat .toughness .ge (.const n)])) =>
              clauses := clauses ++ [s!"Activate only if you control a creature with toughness {n.toNat} or greater."]
            | .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isCard, .hasType .creature]))) (.const n) =>
              let cards := if n == 1 then "a creature card" else s!"{n.toNat} or more creature cards"
              clauses := clauses ++ [s!"Activate only if there are {cards} in your graveyard."]
            | _ =>
              clauses := clauses ++ [s!"Activate only if {toOracleStr cond { ctx with capitalize := false }}."]
      if let some n := ab.turnLimit? then
        if !ab.isBoast then
          if n == 1 then clauses := clauses ++ ["Activate only once each turn."]
          else clauses := clauses ++ [s!"Activate no more than {englishNumber n} times each turn."]
      if let some n := ab.lifetimeLimit? then
        if !ab.isExhaust && !ab.isPowerUp then
          if n == 1 then clauses := clauses ++ ["Activate only once."]
          else clauses := clauses ++ [s!"Activate no more than {englishNumber n} times."]
      let costFromGy := ab.cost.exileSourceFromGraveyard ||
        ab.cost.items.any (fun | .putOnLibrary _ zs .self _ => zs.zones.contains .graveyard | _ => false)
      if ab.activeZones == #[.graveyard] && !costFromGy && !rawBody.contains "graveyard" then
        clauses := clauses ++ ["Activate only from your graveyard."]
      else if ab.activeZones == #[.hand] && !ab.isCycling && !ab.cost.discardSource && !ab.cost.exileSourceFromHand then
        clauses := clauses ++ ["Activate only from your hand."]
      return clauses
    let base := s!"{prefixTag}{ab.cost.toNotation}: {rawBody}"
    if clauses.isEmpty then base
    else s!"{base} {String.intercalate " " clauses}"


private partial def renderStaticReplacementOne (ctx : PrintCtx) : StaticReplacementSpec → String
  | .entersTapped .self none => "This permanent enters tapped."
  | .entersTapped .self (some c) => s!"This permanent enters tapped unless {renderConditionClause ctx c}."
  | .entersTapped (.matching sc) none =>
    s!"{toOracleStr sc { ctx with plural := true, capitalize := true }} enter tapped."
  | .entersTapped (.matching sc) (some c) =>
    s!"{toOracleStr sc { ctx with plural := true, capitalize := true }} enter tapped unless {renderConditionClause ctx c}."
  | .entersTappedUnlessPay cost =>
    match cost.items.toList with
    | [.payLife (.const n)] =>
      s!"As this land enters, you may pay {n.toNat} life. If you don't, it enters tapped."
    | [.behold sub] =>
      s!"As this land enters, you may behold {indefinite sub.englishName} {sub}. If you don't, this land enters tapped."
    | [.reveal (.exact 1) pred] =>
      let noun := toOracleStr pred { ctx with plural := false, capitalize := false }
      s!"As this land enters, you may reveal {indefinite noun} {noun} card from your hand. If you don't, this land enters tapped."
    | _ =>
      s!"As this permanent enters, you may pay {cost.toNotation}. If you don't, it enters tapped."
  | .entersUntapped sc =>
    let (subj, _) := renderScopeSubject ctx sc
    s!"{capitalizeAscii subj} enter untapped."
  | .entersTappedAndAttacking sc =>
    let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
    s!"If {indefinite noun} {noun} would enter, instead it enters tapped and attacking."
  | .entersWithCounters .self .plusOnePlusOne .chosenX false =>
    "This enters with X +1/+1 counters on it."
  | .entersWithCounters .self .hope (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))) false =>
    "This enchantment enters with a hope counter on it for each creature you control."
  | .entersWithCounters .self k (.const n) false =>
    let kPhrase := k.countersPhrase n.toNat
    s!"This permanent enters with {kPhrase} on it."
  | .entersWithCounters .self k amt add =>
    let addS := if add then "additional " else ""
    s!"This permanent enters with {addS}{k.countersPhrase 1} on it for each {toOracleStr amt { ctx with capitalize := false }}."
  | .entersWithCounters (.matching sc) .plusOnePlusOne (.objectStat .toughness .this) true =>
    let (subj, _) := renderScopeSubject ctx sc
    s!"{capitalizeAscii subj} enter with a number of additional +1/+1 counters on them equal to this creature's toughness."
  | .entersWithCounters (.matching sc) k (.const 1) true =>
    let (subj, _) := renderScopeSubject ctx sc
    s!"{capitalizeAscii subj} enter with an additional {k.oracleName} counter on them."
  | .entersWithCounters (.matching sc) k (.const n) true =>
    let (subj, _) := renderScopeSubject ctx sc
    s!"{capitalizeAscii subj} enter with {englishNumber n.toNat} additional {k.oracleName} counters on them."
  | .entersWithCounters (.matching sc) k amt add =>
    let (subj, _) := renderScopeSubject ctx sc
    let addS := if add then "additional " else ""
    s!"{capitalizeAscii subj} enter with {toOracleStr amt { ctx with capitalize := false }} {addS}{k.oracleName} counters on them."
  | .entersWithDesignation .prepared => "This creature enters prepared."
  | .entersWithDesignation _ => "This permanent enters with a designation."
  | .asEntersChoose .color => "As this land enters, choose a color."
  | .asEntersChoose .creatureType => "As this enchantment enters, choose a creature type."
  | .asEntersChoose .cardType => "As this creature enters, choose a card type."
  | .asEntersChoose .nonlandCardName => "As this creature enters, choose a nonland card name."
  | .asEntersChoose .oddOrEven => "As this permanent enters, choose odd or even."
  | .asEntersChoose (.numberRange lo hi) =>
    s!"As this permanent enters, choose a number between {lo} and {hi}."
  | .asEntersChoose (.namedAnchors opts) =>
    s!"As this enchantment enters, choose {String.intercalate " or " opts.toList}."
  | .asEntersMayCopy _ .untilEndOfTurn mods _ =>
    let hasHaste := mods.any fun
      | .addKeywords ks => KeywordAbility.hasHaste ks
      | _ => false
    if hasHaste then
      "As this artifact enters, you may have it become a copy of any creature on the battlefield until end of turn, except it has haste."
    else
      "As this permanent enters, you may have it become a copy of any creature on the battlefield until end of turn."
  | .asEntersMayCopy f _ mods copyCounters =>
    let modParts := mods.toList.filterMap printCopyModPhrase?
    let excS := if modParts.isEmpty then "" else s!", except {String.intercalate ", " modParts}"
    let ccS :=
      if copyCounters then
        " If you do, it enters with additional counters on it equal to the same number and kinds of counters the copied permanent has on it."
      else ""
    s!"As this permanent enters, you may have it become a copy of {toOracleStr f { ctx with plural := false, capitalize := false }}{excS}.{ccS}"
  | .exileInsteadOfDying sc none =>
    s!"If {indefinite (toOracleStr sc { ctx with plural := false, capitalize := false })} {toOracleStr sc { ctx with plural := false, capitalize := false }} would die, exile it instead."
  | .exileInsteadOfDying sc (some tok) =>
    let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
    s!"If {indefinite noun} {noun} would die, exile it instead. When you do, {printTokenCreatePhrase tok 1}."
  | .saveFromDestroyRemoveCounters sc k =>
    let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
    let art := if noun.startsWith "another " then "" else s!"{indefinite noun} "
    s!"If {art}{noun} would be destroyed, instead remove all {k.oracleName} counters from it and all damage already dealt to it is healed."
  | .multiplyTokens _ 2 =>
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead."
  | .multiplyTokens _ n =>
    s!"If one or more tokens would be created under your control, {timesPhrase n} that many of those tokens are created instead."
  | .extraTokenWith _ pred@(.hasSubtype (.literal s)) (.predefined .treasure) 1 =>
    if s == .food then
      "If you would create a Food token, create a Treasure token in addition."
    else
      s!"If you would create a {toOracleStr pred { ctx with plural := false, capitalize := false }} token, also {printTokenCreatePhrase (.predefined .treasure) 1}."
  | .extraTokenWith _ pred tok n =>
    s!"If you would create a {toOracleStr pred { ctx with plural := false, capitalize := false }} token, also {printTokenCreatePhrase tok n}."
  | .replaceTokens _ (.all #[]) tok =>
    s!"If one or more tokens would be created under your control, that many {printTokenPluralNoun tok} are created instead."
  | .replaceTokens _ (.hasType .artifact) tok =>
    s!"If one or more artifact tokens would be created under your control, that many {printTokenPluralNoun tok} are created instead."
  | .replaceTokens _ pred tok =>
    s!"If one or more {toOracleStr pred { ctx with plural := false, capitalize := false }} tokens would be created under your control, that many {printTokenPluralNoun tok} are created instead."
  | .extraDraw _ 2 true =>
    "If you would draw a card except the first one you draw in each of your draw steps, draw two cards instead."
  | .extraDraw _ n _ =>
    s!"If you would draw a card, draw {englishNumber n} cards instead."
  | .extraDrawOnConnive _ _ _ =>
    "If a creature you control would connive, instead you draw a card, then that creature connives."
  | .modifyCountersPut sc (some k) none 1 1 =>
    let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
    let art := if noun.startsWith "another " then "" else s!"{indefinite noun} "
    s!"If one or more {k.oracleName} counters would be put on {art}{noun}, that many plus one {k.oracleName} counters are put on it instead."
  | .modifyCountersPut _ none (some { relation := .you, pred := .any }) 1 1 =>
    "If you would put one or more counters on a permanent you control, put that many plus one of each of those kinds of counters on that permanent instead."
  | .modifyCountersPut sc k? bp? add mult =>
    let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
    let art := if noun.startsWith "another " then "" else s!"{indefinite noun} "
    let kS := match k? with | some k => s!"{k.oracleName} " | none => ""
    if mult > 1 && add == 0 then
      let eachS := if k?.isSome then s!"{kS}counters" else "of each of those kinds of counters"
      if bp?.isSome then
        s!"If you would put one or more {kS}counters on {art}{noun}, put {timesPhrase mult} that many {eachS} on it instead."
      else
        s!"If one or more {kS}counters would be put on {art}{noun}, put {timesPhrase mult} that many {eachS} on it instead."
    else
      s!"If one or more {kS}counters would be put on {art}{noun}, that many plus {englishNumber add} {kS}counters are put on it instead."
  | .preventDamage .self none => "Prevent all damage that would be dealt to this."
  | .preventDamage .self (some v) =>
    s!"Prevent {toOracleStr v { ctx with capitalize := false }} of the damage that would be dealt to this."
  | .preventDamage (.matching sc) none =>
    s!"Prevent all damage that would be dealt to {toOracleStr sc { ctx with plural := true, capitalize := false }}."
  | .preventDamage (.matching sc) (some v) =>
    s!"Prevent {toOracleStr v { ctx with capitalize := false }} of the damage that would be dealt to {toOracleStr sc { ctx with plural := true, capitalize := false }}."
  | .preventDamageToPlayer pf none =>
    let whoS := if pf == .you then "you" else toOracleStr pf { ctx with capitalize := false }
    s!"Prevent all damage that would be dealt to {whoS}."
  | .preventDamageToPlayer pf (some v) =>
    let whoS := if pf == .you then "you" else toOracleStr pf { ctx with capitalize := false }
    s!"Prevent the next {toOracleStr v { ctx with capitalize := false }} damage that would be dealt to {whoS}."
  | .modifyDamage sc false .any 2 (.const 0) =>
    if sc == StaticAbility.scopeEquippedCreature then "Double all damage equipped creature would deal."
    else s!"Double all damage {toOracleStr sc { ctx with plural := false, capitalize := false }} would deal."
  | .modifyDamage _ true (.playerOrObject { relation := .opponent, pred := .any } _) 1 (.const 1) =>
    "If a source you control would deal noncombat damage to an opponent or a permanent an opponent controls, it deals that much damage plus 1 instead."
  | .modifyDamage _ true (.playerOrObject { relation := .opponent, pred := .any } _) 1 (.objectStat .power .this) =>
    "If a source you control would deal noncombat damage to an opponent or a permanent an opponent controls, instead it deals that much damage plus X, where X is this creature's power."
  | .modifyDamage _ nc _ mult add =>
    let dmg := if nc then "noncombat damage" else "damage"
    if mult > 1 then s!"If a source you control would deal {dmg}, it deals {timesPhrase mult} that much instead."
    else s!"If a source you control would deal {dmg}, it deals that much plus {toOracleStr add { ctx with capitalize := false }} instead."
  | .healOtherDamageWhenDealt _ =>
    "If damage would be dealt to this creature, instead that damage is dealt, but all other damage already dealt to it is healed."
  | .unspentManaBecomesColorless _ =>
    "If you would lose unspent mana, that mana becomes colorless instead."
  | .exileOnLeaveStack =>
    "If this spell would leave the stack, exile it instead of putting it anywhere else."
  | .entersTappedAndAttackingSameDefender =>
    "This creature enters tapped and attacking the same defender."
  | .modifyLifeGain _ 0 2 =>
    "If you would gain life, you gain twice that much life instead."
  | .modifyLifeGain _ add mult =>
    if mult > 1 then s!"If you would gain life, you gain {timesPhrase mult} that much life instead."
    else s!"If you would gain life, you gain that much life plus {add} instead."
  | .replaceDrawWithRevealUntil _ opt =>
    let mayS := if opt then "may instead" else "instead"
    s!"If you would draw a card, you {mayS} choose land or nonland and reveal cards from the top of your library until you reveal a card of the chosen kind. Put that card into your hand and put all other cards revealed this way on the bottom of your library in a random order."
  | .all _ => ""

private partial def renderStaticReplacement (ctx : PrintCtx) (cond? : Option Condition)
    (spec : StaticReplacementSpec) : String :=
  match cond?, spec with
  | some c, .entersTappedAndAttacking sc =>
    let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
    s!"If {indefinite noun} {noun} would enter while {renderConditionClause ctx c}, instead it enters tapped and attacking."
  | _, _ =>
    let flat := spec.flatten
    let body :=
      if flat == #[.entersTapped .self none, .asEntersChoose .color] then
        "This land enters tapped. As it enters, choose a color."
      else
        String.intercalate " " (flat.toList.map (renderStaticReplacementOne ctx))
    match cond? with
    | none => body
    | some c =>
      let lowBody := match body.toList with
        | [] => ""
        | ch :: cs => String.ofList (ch.toLower :: cs)
      s!"As long as {renderConditionClause ctx c}, {lowBody}"

private partial def renderContinuous (ctx : PrintCtx) (cond? : Option Condition)
    (sc : ObjectFilter) (mod : ContinuousModification) : String :=
  -- CR 722.2: Station striation (`N+ | [P/T] <abilities>`)
  match cond? with
  | some (.cmp .ge (.counterCount (some .charge) .this) (.const n)) =>
    if sc == StaticAbility.scopeSelf && n > 0 then
      let flat := mod.flatten
      let ptPart? : Option String :=
        flat.findSome? fun
          | .setBasePT (some (.const p)) (some (.const t)) => some s!"[{p}/{t}]"
          | _ => none
      let abLines : List String := Id.run do
        let mut out : List String := []
        for m in flat do
          match m with
          | .modifyTypes _ | .setBasePT _ _ => pure ()
          | .grantKeywords ks =>
            if !ks.isEmpty then
              out := out ++ (KeywordAbility.renderOracleLines ks)
          | .grantActivated abs =>
            for ab in abs do out := out ++ [printActivatedAbility ctx ab]
          | .grantTriggered trs =>
            for tr in trs do out := out ++ [printTriggeredAbility tr]
          | .grantStatic sas =>
            for sa in sas do out := out ++ [printStaticAbility ctx sa]
          | _ => pure ()
        return out
      let pfx := match ptPart? with
        | some pt => s!"{n.toNat}+ | {pt}"
        | none => s!"{n.toNat}+ |"
      match abLines with
      | [] => pfx
      | first :: rest =>
        let head := s!"{pfx} {first}"
        String.intercalate "\n" (head :: rest)
    else renderContinuousRegular ctx cond? sc mod
  | _ => renderContinuousRegular ctx cond? sc mod

private partial def renderContinuousRegular (ctx : PrintCtx) (cond? : Option Condition)
    (sc : ObjectFilter) (mod : ContinuousModification) : String :=
  let flat := mod.flatten
  let kwOnlyMod := !flat.isEmpty && flat.all fun | .grantKeywords _ => true | _ => false
  let (subj0, isPl) :=
    if kwOnlyMod then
      match sc.zones.zones.toList, sc.pred with
      | [.battlefield], .all #[.otherThan .this, .hasType .creature, .hasSubtype (.literal s), .controlledBy .you] =>
        (s!"other {s.pluralName} you control", true)
      | [.battlefield], .all #[.otherThan .this, .hasType .creature, .any ps, .controlledBy .you] =>
        let subs := ps.toList.filterMap fun | .hasSubtype (.literal s) => some s | _ => none
        if subs.length == ps.size && !subs.isEmpty then
          (s!"other {joinedSubtypes subs.toArray CardSubtype.pluralName} you control", true)
        else renderScopeSubject ctx sc
      | _, _ => renderScopeSubject ctx sc
    else renderScopeSubject ctx sc
  -- Special cases that combine player rule + object modification cleanly in one sentence
  let hasPlayerHexproof := flat.any fun
    | .applyRule (.player (.hexproof { relation := .you, pred := .any } none)) => true
    | _ => false
  let hasPlayerProtChosen := flat.any fun
    | .applyRule (.player (.protectionFrom { relation := .you, pred := .any } .chosenCardType)) => true
    | _ => false
  let (subj, isPl) :=
    if hasPlayerHexproof || hasPlayerProtChosen then (s!"you and {subj0}", true)
    else (subj0, isPl)
  let getVerb := if isPl then "get" else "gets"
  let haveVerb := if isPl then "have" else "has"
  let isVerb := if isPl then "are" else "is"
  let loseVerb := if isPl then "lose" else "loses"
  let clauses : List String := Id.run do
    let mut out : List String := []
    for m in flat do
      match m with
      | .modifyPT p t =>
        out := out ++ [renderDynamicModifyPT ctx getVerb p t]
      | .setBasePT (some (.const p)) (some (.const t)) =>
        -- Merged below with modifyTypes when paired (e.g. Construct 5/5)
        out := out ++ [s!"with base power and toughness {p}/{t}"]
      | .setBasePT (some p) (some t) =>
        out := out ++ [s!"{haveVerb} base power and toughness {toOracleStr p { ctx with capitalize := false }}/{toOracleStr t { ctx with capitalize := false }}"]
      | .setBasePT (some p) none =>
        out := out ++ [s!"{haveVerb} base power {toOracleStr p { ctx with capitalize := false }}"]
      | .setBasePT none (some t) =>
        out := out ++ [s!"{haveVerb} base toughness {toOracleStr t { ctx with capitalize := false }}"]
      | .setBasePT none none => pure ()
      | .grantKeywords ks =>
        if !ks.isEmpty then
          out := out ++ [s!"{haveVerb} {renderKeywordsAndWards ks}"]
      | .loseKeywords ks =>
        if !ks.isEmpty then
          out := out ++ [s!"{loseVerb} {KeywordAbility.joinedAnd ks}"]
      | .grantActivated abs =>
        for ab in abs do
          let q := printActivatedAbility ctx ab
          let qDot := if q.endsWith "." then q else q ++ "."
          out := out ++ [s!"{haveVerb} \"{qDot}\""]
      | .grantTriggered trs =>
        for tr in trs do
          let q := printTriggeredAbility tr
          let qDot := if q.endsWith "." then q else q ++ "."
          out := out ++ [s!"{haveVerb} \"{qDot}\""]
      | .grantStatic sas =>
        for sa in sas do
          match sa with
          | .ruleModifying none (.combat (.cantBeBlocked .self)) =>
            out := out ++ ["can't be blocked"]
          | .ruleModifying none (.combat (.maxAttackersPerPermanent .self n)) =>
            let word := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
            out := out ++ [s!"{haveVerb} \"No more than {word} can attack this planeswalker each combat.\""]
          | other =>
            let q := printStaticAbility ctx other
            let qDot := if q.endsWith "." then q else q ++ "."
            out := out ++ [s!"{haveVerb} \"{qDot}\""]
      | .copyActivatedFrom src =>
        match src.pred with
        | .all #[.isCard, .hasSubtype (.literal sub)] =>
          out := out ++ [s!"{haveVerb} all activated abilities of all {sub} cards in your graveyard"]
        | _ =>
          out := out ++ [s!"{haveVerb} all activated abilities of {toOracleStr src { ctx with plural := true, capitalize := false }}"]
      | .loseAllAbilities =>
        out := out ++ [s!"{loseVerb} all abilities"]
      | .gainControl _ =>
        out := out ++ ["is controlled by you"]
      | .exchangeControl _ =>
        out := out ++ ["exchanges control"]
      | .becomeCopyOf _ _ =>
        out := out ++ ["is a copy"]
      | .addAllCreatureTypes =>
        out := out ++ [s!"{isVerb} all creature types"]
      | .modifyTypes tm =>
        let supStr := String.intercalate " " (tm.supertypes.toList.map Supertype.oracleWord)
        let subStr := String.intercalate " " (tm.subtypes.toList.map CardSubtype.englishName)
        let typStr := String.intercalate " " (tm.types.toList.map CardType.oracleWord)
        let desc := String.intercalate " " ([supStr, subStr, typStr].filter (!·.isEmpty))
        let inAdd := match tm.mode with
          | .add | .addDedup => " in addition to its other types"
          | .set | .setAndKeepNoncreatureSubtypes => ""
        out := out ++ [s!"{isVerb} {indefinite desc} {desc}{inAdd}"]
      | .modifyColors cm =>
        let names := Color.all.filter cm.colors.contains |>.map Color.englishName
        let desc := if names.isEmpty then "colorless" else String.intercalate " and " names
        out := out ++ [s!"{isVerb} {desc}"]
      | .applyRule (.all #[.combat (.cantAttack .self), .combat (.cantBlock .self none)]) =>
        out := out ++ ["can't attack or block"]
      | .applyRule (.combat (.cantAttack .self)) =>
        out := out ++ ["can't attack"]
      | .applyRule (.combat (.cantAttackAlone .self)) =>
        out := out ++ ["can't attack alone"]
      | .applyRule (.combat (.cantBlock .self none)) =>
        out := out ++ ["can't block"]
      | .applyRule (.game (.doesntUntapDuringUntapStep .self none)) =>
        out := out ++ ["doesn't untap during its controller's untap step"]
      | .applyRule (.game (.cantBecomeUntapped .self)) =>
        out := out ++ ["can't become untapped"]
      | .applyRule (.game (.cantBeBeamedUp .self)) =>
        out := out ++ ["can't be beamed up"]
      | .applyRule (.combat (.goaded .self)) =>
        out := out ++ [s!"{isVerb} goaded"]
      | .applyRule (.player (.hexproof _ none)) => pure ()
      | .applyRule (.player (.protectionFrom _ _)) => pure ()
      | .applyRule r =>
        out := out ++ [renderRuleMod ctx none r]
      | .all _ => pure ()
    return out
  -- Canonical Oracle smoothing for paired clauses:
  let body :=
    -- Puppet Crafting: Construct creature + base P/T 5/5 in addition to its other types
    if sc == StaticAbility.scopeEnchantedPermanent && flat.size == 2 &&
        (match flat[0]!, flat[1]! with
         | .modifyTypes tm, .setBasePT (some (.const p)) (some (.const t)) =>
           tm.subtypes == #[.construct] && p == 5 && t == 5
         | _, _ => false) then
      "Enchanted permanent is a Construct creature with base power and toughness 5/5 in addition to its other types."
    -- "has flying and \"Whenever...\"" (Medic's Kitesail / Reaver Cleaver)
    else if clauses.length == 3 && (clauses[1]!).startsWith "has " && (clauses[2]!).startsWith "has \"" then
      let c0 := clauses[0]!
      let c1 := clauses[1]!
      let c2 := (clauses[2]!.drop 4).copy
      s!"{capitalizeAscii subj} {c0} and {c1} and {c2}"
    -- "gets +2/+2, has first strike and vigilance, and is a legendary Soldier in addition to its other types."
    else if clauses.length == 3 && (clauses[2]!).startsWith "is a " then
      s!"{capitalizeAscii subj} {clauses[0]!}, {clauses[1]!}, and {clauses[2]!}."
    else
      let joined :=
        match clauses with
        | [] => ""
        | [a] => a
        | [a, b] => s!"{a} and {b}"
        | xs => s!"{String.intercalate ", " xs.dropLast}, and {xs.getLast!}"
      if joined.endsWith "\"" then s!"{capitalizeAscii subj} {joined}"
      else s!"{capitalizeAscii subj} {joined}."
  match cond? with
  | none => body
  | some .isYourTurn =>
    let lowBody := match body.toList with
      | [] => ""
      | ch :: cs => String.ofList (ch.toLower :: cs)
    s!"During your turn, {lowBody}"
  | some c =>
    -- Trailing "as long as ..." for threshold / other-subtype / Jace / hexproof-until-combat / power+flying
    let trailing :=
      sc == StaticAbility.scopeSelf &&
      match c with
      | .cmp .ge (.playerMetric .graveyardSize .you) (.const _) => true
      | .exists (.inZones .battlefield (.all #[.otherThan .this, .hasSubtype (.literal _), .controlledBy .you])) => true
      | .exists (.inZones .battlefield (.all #[.hasType .planeswalker, .hasSubtype (.literal _), .controlledBy .you])) => true
      | .forAll .this (.not (.history (.dealtDamageThisTurn true none false))) => true
      | _ => false
    if trailing then
      let bodyNoDot := if body.endsWith "." then (body.dropEnd 1).copy else body
      s!"{bodyNoDot} as long as {renderConditionClause ctx c}."
    else
      let lowBody := match body.toList with
        | [] => ""
        | ch :: cs => String.ofList (ch.toLower :: cs)
      s!"As long as {renderConditionClause ctx c}, {lowBody}"

partial def printStaticAbility (ctx : PrintCtx) (ab : StaticAbility) : String :=
  match ab with
  | .characteristicDefining cda => renderCda ctx cda
  | .continuous cond? sc mod => renderContinuous ctx cond? sc mod
  | .ruleModifying cond? rule => renderRuleMod ctx cond? rule
  | .costModifier cond? tgt mod => renderCostMod ctx cond? tgt mod
  | .replacement cond? spec => renderStaticReplacement ctx cond? spec
  | .enchantRestriction slot => renderEnchant ctx slot


end

/-! ### 6. Public Namespace Entry Points & `ToOracle` / `ToString` Instances -/

namespace GrantedAbility

/-- Quoted rules-text suffix printed inside `CustomTokenSpec.oracleNoun` when
Oracle text writes `with "..."` inline on the token description. -/
def oracleQuote? (ga : GrantedAbility) : Option String :=
  printGrantedAbilityQuote? ga

end GrantedAbility

namespace CopyModification

/-- Render one `CopyModification` as an Oracle exception phrase (CR 707.9). -/
def toOraclePhrase? (cm : CopyModification) : Option String :=
  printCopyModPhrase? cm

end CopyModification

namespace TokenSpec

/-- Oracle singular noun phrase for a custom token (CR 111.3 / 111.11). -/
def customOracleNoun (s : CustomTokenSpec) : String :=
  printCustomTokenNoun s

/-- Oracle singular noun phrase for `t` (CR 111.3 / 111.10 / 111.11 / 707.9). -/
def oracleNoun (t : TokenSpec) : String :=
  printTokenNoun t

instance : ToOracle TokenSpec where
  toOracle ctx t :=
    let s := if ctx.plural then printTokenPluralNoun t else printTokenNoun t
    if ctx.capitalize then capitalizeAscii s else s

/-- Plural Oracle noun: the singular form with `token` → `tokens`. -/
def pluralNoun (t : TokenSpec) : String :=
  printTokenPluralNoun t

/-- Noun phrase for `n` created tokens (`a Treasure token`, `two 2/2 green
Wolf creature tokens`). -/
def createdTokensPhrase (t : TokenSpec) (n : Nat) (tapped := false) : String :=
  let tappedS := if tapped then "tapped " else ""
  if n == 1 then s!"a {tappedS}{printTokenNoun t}"
  else s!"{englishNumber n} {tappedS}{printTokenPluralNoun t}"

/-- Oracle "create …" clause for `n` tokens of this spec. -/
def createPhrase (t : TokenSpec) (n : Nat) (tapped := false) : String :=
  printTokenCreatePhrase t n tapped

end TokenSpec

namespace Instruction

/-- Canonical Oracle rendering of an `Instruction` with targeting context `targets`. -/
def toOracleWith (ctx : PrintCtx) (targets : TargetSpec) (i : Instruction)
    (anaphor0 : Array Nat := #[]) : String :=
  printInstructionWith ctx targets i anaphor0

/-- Canonical Oracle rendering of an `Instruction` with an optional single-target noun. -/
def toOracle (ctx : PrintCtx) (noun : String := "") (i : Instruction) : String :=
  if noun.isEmpty then printInstructionWith ctx .none i
  else
    let s := printInstructionWith ctx .none i
    s.replace "target permanent" noun

instance : ToOracle Instruction where
  toOracle ctx i := printInstructionWith ctx .none i

end Instruction

namespace Effect

/-- Canonical Oracle rendering of an `Effect` (computed purely from `targets` and `body`). -/
def toOracle (ctx : PrintCtx) (e : Effect) : String :=
  printEffect ctx e

/-- Canonical Oracle-style text for this effect. -/
def toNotation (e : Effect) : String :=
  printEffect {} e

instance : ToOracle Effect where
  toOracle := toOracle

instance : ToString Effect where
  toString := toNotation

end Effect

namespace ActivatedAbility

/-- Canonical Oracle rendering of an `ActivatedAbility` (CR 602.1 / 605 / 606 / 702.6,29,122,142,177,184,193). -/
def toOracle (ctx : PrintCtx) (ab : ActivatedAbility) : String :=
  printActivatedAbility ctx ab

def toNotation (ab : ActivatedAbility) : String :=
  printActivatedAbility {} ab

instance : ToOracle ActivatedAbility where
  toOracle := toOracle

instance : ToString ActivatedAbility where
  toString := toNotation

end ActivatedAbility

namespace TriggeredAbility

/-- Effect clause rendered compositionally through the unified `Instruction` / `Effect` printer. -/
def resolutionPhrase (t : Effect) : String :=
  printEffect { capitalize := false } t

/-- Sentence whose printed "When/Whenever …" lead-in differs from the generic
`eventPrefix` but whose effect clause is the shared `resolutionPhrase`. -/
def leadInSentence (ab : TriggeredAbility) (lead : String) : String :=
  s!"{lead}, {resolutionPhrase ab.effect}."

def toNotation (ab : TriggeredAbility) : String :=
  printTriggeredAbility ab

instance : ToString TriggeredAbility where
  toString := toNotation

instance : ToOracle TriggeredAbility where
  toOracle _ ab := toNotation ab

end TriggeredAbility

namespace StaticAbility

def toOracle (ctx : PrintCtx) (ab : StaticAbility) : String :=
  printStaticAbility ctx ab

def toNotation (ab : StaticAbility) : String :=
  printStaticAbility {} ab

instance : ToOracle StaticAbility where
  toOracle := toOracle

instance : ToString StaticAbility where
  toString := toNotation

end StaticAbility

end Mtg.Engine
