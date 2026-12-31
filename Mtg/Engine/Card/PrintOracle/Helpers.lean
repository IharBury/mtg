import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Card.TargetTriggerPrint
import Mtg.Engine.Card.Token
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.ActivatedAbility
import Mtg.Engine.Card.StaticAbility

/-!
# `PrintOracle` Shared Instruction & Reference Helpers

Non-mutual formatting helpers for references, zone moves, library inspection/search,
target-slot tracking, `ModalSpec.modalHeader`, and the `PrintOracleHooks` tie-in
record used to break the `Ability`-layer `ToOracle` mutual block across parallel
modules.
-/

namespace Mtg.Engine

namespace PrintOracle

/-- Tie-in hooks decoupling `PrintOracle.Instruction` and `PrintOracle.Abilities`
so they compile in parallel without a single monolithic `mutual` block. -/
structure PrintOracleHooks where
  printInstructionWith : PrintCtx → TargetSpec → Instruction → Array Nat → String
  printEffect : PrintCtx → Effect → String
  printTriggeredAbility : TriggeredAbility → String
  printActivatedAbility : PrintCtx → ActivatedAbility → String
  printStaticAbility : PrintCtx → StaticAbility → String
  printCopyModPhrase? : CopyModification → Option String
  printTokenNoun : TokenSpec → String
  printTokenPluralNoun : TokenSpec → String
  printTokenCreatePhrase : TokenSpec → Nat → Bool → String
  printReplSpec : PrintCtx → TargetSpec → StaticReplacementSpec → Array Nat → Bool → String
  renderStaticReplacement : PrintCtx → Option Condition → StaticReplacementSpec → TargetSpec → Array Nat → String
deriving Inhabited

/-! ### 1. Non-Mutual Instruction Printing Helpers -/

def applyCap (ctx : PrintCtx) (s : String) : String :=
  if ctx.capitalize then capitalizeAscii s else s

def andJoin (xs : List String) : String :=
  match xs with
  | [a, b] => s!"{a} and {b}"
  | [] | [_] => String.intercalate "" xs
  | a :: b :: c :: rest =>
    let xs := a :: b :: c :: rest
    s!"{String.intercalate ", " xs.dropLast}, and {xs.getLast (List.cons_ne_nil _ _)}"

def printCountInt (v : ValueExpr) : Option Nat :=
  match v with
  | .const n => if n >= 0 then some n.toNat else none
  | _ => none

def printVal (ctx : PrintCtx) : ValueExpr → String
  | .const n => toString n
  | .chosenX => "X"
  | .eventAmount => "that much"
  | v => toOracleStr v { ctx with capitalize := false }

def printSignedValExpr (ctx : PrintCtx) : ValueExpr → String
  | .const n => if n >= 0 then s!"+{n}" else toString n
  | .binary .sub (.const 0) inner => s!"-{printVal ctx inner}"
  | v => s!"+{printVal ctx v}"

def printSharedCharacteristic : SharedCharacteristic → String
  | .color => "a color"
  | .cardType => "a card type"
  | .permanentType => "a permanent type"
  | .creatureType => "a creature type"
  | .landType => "a land type"
  | .subtype => "a subtype"
  | .name => "a name"

def printPlayerDesignation : PlayerDesignation → String
  | .citysBlessing => "the city's blessing"
  | .enduringStory => "an enduring story"
  | .initiative => "the initiative"

def printPermDesignationTag : PermanentDesignationTag → String
  | .prepared => "prepared"
  | .harnessed => "harnessed"
  | .goaded => "goaded"
  | .ringBearer => "as your Ring-bearer"
  | .saddled => "saddled"
  | .solved => "solved"
  | .suspected => "suspected"
  | .monstrous => "monstrous"
  | .classLevel n => s!"level {n}"
  | .echoUnpaid => "echo unpaid"
  | .renowned => "renowned"

def printAsEntersChoicePhrase : AsEntersChoiceKind → String
  | .color => "a color"
  | .colorExcept excl => s!"a color other than {excl.englishName}"
  | .twoColors => "two colors"
  | .creatureType => "a creature type"
  | .creatureTypeOf allowed => orJoin (allowed.toList.map CardSubtype.englishName)
  | .planeswalkerType => "a planeswalker type"
  | .cardType allowed =>
    if allowed.isEmpty then "a card type"
    else orJoin (allowed.toList.map CardType.oracleWord)
  | .cardTypeExcept excl _ => s!"a card type other than {excl.oracleWord}"
  | .sharedCraftCardType => "a card type shared among two exiled cards used to craft it"
  | .basicLandType => "a basic land type"
  | .nonlandCardName => "a nonland card name"
  | .anyCardName _ => "any card name"
  | .oddOrEven => "odd or even"
  | .numberRange lo hi => s!"a number between {lo} and {hi}"
  | .opponent => "an opponent"
  | .player => "a player"
  | .twoPlayers => "two players"
  | .namedAnchors opts => String.intercalate " or " opts.toList
  | .anyNumber => "a number"
  | .payAnyLife => "any amount of life"
  | .creatureNameAndType => "a creature card name and a creature type"

def printSlotRef (targets : TargetSpec) (i : Nat) (fallback : String) : String :=
  let s0 := targets.announcedSlotNoun i
  let s :=
    if !s0.isEmpty && i == 1 &&
        targets.crossSlotConstraints.any (fun c => c.relation == .distinct && c.slots == #[0, 1]) &&
        !(s0.map Char.toLower).startsWith "a second " &&
        !(s0.map Char.toLower).startsWith "any other " &&
        !(s0.map Char.toLower).startsWith "another " then
      if s0.map Char.toLower == "any target" then
        "another target"
      else if (s0.map Char.toLower).startsWith "up to one " then
        s!"up to one other {(s0.drop 10).copy}"
      else if (s0.map Char.toLower).startsWith "up to " && (s0.map Char.toLower).endsWith " targets" then
        s!"{(s0.dropEnd 8).copy} other targets"
      else
        s!"a second {s0}"
    else if !s0.isEmpty && i == 2 &&
        targets.crossSlotConstraints.any (fun c => c.relation == .distinct && c.slots == #[0, 2]) &&
        targets.crossSlotConstraints.any (fun c => c.relation == .distinct && c.slots == #[1, 2]) &&
        !(s0.map Char.toLower).startsWith "a third " &&
        !(s0.map Char.toLower).startsWith "third " then
      if s0.map Char.toLower == "any target" then
        "a third target"
      else
        s!"a third {s0}"
    else s0
  if !s.isEmpty then s else fallback

partial def pushSlot (acc : Array Nat) (i : Nat) : Array Nat :=
  if acc.contains i then acc else acc.push i

def mergeSlots (a b : Array Nat) : Array Nat :=
  b.foldl pushSlot a

def mentionedSlotsFold : AstFold (Array Nat) := {
  expr := {
    onObjectRef := fun r acc =>
      match r with
      | .target i => pushSlot acc i
      | _ => acc
    onPlayerExpr := fun p acc =>
      match p with
      | .target i | .targetOrController i => pushSlot acc i
      | _ => acc
    onObjectExpr := fun o acc =>
      match o with
      | .target i => pushSlot acc i
      | .allTargets => pushSlot acc 0
      | _ => acc
  }
  onRecipientExpr := fun r acc =>
    match r with
    | .targetSlot i => pushSlot acc i
    | .allTargets => pushSlot acc 0
    | _ => acc
  skipEffect := fun eff => eff.hasOwnTargets
  skipActivated := fun ab => ab.effect.hasOwnTargets
}

def objMentionedSlots (o : ObjectExpr) : Array Nat :=
  mentionedSlotsFold.expr.foldObjectExpr #[] o

def playerMentionedSlots (p : PlayerExpr) : Array Nat :=
  mentionedSlotsFold.expr.foldPlayerExpr #[] p

def condMentionedSlots (c : Condition) : Array Nat :=
  mentionedSlotsFold.expr.foldCondition #[] c

def ruleModMentionedSlots (r : RuleModification) : Array Nat :=
  mentionedSlotsFold.foldRuleModification #[] r

def trigPatMentionedSlots (p : TriggerPattern) : Array Nat :=
  mentionedSlotsFold.foldTriggerPattern #[] p

def instrMentionedSlots (i : Instruction) : Array Nat :=
  mentionedSlotsFold.foldInstruction #[] i

partial def printObjRef (ctx : PrintCtx) (targets : TargetSpec) (o : ObjectExpr)
    (anaphor0 : Array Nat := #[]) : String :=
  match o with
  | .this => ctx.selfRef
  | .grantor => "the permanent that granted this ability"
  | .tokenCreator _ => "the permanent that created it"
  | .target i =>
    if anaphor0.contains i then "it"
    else printSlotRef targets i (if i == 0 then "target permanent" else s!"target {i + 1}")
  | .outerTarget 0 => "that previously targeted permanent"
  | .outerTarget i => s!"outer target {i + 1}"
  | .allTargets =>
    if anaphor0.contains 0 then "them"
    else if !targets.isEmpty then targets.noun else "those targets"
  | .attachedHost => "enchanted creature"
  | .triggerSubject => "that permanent"
  | .targetsOf s => s!"objects targeted by {printObjRef ctx targets s anaphor0}"
  | .stepObjects v => if v.idx == 0 then "those cards" else s!"the objects from step {v.idx}"
  | .linkedExile src => s!"a card exiled with {printObjRef ctx targets src anaphor0}"
  | .craftedWith .this =>
    if ctx.plural then "the exiled cards used to craft it" else "an exiled card used to craft it"
  | .craftedWith src =>
    let srcS := printObjRef { ctx with capitalize := false } targets src anaphor0
    if ctx.plural then s!"the exiled cards used to craft {srcS}" else s!"an exiled card used to craft {srcS}"
  | .costPaidObjects => "those exiled cards"
  | .manifestDreadGraveyard => "a card you put into your graveyard this way"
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
  | .bottomOfLibrary who n =>
    let whoS :=
      match who with
      | .you => "your"
      | .target i =>
        let pS := if anaphor0.contains i then "that player" else printSlotRef targets i "target player"
        s!"{pS}'s"
      | _ => s!"{toOracleStr who { ctx with capitalize := false }}'s"
    match printCountInt n with
    | some 1 => s!"the bottom card of {whoS} library"
    | some k => s!"the bottom {k} cards of {whoS} library"
    | none => s!"the bottom {printVal ctx n} cards of {whoS} library"
  | .triggerBand => "the other creatures in that band"
  | .filter objs pred =>
    let base := printObjRef ctx targets objs anaphor0
    let pStr := toOracleStr pred { ctx with capitalize := false }
    s!"{base} matching {pStr}"
  | .extremum dir metric among =>
    let dStr := match dir with | .max => "greatest" | .min => "least"
    let mStr := metric.oracleWord
    s!"the {dStr} {mStr} among {printObjRef ctx targets among anaphor0}"
  | .union xs =>
    match xs.toList with
    | [.target i, .inZones { zones := #[.battlefield], owner := .any } (.all #[.otherThan (.target j), .shares .name (.target k)])] =>
      if i == j && i == k then
        let tS := printObjRef ctx targets (.target i) anaphor0
        s!"{tS} and all other permanents with the same name as that permanent"
      else String.intercalate " and " (xs.toList.map fun x => printObjRef ctx targets x anaphor0)
    | [.target i, .inZones { zones := #[.battlefield], owner := .any } (.all #[.otherThan (.target j), .hasType ty, .shares .name (.target k)])] =>
      if i == j && i == k then
        let tS := printObjRef ctx targets (.target i) anaphor0
        s!"{tS} and all other {ty.pluralName} with the same name as that {ty.oracleWord}"
      else String.intercalate " and " (xs.toList.map fun x => printObjRef ctx targets x anaphor0)
    | _ =>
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
    if pred == .anyObject || pred == .isKind .card then s!"all cards from {gyS}"
    else
      let pS := toOracleStr pred { ctx with capitalize := false }
      if pS.endsWith " card" then s!"{pS} in {gyS}"
      else s!"{pS} card in {gyS}"
  | o@(.inZones { zones := #[.battlefield], owner := .any } _) =>
    let raw := toOracleStr o { ctx with capitalize := false }
    let mentioned := objMentionedSlots o
    if mentioned.any anaphor0.contains && (raw.contains "target player" || raw.contains "target opponent") then
      let pl := toOracleStr o { ctx with plural := true, capitalize := false }
      pl.replace "target player" "that player" |>.replace "target opponent" "that opponent"
    else if raw.contains "target's " then
      match mentioned.find? (fun i => !anaphor0.contains i) with
      | some i =>
        let pl := toOracleStr o { ctx with plural := true, capitalize := false }
        let slotS := printSlotRef targets i "target"
        pl.replace "target's " s!"{slotS}'s "
      | none => raw
    else raw
  | o => toOracleStr o { ctx with capitalize := false }

def printEachObj (ctx : PrintCtx) (targets : TargetSpec) (o : ObjectExpr)
    (anaphor0 : Array Nat := #[]) : String :=
  match o with
  | .inZones zs pred =>
    let s := toOracleStr (ObjectExpr.inZones zs pred) { ctx with plural := false, capitalize := false }
    let s := if s.startsWith "another " then "other " ++ (s.drop 8).copy else s
    s!"each {s}"
  | .allTargets =>
    if anaphor0.contains 0 then "each of them"
    else if let [sl0] := targets.slots.toList then
      if sl0.count != .exact 1 then s!"each of {targets.noun}"
      else printObjRef ctx targets .allTargets anaphor0
    else printObjRef ctx targets .allTargets anaphor0
  | o => printObjRef ctx targets o anaphor0

def printPlayerRef (ctx : PrintCtx) (targets : TargetSpec) (p : PlayerExpr)
    (anaphor0 : Array Nat := #[]) : String :=
  match p with
  | .you => "you"
  | .activePlayer => "the active player"
  | .defendingPlayer => "defending player"
  | .monarch => "the monarch"
  | .enchantedPlayer => "enchanted player"
  | .target i => if anaphor0.contains i then "that player" else printSlotRef targets i "target player"
  | .targetOrController i =>
    if anaphor0.contains i then "that player or that planeswalker's controller"
    else s!"{printSlotRef targets i "target player or planeswalker"}'s controller"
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
  | .triggerPlayer .assistingPlayer => "that player"
  | .triggerPlayer _ => "that player"
  | .stepPlayers v => if v.idx == 0 then "that player" else s!"the player from step {v.idx}"
  | .matching .opponent .any => "each opponent"
  | .matching .anyPlayer .any => "each player"
  | p => toOracleStr p { ctx with capitalize := false }

def printPossessivePlayer (ctx : PrintCtx) (targets : TargetSpec) (p : PlayerExpr)
    (anaphor0 : Array Nat := #[]) : String :=
  match p with
  | .you => "your"
  | p => s!"{printPlayerRef ctx targets p anaphor0}'s"

def printObjectMetric : ObjectMetric → String
  | .one => "count"
  | .stat s => s.oracleWord
  | .counterCount none => "counters"
  | .counterCount (some k) => s!"{k.oracleName} counters"
  | .colorCount => "colors"
  | .name => "names"
  | .timesAttackedThisTurn => "times attacked this turn"

def printExprCount (ctx : PrintCtx) : ExprCountRange → String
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

def printDestOwner (ctx : PrintCtx) (targets : TargetSpec) : DestOwnerSpec → String
  | .controller => "your"
  | .owner => "its owner's"
  | .player w => printPossessivePlayer ctx targets w

def printDestZone (ctx : PrintCtx) (targets : TargetSpec) (dest : DestZoneSpec)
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
  | .command => "to the command zone"
  | .library whose pos opt copt =>
    let ownerP := printDestOwner ctx targets whose
    if copt then
      s!"on your choice of the top or bottom of {ownerP} library"
    else if opt then
      match pos with
      | .fromTop (.const 1) => s!"second from the top or on the bottom of {ownerP} library"
      | .fromTop (.const 2) => s!"third from the top or on the bottom of {ownerP} library"
      | .fromTop (.const 3) => s!"fourth from the top or on the bottom of {ownerP} library"
      | .fromTop (.const 4) => s!"fifth from the top or on the bottom of {ownerP} library"
      | _ => s!"on {ownerP} choice of the top or bottom of {ownerP} library"
    else
      match pos with
      | .top => s!"on top of {ownerP} library"
      | .bottom => s!"on the bottom of {ownerP} library"
      | .bottomRandom => s!"on the bottom of {ownerP} library in a random order"
      | .fromTop (.const 1) => s!"into {ownerP} library second from the top"
      | .fromTop (.const 2) => s!"into {ownerP} library third from the top"
      | .fromTop (.const 3) => s!"into {ownerP} library fourth from the top"
      | .fromTop (.const 4) => s!"into {ownerP} library fifth from the top"
      | .fromTop v => s!"{printVal ctx v} from the top of {ownerP} library"
      | .shuffledIn => s!"into {ownerP} library, then shuffle"

def printGrantPlayPerm (ctx : PrintCtx) (targets : TargetSpec) (objStr : String)
    (perm : GrantPlayPermSpec) (anaphor0 : Array Nat := #[]) : String :=
  let durS :=
    match perm.duration with
    | .untilNextStepOf .you st => s!"until your next {st.englishName}"
    | .untilNextStepOf who st => s!"until {printPossessivePlayer ctx targets who anaphor0} next {st.englishName}"
    | .untilNextTurnOf .you => "until your next turn"
    | .untilNextTurnOf who => s!"until {printPossessivePlayer ctx targets who anaphor0} next turn"
    | .untilEndOfNextTurnOf .you => "until the end of your next turn"
    | .untilEndOfNextTurnOf who => s!"until the end of {printPossessivePlayer ctx targets who anaphor0} next turn"
    | .untilEndOfStepOnNextTurnOf .you .endOfCombat => "until end of combat on your next turn"
    | .untilEndOfStepOnNextTurnOf who .endOfCombat =>
      s!"until end of combat on {printPossessivePlayer ctx targets who anaphor0} next turn"
    | .untilEndOfStepOnNextTurnOf .you st => s!"until the end of {st.englishName} on your next turn"
    | .untilEndOfStepOnNextTurnOf who st =>
      s!"until the end of {st.englishName} on {printPossessivePlayer ctx targets who anaphor0} next turn"
    | other => toOracleStr other { ctx with capitalize := false }
  let verb := if perm.landsAllowed then "play" else "cast"
  let (noun, parityS) : String × String :=
    match perm.filter? with
    | some (.statParity .manaValue .odd) => (objStr, " if its mana value is odd")
    | some (.statParity .manaValue .even) => (objStr, " if its mana value is even")
    | some p => (s!"{toOracleStr p { ctx with capitalize := false }} {if perm.landsAllowed then "cards" else "spells"} from among {objStr}", "")
    | none => (objStr, "")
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
    else if perm.waterbendManaValue then " by waterbending {X} rather than paying its mana cost, where X is its mana value"
    else if let some ac := perm.altCost? then s!" by paying {ac.toNotation} rather than paying their mana costs"
    else if let some ec := perm.extraCost? then s!" by paying {ec.toNotation} in addition to its other costs"
    else if perm.anyManaType then ", and you may spend mana as though it were mana of any type to cast them"
    else if perm.anyManaColor then ", and mana of any type can be spent to cast them"
    else ""
  let advS := if perm.asAdventureOnly then " as an Adventure" else ""
  let turnS := if perm.duringYourTurnOnly then " during your turn" else ""
  let taxS :=
    if perm.extraGenericCost > 0 then
      if perm.extraGenericCostOpponentOnly then
        s!". A spell cast by an opponent this way costs \{{perm.extraGenericCost}} more to cast"
      else
        s!". A spell cast this way costs \{{perm.extraGenericCost}} more to cast"
    else if perm.reduceGenericCost > 0 then s!". Spells cast this way cost \{{perm.reduceGenericCost}} less to cast"
    else ""
  let hasteSacS :=
    if perm.grantCreatureHasteAndEndStepSacrifice then
      ". If you cast a creature spell this way, it gains haste and you sacrifice it at the beginning of the next end step"
    else ""
  let extraModeS :=
    if perm.extraModalMode then
      ". If it's a modal spell, you may choose an additional mode"
    else ""
  let tappedLandS :=
    if perm.landEntersTapped then ". Each land played this way enters tapped" else ""
  let afterTurnS :=
    if perm.afterCurrentTurn then " after the current turn has ended" else ""
  let fbS :=
    if perm.asFlashback then " (with flashback)"
    else if perm.asHarmonize then " (with harmonize)"
    else ""
  let copyPfx := if perm.copyAndCast then s!"copy {objStr}. " else ""
  let nowS := if perm.castNow then " now" else s!"{turnS}{afterTurnS} {durS}"
  let exS := if perm.exileOnResolveInstead then ". If a spell cast this way would be put into a graveyard, exile it instead" else ""
  let lesserMvS :=
    if perm.lesserMvThanOwnedCard then " (the card you own and each other with lesser mana value)"
    else if let some ref := perm.lesserMvThanObj? then
      s!" if it's a spell with lesser mana value than {printObjRef ctx targets ref anaphor0}"
    else ""
  let botS := if perm.bottomOfLibraryOnGraveyard then ". If that spell would be put into a graveyard, put it on the bottom of its owner's library instead" else ""
  let ownerDrawS := if perm.ownerDrawsOnPlay then ". Until end of turn, whenever you play a land or cast a spell this way, its owner draws a card" else ""
  let playDmgS := if perm.dealDamageToEachPlayerOnPlay > 0 then s!". When you play a card this way, {ctx.selfRef} deals {perm.dealDamageToEachPlayerOnPlay} damage to each player" else ""
  let optFreeS :=
    match perm.optionalFreeCastFilter? with
    | some fp =>
      s!". You may cast {toOracleStr fp { ctx with plural := false, capitalize := false }} spells this way without paying their mana costs"
    | none => ""
  let condS :=
    match perm.condition? with
    | some c => s!" if {toOracleStr c { ctx with capitalize := false }}"
    | none => ""
  let whoS :=
    match perm.beneficiary? with
    | some p => printPlayerRef ctx targets p anaphor0
    | none => "you"
  if perm.onePerNonlandCardType then
    let freeS := if perm.freeCast then " without paying its mana cost" else ""
    s!"{durS}, for each nonland card type, {whoS} may cast one spell of that type from among {objStr}{freeS}"
  else if perm.mayLookAt && perm.anyManaType && perm.landsAllowed && !perm.ownerDrawsOnPlay then
    let lookDurS := if perm.duration == .whileInZone .this .exile then "for as long as they remain exiled" else durS
    s!"{whoS} may look at and play those cards {lookDurS}. If {whoS} cast a spell this way, {whoS} may spend mana as though it were mana of any type to cast it"
  else if perm.mayLookAt && perm.anyManaColor && perm.landsAllowed && !perm.ownerDrawsOnPlay then
    let lookDurS := if perm.duration == .whileInZone .this .exile then "for as long as those cards remain exiled" else durS
    s!"{lookDurS}, {whoS} may look at and play those cards, and {whoS} may spend mana as though it were mana of any color to cast those spells"
  else if perm.mayLookAt && perm.anyManaColor && !perm.ownerDrawsOnPlay then
    let lookDurS := if perm.duration == .whileInZone .this .exile then "for as long as those cards remain exiled" else durS
    let filtS := match perm.filter? with
      | some (.isKind .permanentCard) => "permanent spells"
      | some p => s!"{toOracleStr p { ctx with plural := true, capitalize := false }} spells"
      | none => "spells"
    s!"{lookDurS}, {whoS} may look at them, {whoS} may cast {filtS} from among them, and {whoS} may spend mana as though it were mana of any color to cast those spells"
  else if perm.duration == .whileInZone .this .exile &&
      perm.condition? == some (.exists (.filter .this (.history (.receivedCounterThisTurn (some .lore) (some .you))))) &&
      perm.beneficiary?.isNone && perm.filter?.isNone then
    s!"during any turn you put a lore counter on this Saga, {whoS} may {verb} {countS}{noun}{advS}{mvS}{payS}{fbS}{taxS}{hasteSacS}{tappedLandS}{exS}{botS}"
  else if perm.duration == .indefinite &&
      perm.condition? == some (.cmp .ge (.countTurnEvents .attacked .you .isCommander) (.const 1)) &&
      perm.beneficiary?.isNone && perm.filter?.isNone then
    s!"during any turn you attacked with a commander, {whoS} may {verb} {countS}{noun}{advS}{mvS}{payS}{fbS}{taxS}{hasteSacS}{tappedLandS}{exS}{botS}"
  else if perm.duration == .indefinite &&
      perm.condition? == some (.cmp .ge (.countTurnEvents .attacked .you (.isToken true)) (.const 1)) &&
      perm.beneficiary?.isNone && perm.filter?.isNone then
    s!"during any turn you attacked with a token, {whoS} may {verb} {countS}{noun}{advS}{mvS}{payS}{fbS}{taxS}{hasteSacS}{tappedLandS}{exS}{botS}"
  else if perm.duration == .indefinite &&
      perm.condition? == some (.turnHistory (.eventOccurredThisTurn .you (.attackedWith (.sameAs .this) 1 false))) &&
      perm.beneficiary?.isNone && perm.filter?.isNone then
    s!"during any turn you attacked with this creature, {whoS} may {verb} {countS}{noun}{advS}{mvS}{payS}{fbS}{taxS}{hasteSacS}{tappedLandS}{exS}{botS}"
  else if perm.duration == .indefinite && perm.beneficiary?.isNone && perm.filter?.isNone &&
      (match perm.condition? with
       | some (.cmp .ge (.countTurnEvents .attacked .you (.hasType .creature)) (.const _)) => true
       | _ => false) then
    let n := match perm.condition? with
      | some (.cmp .ge (.countTurnEvents .attacked .you (.hasType .creature)) (.const k)) => k.toNat
      | _ => 3
    s!"during any turn you attacked with {englishNumber n} or more creatures, {whoS} may {verb} {countS}{noun}{advS}{mvS}{payS}{fbS}{taxS}{hasteSacS}{tappedLandS}{exS}{botS}"
  else
    let lookVerb := if perm.mayLookAt && perm.landsAllowed then "look at and play" else verb
    let grantKwS :=
      if perm.grantKeywords.isEmpty then ""
      else s!". If {whoS} do, it has {KeywordAbility.joinedAnd perm.grantKeywords}"
    s!"{copyPfx}{whoS} may {lookVerb} {countS}{noun}{advS}{mvS}{lesserMvS}{nowS}{payS}{parityS}{fbS}{condS}{taxS}{hasteSacS}{extraModeS}{tappedLandS}{exS}{botS}{ownerDrawS}{playDmgS}{optFreeS}{grantKwS}"

def printTypeSetMod (m : TypeSetMod) : String :=
  let sups := m.supertypes.toList.map Supertype.englishName
  let subs := m.subtypes.toList.map CardSubtype.englishName
  let tys := m.types.toList.map CardType.oracleWord
  let words := String.intercalate " " (sups ++ subs ++ tys)
  match m.mode with
  | .add | .addDedup => s!"{words} in addition to its other types"
  | .set => words
  | .setAndKeepNoncreatureSubtypes =>
    if m.types.isEmpty && m.supertypes.isEmpty && !m.subtypes.isEmpty &&
        m.subtypes.all CardSubtype.isCreatureType then
      words
    else
      s!"{words} (loses other creature types)"
  | .setKeepCorrelatedNoncreature =>
    s!"{words} losing other card types and creature types"

def printMoveSuffix (ctx : PrintCtx) (targets : TargetSpec) (mods : MoveMods)
    (anaphor0 : Array Nat := #[]) (pluralSubject : Bool := false) : String := Id.run do
  let mut parts : List String := []
  if mods.tapped then parts := parts ++ ["tapped"]
  match mods.attacking, mods.attackingPlayer? with
  | _, some pe =>
    parts := parts ++ [s!"and attacking {printPlayerRef ctx targets pe anaphor0}"]
  | true, none =>
    if mods.sameDefenderAsCostPaid then
      parts := parts ++ ["and attacking the same defender"]
    else
      parts := parts ++ ["and attacking"]
  | false, none => pure ()
  if mods.goaded then parts := parts ++ ["goaded"]
  if mods.enterFaceDown && mods.controllerMayLookAt then parts := parts ++ ["face down and look at it"]
  else if mods.enterFaceDown then parts := parts ++ ["face down"]
  if mods.mayEnterFaceDown then parts := parts ++ ["face up or face down"]
  if mods.enterFaceDownAsForestLand then parts := parts ++ ["face down. It's a Forest land"]
  if mods.enterFaceDownAsCyberman then parts := parts ++ ["face down. It's a 2/2 Cyberman artifact creature"]
  if mods.enterAsManifest then parts := parts ++ ["manifested"]
  if mods.enterAsCloak then parts := parts ++ ["cloaked"]
  if mods.assimilateOnEnter then parts := parts ++ ["assimilated"]
  if mods.cantBeRegenerated then
    parts := parts ++ [if pluralSubject then ". They can't be regenerated" else ". It can't be regenerated"]
  if mods.enterTransformed && mods.delayedReturn?.isNone then parts := parts ++ ["transformed"]
  if let some pred := mods.enterTappedAndAttackingIf? then
    let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
    parts := parts ++ [s!". If that card is {indefinite pS} {pS}, it enters tapped and attacking"]
  if mods.mayTransformOnEnter then parts := parts ++ [". If it's a double-faced card, you may transform it"]
  if let some host := mods.attachTo? then
    parts := parts ++ [s!"attached to {printObjRef ctx targets host anaphor0}"]
  if let some p := mods.attachToPlayer? then
    parts := parts ++ [s!"attached to {printPlayerRef ctx targets p anaphor0}"]
  if !mods.enterCounters.isEmpty then
    let ctrPhrases := mods.enterCounters.toList.map fun (k, v) =>
      if v == .binary .sub (.counterCount (some k) .this) (.const 1) then
        s!"one fewer {k.oracleName} counter"
      else match printCountInt v with
      | some n => k.countersPhrase n
      | none => s!"{printVal ctx v} {k.oracleName} counters"
    parts := parts ++ [s!"with {String.intercalate " and " ctrPhrases} on it"]
  for (pred, k, v) in mods.enterCountersIf do
    let cnt := match printCountInt v with | some n => k.countersPhrase n | none => s!"{printVal ctx v} {k.oracleName} counters"
    let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
    parts := parts ++ [s!"with {cnt} on it if it's {indefinite pS} {pS}"]
  if let some tm := mods.enterTypeMod? then
    parts := parts ++ [s!"as {printTypeSetMod tm}"]
  if let some cm := mods.enterColorMod? then
    let cols := cm.colors.toList.map Color.englishName
    let colS := if cols.isEmpty then "colorless" else String.intercalate " and " cols
    let addS := if cm.mode == .add || cm.mode == .addDedup then " in addition to its other colors" else ""
    parts := parts ++ [s!". It's {colS}{addS}"]
  if let some pt := mods.enterAsPredefined? then
    parts := parts ++ [s!"as a {pt.oracleNoun}"]
  if let some sl := mods.enterAsEnchant? then
    let dS := match sl.domain with
      | .object _ pred => toOracleStr pred { ctx with plural := false, capitalize := false }
      | _ => "permanent"
    parts := parts ++ [s!"with enchant {dS}"]
  if let some atk := mods.blocking? then
    parts := parts ++ [s!"blocking {printObjRef ctx targets atk anaphor0}"]
  if let some ht := mods.hauntTarget? then
    parts := parts ++ [s!"haunting {printObjRef ctx targets ht anaphor0}"]
  if !mods.enterKeywords.isEmpty then
    parts := parts ++ [s!"with {KeywordAbility.joinedAnd mods.enterKeywords}"]
  if !mods.enterKeywordsUntilEot.isEmpty then
    parts := parts ++ [s!" and it gains {KeywordAbility.joinedAnd mods.enterKeywordsUntilEot} until end of turn"]
  if mods.enterLoseAllAbilities then
    parts := parts ++ ["with no abilities"]
  if mods.exileUntilSourceLeaves then
    parts := parts ++ [s!"until {ctx.selfRef} leaves the battlefield"]
  if let some untilObj := mods.exileUntilLeaves? then
    parts := parts ++ [s!"until {printObjRef ctx targets untilObj anaphor0} leaves the battlefield"]
  if mods.exileUntilOpponentBecomesMonarch then
    parts := parts ++ ["until an opponent becomes the monarch"]
  if mods.grantSuspend then
    parts := parts ++ [". If it doesn't have suspend, it gains suspend"]
  if mods.becomesPlotted then
    parts := parts ++ [". It becomes plotted"]
  if mods.becomesForetold then
    parts := parts ++ [". It becomes foretold"]
  if mods.exileIfWouldLeaveBattlefield then
    parts := parts ++ [". If it would leave the battlefield, exile it instead of putting it anywhere else"]
  if mods.linkToSource then
    parts := parts ++ [s!"linked to {ctx.selfRef}"]
  if let some dr := mods.delayedReturn? then
    let drS := match dr with
      | .immediately tap u atk =>
        let tapAtk := if tap && atk then " tapped and attacking" else if tap then " tapped" else if atk then " attacking" else ""
        let xformS := if mods.enterTransformed then " transformed" else ""
        s!", then return it {printDestZone ctx targets (.battlefield u)}{tapAtk}{xformS}"
      | .atNextEndStep tap u tappedIf? enterCounters ifCtrl? enterCountersIf =>
        let ctrS :=
          if enterCounters.isEmpty then ""
          else
            let ctrPhrases := enterCounters.toList.map fun (k, v) =>
              match printCountInt v with
              | some n => k.countersPhrase n
              | none => s!"{printVal ctx v} {k.oracleName} counters"
            s!" with {String.intercalate " and " ctrPhrases} on it"
        let tifS := match tappedIf? with
          | some p =>
            let pS := toOracleStr p { ctx with plural := false, capitalize := false }
            s!". If {indefinite pS} {pS} enters this way, it enters tapped"
          | none => ""
        let ctrlS := match ifCtrl? with
          | some (k, v) =>
            let kS := match printCountInt v with
              | some n => k.countersPhrase n
              | none => s!"{printVal ctx v} {k.oracleName} counters"
            s!". If it entered under your control, put {kS} on {ctx.selfRef}"
          | none => ""
        let ecIfS :=
          if enterCountersIf.isEmpty then ""
          else
            let condPhrases := enterCountersIf.toList.map fun (p, k, v) =>
              let cnt := match printCountInt v with
                | some 1 => s!"an additional {k.oracleName} counter"
                | some n => s!"{englishNumber n} additional {k.oracleName} counters"
                | none => s!"{printVal ctx v} additional {k.oracleName} counters"
              let pS := toOracleStr p { ctx with plural := false, capitalize := false }
              s!"{cnt} on it if it's {indefinite pS} {pS}"
            s!". Each of them enters with {String.intercalate " and " condPhrases}"
        let xformS := if mods.enterTransformed then " transformed" else ""
        s!". Return it {printDestZone ctx targets (.battlefield u)}{if tap then " tapped" else ""}{xformS}{ctrS} at the beginning of the next end step{tifS}{ctrlS}{ecIfS}"
      | .atNextEndStepUnlessPays cs tap u =>
        s!". At the beginning of the next end step, you may pay {cs.toNotation}. If you don't, return it {printDestZone ctx targets (.battlefield u)}{if tap then " tapped" else ""}"
      | .returnThenExileAtEndStep tap u =>
        let xformS := if mods.enterTransformed then " transformed" else ""
        s!". Return it {printDestZone ctx targets (.battlefield u)}{if tap then " tapped" else ""}{xformS}, then exile it at the beginning of the next end step"
      | .returnIfThenExileAtEndStep cond tap u =>
        let xformS := if mods.enterTransformed then " transformed" else ""
        s!". If it is {toOracleStr cond { ctx with capitalize := false }}, return it {printDestZone ctx targets (.battlefield u)}{if tap then " tapped" else ""}{xformS}, then exile it at the beginning of the next end step"
      | .atOwnersNextDeclareAttackers tap atk unb =>
        let tapAtk := if tap && atk then " tapped and attacking" else if tap then " tapped" else if atk then " attacking" else ""
        let xformS := if mods.enterTransformed then " transformed" else ""
        let unbS := if unb then ". It can't be blocked this combat" else ""
        s!". Return it to the battlefield under its owner's control{tapAtk}{xformS} at the beginning of that player's next declare attackers step{unbS}"
      | .atNextUpkeep whose tap u =>
        let whoS :=
          match whose with
          | .player { relation := .you, pred := .any } => "your"
          | .player pf => s!"{toOracleStr pf { ctx with capitalize := false }}'s"
          | .controllerOf _ => "its controller's"
          | .enchantedPlayer => "enchanted player's"
        let xformS := if mods.enterTransformed then " transformed" else ""
        s!". Return it {printDestZone ctx targets (.battlefield u)}{if tap then " tapped" else ""}{xformS} at the beginning of {whoS} next upkeep"
      | .toZoneAtStep st dest =>
        let stS := match st with
          | .endOfCombat => "at end of combat"
          | .end => "at the beginning of the next end step"
          | _ => s!"at the beginning of the next {st.englishName}"
        s!". Return that creature {printDestZone ctx targets dest} {stS}"
    parts := parts ++ [drS]
  if let some gp := mods.grantPlayPerm? then
    parts := parts ++ [s!". {capitalizeAscii (printGrantPlayPerm ctx targets "those cards" gp anaphor0)}"]
  if mods.onlyEnchantCreatures then
    parts := parts ++ [". Only creatures can be enchanted this way"]
  if mods.shuffleAfter then
    parts := parts ++ [", then shuffle"]
  if mods.shuffleTransformed then
    parts := parts ++ ["into its owner's library transformed, then shuffle"]
  if parts.isEmpty then ""
  else
    let joined := parts.foldl (fun acc p =>
      if acc.isEmpty then p
      else if p.startsWith "." || p.startsWith "," then acc ++ p
      else acc ++ " " ++ p) ""
    if joined.startsWith "." || joined.startsWith "," then joined else s!" {joined}"

def printMoveChoice (ctx : PrintCtx) (targets : TargetSpec) (ch : MoveChoiceSpec) : String :=
  let chooserS := match ch.chooser with
    | .controller => ""
    | .owner => "its owner chooses "
    | .player w => s!"{printPlayerRef ctx targets w} chooses "
  let cntS :=
    if ch.filter?.isNone && ch.count == .exact (.const 1) then "one"
    else printExprCount ctx ch.count
  let filterS := match ch.filter? with
    | some p => s!" {toOracleStr p { ctx with capitalize := false }}"
    | none => ""
  let gcS := match ch.groupConstraint? with
    | some (.totalManaValueAtMost cap) => s!" with total mana value {printVal ctx cap} or less"
    | some (.totalPowerAtMost cap) => s!" with total power {printVal ctx cap} or less"
    | some .distinctControllers => " with different controllers"
    | some .distinctNames => " with different names"
    | some .distinctCardTypes => " of each card type"
    | some (.shareCharacteristic c) => s!" that share {printSharedCharacteristic c}"
    | some .sameOwner => " from a single graveyard"
    | some .sameController => " controlled by the same player"
    | some .distinctPowers => " with different powers"
    | some .distinctManaValues => " with different mana values"
    | some (.minCardTypes n) => s!" with {englishNumber n} or more card types among them"
    | some .sameToughness => " with equal toughness"
    | some .atLeastOneCombined => ""
    | none => ""
  let invS := if ch.invertSelection then " (move the rest)" else ""
  let randS := if ch.atRandom then " at random" else ""
  let randZoneS := if ch.randomOwnerZone then " from a random player's zone" else ""
  let revS := if ch.revealFirst then " (reveal first)" else ""
  let unlessS := match ch.unlessMatching? with
    | some p => s!" unless you discard {toOracleStr p { ctx with capitalize := false }}"
    | none => ""
  let extS := match ch.extremeMetric? with
    | some (true, m) => s!" with greatest {printObjectMetric m}"
    | some (false, m) => s!" with least {printObjectMetric m}"
    | none => ""
  let optS :=
    if !ch.onePerType.isEmpty then
      s!" one of each of {String.intercalate ", " (ch.onePerType.toList.map CardType.oracleWord)}"
    else if !ch.onePerManaValue.isEmpty then
      s!" up to one of each mana value {String.intercalate ", " (ch.onePerManaValue.toList.map toString)}"
    else ""
  s!"{chooserS}{cntS}{filterS}{optS}{gcS}{extS}{randS}{randZoneS}{revS}{invS}{unlessS}"

def printZoneSetPlace (ctx : PrintCtx) (targets : TargetSpec) (zs : ZoneSetSpec)
    (anaphor0 : Array Nat := #[]) : Option String :=
  if zs.zones == #[.battlefield] then none
  else if zs.zones == #[.stack] then some "the stack"
  else if zs.zones == #[.exile] then some "exile"
  else if zs.zones == #[.command] then some "the command zone"
  else if zs.zones == #[.outside] then some "outside the game"
  else
    let ownerPrefix : String :=
      match zs.owner with
      | .any => "a "
      | .matching { relation := .you, pred := .any } => "your "
      | .matching { relation := .opponent, pred := .any } => "an opponent's "
      | .matching pf => s!"{toOracleStr pf { ctx with capitalize := false }}'s "
      | .ofPlayer p => s!"{printPossessivePlayer ctx targets p anaphor0} "
    let zoneWords := zs.zones.toList.map ZoneKind.englishName
    some s!"{ownerPrefix}{String.intercalate " or " zoneWords}"

def printPutChoicePhrase (ctx : PrintCtx) (targets : TargetSpec) (objs : ObjectExpr)
    (ch : MoveChoiceSpec) (subj : String) (anaphor0 : Array Nat := #[]) : String :=
  let simpleCount : Bool :=
    match ch.count with
    | .exact (.const _) | .upTo (.const _) | .anyNumber => true
    | _ => false
  let simpleGc : Bool :=
    match ch.groupConstraint? with
    | none | some (.minCardTypes _) => true
    | _ => false
  let isSimple :=
    simpleCount && ch.chooser == .controller && ch.filter?.isNone && simpleGc &&
    !ch.invertSelection && !ch.randomOwnerZone && !ch.revealFirst && ch.onePerType.isEmpty &&
    ch.onePerManaValue.isEmpty &&
    ch.unlessMatching?.isNone && ch.extremeMetric?.isNone
  if isSimple then
    match objs with
    | .inZones zs pred =>
      let simpleOwner : Bool :=
        match zs.owner with
        | .any | .matching { relation := .you, pred := .any } | .ofPlayer .you => true
        | _ => false
      if simpleOwner then
        match printZoneSetPlace ctx targets zs anaphor0 with
        | some place =>
          let isSingle := ch.count == .exact (.const 1)
          let randS := if ch.atRandom then " at random" else ""
          let gcS := match ch.groupConstraint? with
            | some (.minCardTypes n) => s!" with {englishNumber n} or more card types among them"
            | _ => ""
          let cardPhrase :=
            if pred == .anyObject || pred == .isKind .card then
              if isSingle then "a card" else s!"{printExprCount ctx ch.count} cards"
            else
              let pS := toOracleStr pred { ctx with plural := !isSingle, capitalize := false }
              let hasCardWord :=
                pS.startsWith "card " || pS.startsWith "cards " ||
                pS.endsWith " card" || pS.endsWith " cards" ||
                pS.contains " card " || pS.contains " cards "
              let noun :=
                if hasCardWord then pS
                else if isSingle then s!"{pS} card"
                else s!"{pS} cards"
              if isSingle then s!"{indefinite noun} {noun}" else s!"{printExprCount ctx ch.count} {noun}"
          s!"{cardPhrase}{randS} from {place}{gcS}"
        | none => s!"{printMoveChoice ctx targets ch} from {subj}"
      else s!"{printMoveChoice ctx targets ch} from {subj}"
    | .craftedWith src =>
      if ch.count == .exact (.const 1) && !ch.atRandom && ch.groupConstraint?.isNone then
        let srcS := if src == .this then "it" else printObjRef { ctx with capitalize := false } targets src anaphor0
        s!"an exiled card used to craft {srcS}"
      else s!"{printMoveChoice ctx targets ch} from {subj}"
    | .filter (.craftedWith src) pred =>
      if ch.count == .exact (.const 1) && !ch.atRandom && ch.groupConstraint?.isNone then
        let srcS := if src == .this then "it" else printObjRef { ctx with capitalize := false } targets src anaphor0
        let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
        let noun := if pS.endsWith " card" then pS else s!"{pS} card"
        s!"an exiled {noun} used to craft {srcS}"
      else s!"{printMoveChoice ctx targets ch} from {subj}"
    | _ => s!"{printMoveChoice ctx targets ch} from {subj}"
  else if ch.chooser == .controller && ch.count == .exact (.const 1) &&
      ch.groupConstraint?.isNone && !ch.invertSelection && !ch.atRandom && !ch.revealFirst &&
      ch.onePerType.isEmpty && ch.onePerManaValue.isEmpty && ch.unlessMatching?.isNone && ch.extremeMetric?.isNone &&
      ((ch.filter?.isSome && match objs with | .stepObjects _ => true | _ => false) ||
       (ch.filter?.isNone && match objs with | .filter (.stepObjects _) _ => true | _ => false)) then
    let (baseSubj, fPred) :=
      match objs, ch.filter? with
      | .filter base p, none => (printObjRef ctx targets base anaphor0, p)
      | _, some p => (subj, p)
      | _, none => (subj, .anyObject)
    let pS := toOracleStr fPred { ctx with plural := false, capitalize := false }
    let noun := if pS.endsWith " card" then pS else s!"{pS} card"
    s!"{indefinite noun} {noun} from among {baseSubj}"
  else if !ch.onePerType.isEmpty && !ch.invertSelection && ch.chooser == .controller &&
      ch.filter?.isNone && ch.groupConstraint?.isNone && !ch.atRandom && !ch.revealFirst &&
      ch.unlessMatching?.isNone && ch.extremeMetric?.isNone &&
      ch.count == .upTo (.const (Int.ofNat ch.onePerType.size)) then
    match objs with
    | .inZones zs _ =>
      match printZoneSetPlace ctx targets zs anaphor0 with
      | some place =>
        let parts := ch.onePerType.toList.map fun ct => s!"{indefinite ct.oracleWord} {ct.oracleWord} card"
        s!"{String.intercalate " and/or " parts} from {place}"
      | none => s!"{printMoveChoice ctx targets ch} from {subj}"
    | _ => s!"{printMoveChoice ctx targets ch} from {subj}"
  else s!"{printMoveChoice ctx targets ch} from {subj}"

@[noinline] private def printRevealOppHand? (ctx : PrintCtx) (targets : TargetSpec)
    (objs : ObjectExpr) (ch : MoveChoiceSpec) (sfx : String) (actionSentence : String)
    (anaphor0 : Array Nat) : Option String :=
  if !ch.revealFirst then none
  else
    match objs with
    | .inZones zs pred =>
      if zs.zones == #[.hand] then
        match zs.owner with
        | .ofPlayer who =>
          if who != .you then
            let pS := toOracleStr pred { ctx with capitalize := false }
            let cardS :=
              if pred == .anyObject then "a card"
              else if pS.endsWith " card" then s!"{indefinite pS} {pS}"
              else s!"{indefinite pS} {pS} card"
            if ch.count == .upTo (.const 1) then
              some s!"{printPlayerRef ctx targets who anaphor0} reveals their hand. You may choose {cardS} from it. If you do, {actionSentence.toLower}{sfx}"
            else
              some s!"{printPlayerRef ctx targets who anaphor0} reveals their hand. You choose {cardS} from it. {actionSentence}{sfx}"
          else none
        | _ => none
      else none
    | _ => none

@[noinline] private def printMoveZoneExile (ctx : PrintCtx) (targets : TargetSpec)
    (objs : ObjectExpr) (mods : MoveMods) (subj sfx : String) (anaphor0 : Array Nat) : String :=
  if objs == .inZones .stack (.all #[.isKind .spell, .otherThan .this]) && mods.choice?.isNone then
    s!"exile all other spells{sfx}"
  else
  match objs, mods.choice? with
  | .filter inner (.inZone .graveyard), none =>
    let innerS := if inner == .triggerSubject then "that card" else printObjRef ctx targets inner anaphor0
    s!"exile {innerS} from a graveyard{sfx}"
  | .union xs, none =>
    if xs.size >= 2 && xs.all (fun | .inZones { zones := #[.battlefield], .. } _ => true | _ => false) then
      let parts := xs.toList.map fun
        | .inZones _ (.all #[.hasType .creature, .not (.shares .creatureType .convokedByThis)]) =>
          "all creatures except those that share a creature type with a creature that convoked this spell"
        | x => s!"all {printObjRef { ctx with plural := true, capitalize := false } targets x anaphor0}"
      let joined :=
        match parts with
        | [a, b] => s!"{a} and {b}"
        | xs =>
          match xs.reverse with
          | last :: revInit => s!"{String.intercalate ", " revInit.reverse}, and {last}"
          | [] => ""
      s!"exile {joined}{sfx}"
    else s!"exile {subj}{sfx}"
  | _, _ =>
  match mods.choice? with
  | some ch =>
    match printRevealOppHand? ctx targets objs ch sfx "Exile that card" anaphor0 with
    | some s => s
    | none =>
      if objs == .inZones .battlefield (.all #[.hasType .creature, .any #[.combatRole (.blockingObject .attachedHost), .combatRole (.blockedByObject .attachedHost)]]) &&
          ch.chooser == .controller && ch.count == .exact (.const 1) && !ch.atRandom && mods.linkToSource then
        "exile one of those creatures"
      else if objs == .inZones .battlefield (.all #[.otherThan .this, .hasType .artifact, .controlledBy .you]) &&
          ch.chooser == .controller && ch.count == .exact (.const 1) && !ch.atRandom &&
          mods.exileUntilSourceLeaves && mods.linkToSource then
        s!"exile another artifact you control until {ctx.selfRef} leaves the battlefield"
      else
      match ch.chooser, objs with
      | .player w, .inZones { zones := #[.battlefield], .. } pred =>
        let ctrlPred := ObjectPred.controlledBy { relation := .anyPlayer, pred := .matchesExpr w }
        let (hasCtrl, basePred) : Bool × ObjectPred :=
          match pred with
          | .all ps => (ps.contains ctrlPred, ObjectPred.andAll (ps.filter (· != ctrlPred)))
          | single => if single == ctrlPred then (true, .anyObject) else (false, single)
        if hasCtrl && ch.filter?.isNone && !ch.atRandom && !ch.invertSelection && ch.onePerType.isEmpty then
          let isPl := ch.count != .exact (.const 1)
          let baseS := toOracleStr basePred { ctx with plural := isPl, capitalize := false }
          let whoS := printPlayerRef ctx targets w anaphor0
          let verb := if w == .you then "exile" else "exiles"
          let cntS := if !isPl then indefinite baseS else printExprCount ctx ch.count
          let extS := match ch.extremeMetric? with
            | some (true, m) => s!" with the greatest {printObjectMetric m}"
            | some (false, m) => s!" with the least {printObjectMetric m}"
            | none => ""
          s!"{whoS} {verb} {cntS} {baseS} they control{extS}{sfx}"
        else s!"exile {printPutChoicePhrase ctx targets objs ch subj anaphor0}{sfx}"
      | .player w, .inZones { zones := #[z], owner := .ofPlayer w2 } pred =>
        if (z == .hand || z == .graveyard) && w == w2 && ch.filter?.isNone && !ch.atRandom && !ch.revealFirst && !ch.invertSelection && ch.onePerType.isEmpty then
          let whoS := printPlayerRef ctx targets w anaphor0
          let verb := if w == .you then "exile" else "exiles"
          let poss := if w == .you then "your" else "their"
          let zoneS := if z == .hand then "hand" else "graveyard"
          let cntS :=
            match ch.count with
            | .exact (.const n) =>
              if pred == ObjectPred.anyObject then cardPhrase n.toNat
              else if pred == ObjectPred.not (.hasType .land) then
                if n == 1 then "a nonland card" else s!"{englishNumber n.toNat} nonland cards"
              else
                let noun := toOracleStr pred { ctx with plural := n != 1, capitalize := false }
                let nounCard := if noun.endsWith " card" || noun.endsWith " cards" then noun else s!"{noun} {if n == 1 then "card" else "cards"}"
                if n == 1 then s!"{indefinite nounCard} {nounCard}" else s!"{englishNumber n.toNat} {nounCard}"
            | _ =>
              let cS := printExprCount ctx ch.count
              if pred == ObjectPred.anyObject then s!"{cS} cards"
              else if pred == ObjectPred.not (.hasType .land) then s!"{cS} nonland cards"
              else s!"{cS} {toOracleStr pred { ctx with plural := true, capitalize := false }} cards"
          s!"{whoS} {verb} {cntS} from {poss} {zoneS}{sfx}"
        else s!"exile {printPutChoicePhrase ctx targets objs ch subj anaphor0}{sfx}"
      | _, _ => s!"exile {printPutChoicePhrase ctx targets objs ch subj anaphor0}{sfx}"
  | none =>
    match objs with
    | .inZones zs .anyObject =>
      if zs == .yourHand || zs == .handOf .you then s!"exile your hand{sfx}"
      else if zs.zones == #[.hand] then
        match zs.owner with
        | .ofPlayer w => s!"{printPlayerRef ctx targets w anaphor0} exiles their hand{sfx}"
        | _ => s!"exile {subj}{sfx}"
      else s!"exile {subj}{sfx}"
    | _ => s!"exile {subj}{sfx}"

@[noinline] private def printMoveZoneReturn (ctx : PrintCtx) (targets : TargetSpec)
    (objs : ObjectExpr) (destOwner : DestOwnerSpec) (mods : MoveMods) (subj sfx : String)
    (anaphor0 : Array Nat := #[]) : String :=
  match destOwner with
  | .owner =>
    match mods.choice? with
    | some ch =>
      if objs == .triggerSubject && ch.chooser == .controller && ch.count == .exact (.const 1) && !ch.atRandom then
        s!"return one of those permanents to its owner's hand{sfx}"
      else
        s!"return {printMoveChoice ctx targets ch} from {subj} to its owner's hand{sfx}"
    | none => s!"return {subj} to its owner's hand{sfx}"
  | .controller =>
    let altDom? : Option (Condition × TargetDomain) :=
      targets.slots[0]?.bind (·.altDomainIf?)
    match objs, mods.choice?, altDom? with
    | .target 0, none, some (.castPred (.wasKicked .this), .object _ altPred) =>
      let altS := toOracleStr altPred { ctx with plural := true, capitalize := false }
      s!"choose {subj}. If this spell was kicked, instead choose any number of target {altS}. Return it to your hand{sfx}"
    | _, some ch, _ => s!"return {printPutChoicePhrase ctx targets objs ch subj anaphor0} to your hand{sfx}"
    | _, none, _ => s!"return {subj} to your hand{sfx}"
  | .player w =>
    match mods.choice?, objs with
    | some ch, .inZones zs pred =>
      if ch.chooser == .player w && ch.count == .exact (.const 1) && ch.filter?.isNone &&
          !ch.atRandom && !ch.invertSelection && ch.onePerType.isEmpty && zs.zones == #[.graveyard] &&
          zs.owner == .ofPlayer w then
        let whoS := printPlayerRef ctx targets w anaphor0
        let verb := if w == .you then "return" else "returns"
        let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
        let cardS := if pS == "card" || pS.endsWith " card" then pS else s!"{pS} card"
        s!"{whoS} {verb} {indefinite cardS} {cardS} from their graveyard to their hand{sfx}"
      else
        s!"return {printMoveChoice ctx targets ch} from {subj} to {printPossessivePlayer ctx targets w anaphor0} hand{sfx}"
    | some ch, _ =>
      s!"return {printMoveChoice ctx targets ch} from {subj} to {printPossessivePlayer ctx targets w anaphor0} hand{sfx}"
    | none, _ =>
      s!"return {subj} to {printPossessivePlayer ctx targets w anaphor0} hand{sfx}"

@[noinline] private def printMoveZoneSacrifice (ctx : PrintCtx) (targets : TargetSpec)
    (objs : ObjectExpr) (mods : MoveMods) (subj sfx : String) (anaphor0 : Array Nat) : String :=
  match mods.choice? with
  | some ch =>
    match ch.chooser with
    | .player w =>
      let whoS := printPlayerRef ctx targets w anaphor0
      if ch.invertSelection then
        let verbCh := if w == .you then "choose" else "chooses"
        let verbSac := if w == .you then "sacrifice" else "sacrifices"
        let isPl := ch.count != .exact (.const 1)
        let ctrlPred := ObjectPred.controlledBy { relation := .anyPlayer, pred := .matchesExpr w }
        let baseS :=
          match objs with
          | .inZones _ (.all ps) =>
            if ps.contains ctrlPred then
              let restP := ObjectPred.andAll (ps.filter (· != ctrlPred))
              s!"{toOracleStr restP { ctx with plural := isPl, capitalize := false }} they control"
            else subj
          | _ => subj
        s!"{whoS} {verbCh} {printExprCount ctx ch.count} {baseS}, then {verbSac} the rest{sfx}"
      else
        let verbS := if w == .you then "sacrifice" else "sacrifices"
        let halfSac? : Option String :=
          match ch.count, objs with
          | .exact (.binary op (.aggregate .count .one pool) (.const 2)), .inZones .battlefield (.all ps) =>
            let ctrlPred := ObjectPred.controlledBy { relation := .anyPlayer, pred := .matchesExpr w }
            if (op == ArithOp.divCeil || op == ArithOp.divFloor) && pool == objs && ps.contains ctrlPred then
              let restP := ObjectPred.andAll (ps.filter (· != ctrlPred))
              let predPl := if restP == .anyObject then "permanents" else toOracleStr restP { ctx with plural := true, capitalize := false }
              let dir := if op == ArithOp.divCeil then "up" else "down"
              some s!"{whoS} {verbS} half the {predPl} they control of their choice, rounded {dir}{sfx}"
            else none
          | _, _ => none
        if let some hs := halfSac? then hs
        else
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

@[noinline] private def printMoveZoneDiscard (ctx : PrintCtx) (targets : TargetSpec)
    (objs : ObjectExpr) (mods : MoveMods) (subj sfx : String) (anaphor0 : Array Nat) : String :=
  match mods.choice? with
  | some ch =>
    match printRevealOppHand? ctx targets objs ch sfx "That player discards that card" anaphor0 with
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
        | .exact (.binary .divCeil (.playerMetric .handSize _) (.const 2)), none =>
          "half the cards in their hand, rounded up"
        | .exact (.binary .divFloor (.playerMetric .handSize _) (.const 2)), none =>
          "half the cards in their hand, rounded down"
        | .exact v, none =>
          match printCountInt v with
          | some n => cardPhrase n
          | none => s!"{printVal ctx v} cards"
        | .anyNumber, some p =>
          let pS := toOracleStr p { ctx with capitalize := false }
          if pS.endsWith " card" then s!"any number of {pS}s"
          else s!"any number of {pS} cards"
        | _, some p =>
          let pS := toOracleStr p { ctx with capitalize := false }
          if pS.endsWith " card" then s!"{printExprCount ctx ch.count} {pS}"
          else s!"{printExprCount ctx ch.count} {pS} card"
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
    | .inZones zs .anyObject =>
      if zs == .handOf .you then s!"discard your hand{sfx}"
      else if zs.zones == #[.hand] then
        match zs.owner with
        | .ofPlayer w => s!"{printPlayerRef ctx targets w anaphor0} discards their hand{sfx}"
        | _ => s!"discard {subj}{sfx}"
      else s!"discard {subj}{sfx}"
    | _ => s!"discard {subj}{sfx}"

@[noinline] private def printMoveZonePut (ctx : PrintCtx) (targets : TargetSpec)
    (objs : ObjectExpr) (dest : DestZoneSpec) (mods : MoveMods) (subj sfx : String)
    (anaphor0 : Array Nat) : String :=
  match dest with
  | .battlefield under =>
    if mods.enterAsCloak then
      match objs, mods.choice? with
      | .topOfLibrary w (.const 1), none =>
        if w == .you then "cloak the top card of your library"
        else s!"cloak the top card of {printPlayerRef ctx targets w anaphor0}'s library"
      | .inZones zs .anyObject, some { chooser := .controller, count := .exact (.const 1), .. } =>
        if zs == .handOf .you then "cloak a card from your hand"
        else s!"cloak {subj}"
      | _, _ => s!"cloak {subj}"
    else if mods.enterAsManifest then
      match objs, mods.choice? with
      | .topOfLibrary w (.const 1), none =>
        if w == .you then "manifest the top card of your library"
        else if under == .controller then
          s!"you manifest the top card of {printPlayerRef ctx targets w anaphor0}'s library"
        else s!"{printPlayerRef ctx targets w anaphor0} manifests the top card of their library"
      | .inZones zs .anyObject, some { chooser := .controller, count := .exact (.const 1), .. } =>
        if zs == .handOf .you then "manifest a card from your hand"
        else s!"manifest {subj}"
      | _, _ => s!"manifest {subj}"
    else
      let destS := printDestZone ctx targets dest
      if h0 : 0 < targets.slots.size then
        match objs, mods.choice?, targets.slots[0].altDomainIf? with
        | .target 0, none, some (.castPred (.teamworkPaid .this), altDom) =>
          let altTargets : TargetSpec :=
            { targets with slots := targets.slots.set 0 { targets.slots[0] with domain := altDom, altDomainIf? := none } h0 }
          s!"choose {printSlotRef targets 0 "target card"}. If this spell was cast using teamwork, instead choose {printSlotRef altTargets 0 "target card"}. Return the chosen card {destS}{sfx}"
        | _, some ch, _ => s!"put {printPutChoicePhrase ctx targets objs ch subj anaphor0} {destS}{sfx}"
        | _, none, _ => s!"return {subj} {destS}{sfx}"
      else
        match mods.choice?, objs with
        | some { chooser := .controller, count := .exact (.const 1), atRandom := true, .. }, .linkedExile src =>
          s!"choose a card at random exiled with {printObjRef ctx targets src anaphor0} and put that card {destS}{sfx}"
        | some ch, .inZones zs pred =>
          if ch.onePerPlayer && !ch.invertSelection && zs == .anyGraveyard then
            let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
            let cardS := if pS.endsWith " card" then s!"{indefinite pS} {pS}" else s!"{indefinite pS} {pS} card"
            s!"for each player, choose {cardS} in that player's graveyard. Put those cards {destS}{sfx}"
          else
            s!"put {printPutChoicePhrase ctx targets objs ch subj anaphor0} {destS}{sfx}"
        | some ch, _ => s!"put {printPutChoicePhrase ctx targets objs ch subj anaphor0} {destS}{sfx}"
        | none, .filter .this (.inZone .graveyard) =>
          if under == .controller then
            s!"put {ctx.selfRef} onto the battlefield from your graveyard{sfx}"
          else s!"return {subj} {destS}{sfx}"
        | none, _ =>
          if mods.onlyEnchantCreatures && under == .controller then
            s!"return each Aura card from your graveyard to the battlefield{sfx}"
          else s!"return {subj} {destS}{sfx}"
  | .library whose pos opt copt =>
    let destS := printDestZone ctx targets (.library whose pos opt copt)
    match mods.choice?, objs with
    | some ch, _ => s!"put {printPutChoicePhrase ctx targets objs ch subj anaphor0} {destS}{sfx}"
    | none, .linkedExile src =>
      if whose == .owner && pos == .bottom && !opt && !copt then
        s!"the owner of each card exiled with {printObjRef ctx targets src anaphor0} puts that card on the bottom of their library{sfx}"
      else s!"put the cards exiled with {printObjRef ctx targets src anaphor0} {destS}{sfx}"
    | none, _ =>
      if copt then s!"put {subj} {destS}{sfx}"
      else if opt && pos == .top then s!"{subj}'s owner puts it on their choice of the top or bottom of their library{sfx}"
      else if opt then s!"{subj}'s owner puts it {destS}{sfx}"
      else s!"put {subj} {destS}{sfx}"
  | .hand _ | .graveyard =>
    let destS := printDestZone ctx targets dest
    match mods.choice?, objs with
    | some { chooser := .controller, count := .exact (.const 1), atRandom := true, .. }, .linkedExile src =>
      s!"choose a card at random exiled with {printObjRef ctx targets src anaphor0} and put that card {destS}{sfx}"
    | some { chooser := .controller, count := .exact (.const 1), atRandom := false, .. }, .linkedExile _ =>
      s!"put {subj} {destS}{sfx}"
    | some ch, _ => s!"put {printPutChoicePhrase ctx targets objs ch subj anaphor0} {destS}{sfx}"
    | none, .linkedExile src => s!"put the cards exiled with {printObjRef ctx targets src anaphor0} {destS}{sfx}"
    | none, _ => s!"put {subj} {destS}{sfx}"
  | .command =>
    s!"return {subj} to the command zone{sfx}"
  | _ => s!"move {subj} {printDestZone ctx targets dest}{sfx}"

private def formatAllInZones (ctx : PrintCtx) (targets : TargetSpec)
    (o : ObjectExpr) (anaphor0 : Array Nat) : String :=
  let pl := printObjRef { ctx with plural := true, capitalize := false } targets o anaphor0
  if pl.startsWith "all " || pl.startsWith "each " || pl.startsWith "every " ||
      pl.startsWith "your commander" then
    pl
  else
    s!"all {pl}"

private def printDestroySubject (ctx : PrintCtx) (targets : TargetSpec)
    (objs : ObjectExpr) (subj : String) (anaphor0 : Array Nat) : String :=
  match objs with
  | .inZones .. => formatAllInZones ctx targets objs anaphor0
  | .union xs =>
    if xs.size >= 2 && xs.all (fun | .inZones { zones := #[.battlefield], .. } _ => true | _ => false) then
      String.intercalate " and " (xs.toList.map (formatAllInZones ctx targets · anaphor0))
    else subj
  | .diff a@(.inZones ..) b =>
    s!"{formatAllInZones ctx targets a anaphor0} other than {printObjRef ctx targets b anaphor0}"
  | _ => subj

private def isPluralDestroySubject (targets : TargetSpec) (objs : ObjectExpr)
    (choice? : Option MoveChoiceSpec) : Bool :=
  match choice? with
  | some ch =>
    if ch.onePerPlayer && ch.invertSelection then true
    else
      match ch.count with
      | .exact (.const 1) | .upTo (.const 1) => false
      | _ => true
  | none =>
    match objs with
    | .inZones zones pred =>
      !(zones == .battlefield &&
        (pred == .all #[.isCommander, .ownedBy .you] ||
         pred == .all #[.isCommander, .controlledBy .you, .ownedBy .you]))
    | .union xs => xs.size >= 2
    | .diff (.inZones ..) _ => true
    | .stepObjects _ => true
    | .allTargets =>
      targets.slots.size >= 2 ||
      targets.slots.any fun sl =>
        match sl.count with
        | .exact 1 | .upTo 1 => false
        | _ => true
    | _ => false

def printMoveZone (ctx : PrintCtx) (targets : TargetSpec)
    (objs : ObjectExpr) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods)
    (anaphor0 : Array Nat := #[]) : String :=
  let subj := printObjRef ctx targets objs anaphor0
  let seenObj := mergeSlots anaphor0 (objMentionedSlots objs)
  let pluralSubj := verb == .destroy && dest == .graveyard && isPluralDestroySubject targets objs mods.choice?
  let sfx := printMoveSuffix ctx targets mods seenObj (pluralSubject := pluralSubj)
  let base :=
    match verb, dest with
    | .destroy, .graveyard =>
      match mods.choice? with
      | some ch =>
        if ch.onePerPlayer && ch.invertSelection then
          let pS := match ch.filter? with
            | some fp => toOracleStr fp { ctx with plural := false, capitalize := false }
            | none => "creature"
          let noun :=
            if pS.startsWith "with " then s!"creature {pS}"
            else if pS.startsWith "permanent " then s!"creature {(pS.drop 10).copy}"
            else pS
          let allSubj := formatAllInZones ctx targets objs anaphor0
          s!"for each player, choose {indefinite noun} {noun} that player controls. Then destroy {allSubj} except creatures chosen this way{sfx}"
        else s!"destroy {printMoveChoice ctx targets ch} among {subj}{sfx}"
      | none => s!"destroy {printDestroySubject ctx targets objs subj anaphor0}{sfx}"
    | .exile, .exile => printMoveZoneExile ctx targets objs mods subj sfx anaphor0
    | .returnToHand, .hand destOwner => printMoveZoneReturn ctx targets objs destOwner mods subj sfx anaphor0
    | .sacrifice, .graveyard => printMoveZoneSacrifice ctx targets objs mods subj sfx anaphor0
    | .discard, .graveyard => printMoveZoneDiscard ctx targets objs mods subj sfx anaphor0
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
    | .put, _ => printMoveZonePut ctx targets objs dest mods subj sfx anaphor0
    | .shuffleIntoLibrary, _ =>
      match objs with
      | .filter .this (.inZone .graveyard) =>
        s!"shuffle {ctx.selfRef} into its owner's library from its owner's graveyard{sfx}"
      | .inZones { zones := #[.hand], owner := .ofPlayer w } .anyObject =>
        s!"{printPlayerRef ctx targets w anaphor0} shuffles their hand into their library{sfx}"
      | .inZones { zones := #[.graveyard], owner := .ofPlayer w } .anyObject =>
        s!"{printPlayerRef ctx targets w anaphor0} shuffles their graveyard into their library{sfx}"
      | _ =>
        let playerSlot? : Option String :=
          match objs with
          | .target (i + 1) =>
            if !anaphor0.contains i then
              match (targets.slots[i]? : Option TargetSlot) with
              | some si =>
                match si.domain with
                | .player _ => some (printSlotRef targets i "target player")
                | _ => none
              | none => none
            else none
          | _ => none
        match playerSlot? with
        | some p0 => s!"{p0} shuffles {subj} into their library{sfx}"
        | none => s!"shuffle {subj} into its owner's library{sfx}"
    | _, _ => s!"move {subj} {printDestZone ctx targets dest}{sfx}"
  applyCap ctx base

def printEnterMods (ctx : PrintCtx) (targets : TargetSpec) (mods : EnterMods)
    (anaphor0 : Array Nat := #[]) : String := Id.run do
  let mut parts : List String := []
  match mods.attacking, mods.attackingPlayer? with
  | _, some pe =>
    if mods.attackingPlayerOnly then
      parts := parts ++ [s!"attacking {printPlayerRef ctx targets pe anaphor0}"]
    else
      parts := parts ++ [s!"attacking {printPlayerRef ctx targets pe anaphor0} or a planeswalker they control"]
  | true, none => parts := parts ++ ["attacking"]
  | false, none => pure ()
  if let some atk := mods.blocking? then
    parts := parts ++ [s!"that's blocking {printObjRef ctx targets atk anaphor0}"]
  if let some pe := mods.mustAttackPlayer? then
    parts := parts ++ [s!"that attack {printPlayerRef ctx targets pe anaphor0} this turn if able"]
  if let some lo := mods.linkObjects? then
    parts := parts ++ [s!"(linked to {printObjRef ctx targets lo anaphor0})"]
  if mods.linkCreatedToSource then
    parts := parts ++ [s!"(linked to {ctx.selfRef})"]
  if mods.goaded then parts := parts ++ ["goaded"]
  if let some host := mods.attachTo? then
    parts := parts ++ [s!"attached to {printObjRef ctx targets host anaphor0}"]
  if let some p := mods.attachToPlayer? then
    parts := parts ++ [s!"attached to {printPlayerRef ctx targets p anaphor0}"]
  if mods.goadIndefinitely then
    parts := parts ++ [". The token is goaded for the rest of the game"]
  for (k, v) in mods.counters do
    let cnt := match printCountInt v with | some n => k.countersPhrase n | none => s!"{printVal ctx v} {k.oracleName} counters"
    parts := parts ++ [s!"with {cnt} on it"]
  if !mods.grantKeywordsUntilEot.isEmpty then
    parts := parts ++ [s!"with {KeywordAbility.joinedAnd mods.grantKeywordsUntilEot} until end of turn"]
  if !mods.grantKeywordsIndefinite.isEmpty then
    parts := parts ++ [s!". That token gains {KeywordAbility.joinedAnd mods.grantKeywordsIndefinite}"]
  if mods.attacksThisCombatIfAble then
    parts := parts ++ [". That token attacks this combat if able"]
  if mods.chooseName then
    parts := parts ++ ["and name it"]
  if let some da := mods.delayedAction? then
    let daS := match da with
      | .sacrificeAtEndStep => ". Sacrifice them at the beginning of the next end step"
      | .sacrificeAtYourEndStep => ". Sacrifice them at the beginning of your end step"
      | .sacrificeAtNextUpkeep => ". Sacrifice them at the beginning of the next upkeep"
      | .destroyAtEndStep => ". Destroy them at the beginning of the next end step"
      | .exileAtEndStep => ". Exile them at the beginning of the next end step"
      | .exileAtEndOfCombat => ". Exile them at end of combat"
      | .sacrificeAtEndOfCombat => ". Sacrifice them at end of combat"
      | .sacrificeAtEndStepUnless c =>
        s!". Sacrifice them at the beginning of the next end step unless {toOracleStr c { ctx with capitalize := false }}"
      | .exileAtEndStepUnless c =>
        s!". Exile them at the beginning of the next end step unless {toOracleStr c { ctx with capitalize := false }}"
      | .exileWhenSourceLeaves =>
        s!". Exile those tokens when {ctx.selfRef} leaves the battlefield"
    parts := parts ++ [daS]
  if parts.isEmpty then ""
  else
    let joined := parts.foldl (fun acc p =>
      if acc.isEmpty then p
      else if p.startsWith "." then acc ++ p
      else acc ++ " " ++ p) ""
    if joined.startsWith "." then joined else s!" {joined}"

def printInspectLibrary (ctx : PrintCtx) (targets : TargetSpec) (spec : InspectLibrarySpec) : String :=
  match spec.source, spec.action, spec.rest with
  | .topCards .you (.binary .add .chosenX (.const 1)) true,
    .takeMatching (.hasType .creature) (.upTo (.const 1)) (.hand .controller) m1 false false
      (some (.hasType .land, .upTo (.const 1), .hand .controller, m2))
      none (some .atLeastOneCombined) none
      (some (.cmp .ge .chosenX (.const 5), .battlefield .controller, m3)) false,
    .bottomRandom =>
    if m1 == {} && m2 == {} && m3 == {} then
      applyCap ctx "reveal the top X plus one cards of your library. Choose a creature card and/or a land card from among them. Put those cards into your hand and the rest on the bottom of your library in a random order. If X is 5 or more, instead put the chosen cards onto the battlefield or into your hand and the rest on the bottom of your library in a random order"
    else
      applyCap ctx "reveal the top X plus one cards of your library"
  | .topCards .you cnt false,
    .splitIntoPiles (.target i) .you 2 d1 d2 true,
    .graveyard =>
    let splitterS := printPlayerRef ctx targets (.target i)
    let cntS := match printCountInt cnt with
      | some 1 => "the top card"
      | some n => s!"the top {englishNumber n} cards"
      | none => s!"the top {printVal ctx cnt} cards"
    let d2S :=
      if d2 == .graveyard && d1 == .hand .controller then "into your graveyard"
      else printDestZone ctx targets d2
    applyCap ctx s!"{splitterS} looks at {cntS} of your library and separates them into a face-down pile and a face-up pile. Put one pile {printDestZone ctx targets d1} and the other {d2S}"
  | .revealUntil w (.not (.hasType .land)) (.const 1) true,
    .moveAll .exile { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true, castNow := true, .. }, .. } .anyObject,
    .leaveInPlace =>
    if w != .you then
      "they exile cards from the top of their library until they exile a nonland card, then you may cast that card without paying its mana cost"
    else
      "exile cards from the top of your library until you exile a nonland card. You may cast that card without paying its mana cost"
  | _, _, _ =>
  let srcS :=
    match spec.source with
    | .topCards w cnt rev =>
      let verb := if rev then "reveal" else "look at"
      match printCountInt cnt with
      | some 1 => s!"{verb} the top card of {printPossessivePlayer ctx targets w} library"
      | some n => s!"{verb} the top {englishNumber n} cards of {printPossessivePlayer ctx targets w} library"
      | none =>
        if cnt == .chosenX then
          s!"{verb} the top X cards of {printPossessivePlayer ctx targets w} library"
        else
          s!"{verb} the top X cards of {printPossessivePlayer ctx targets w} library, where X is {printVal ctx cnt}"
    | .revealUntil w pred cnt ex =>
      let verb := if ex then "exile" else "reveal"
      let cntS :=
        match pred, printCountInt cnt with
        | .matchesChosenLandOrNonland _, some 1 =>
          "a card of the chosen kind"
        | .all #[.hasType .creature, .shares .creatureType (.stepObjects _)], some 1 =>
          "a creature card that shares a creature type with the sacrificed creature"
        | .any ps, some 1 =>
          if ps.size >= 3 && ps.any (fun | .hasKeyword _ => true | .all qs => qs.any (fun | .hasKeyword _ => true | _ => false) | _ => false) then
            let fmtBranch (p : ObjectPred) : String :=
              let pCore := match p with
                | .all qs => ObjectPred.andAll (qs.filter (· != ObjectPred.isKind .card))
                | other => other
              match pCore with
              | .hasSubtype (.literal s) => s!"{indefinite s.englishName} {s.englishName} card"
              | .hasType t => s!"{indefinite t.oracleWord} {t.oracleWord} card"
              | .hasKeyword k => s!"a card with {k.oracleName}"
              | other =>
                let rawS := (toOracleStr (ObjectFilter.mk .exile other) { ctx with capitalize := false }).replace " in exile" "" |>.trimAscii.copy
                let s := if rawS.endsWith " card" then rawS else s!"{rawS} card"
                s!"{indefinite s} {s}"
            let parts := ps.toList.map fmtBranch
            match parts.reverse with
            | last :: revInit => s!"{String.intercalate ", " revInit.reverse}, or {last}"
            | [] => "a card"
          else
            let rawP := toOracleStr (ObjectFilter.mk .exile pred) { ctx with capitalize := false }
            let rawP := (rawP.replace " in exile" "").trimAscii.copy
            let pS := if rawP.endsWith " card" then (rawP.dropEnd 5).copy else rawP
            s!"{indefinite pS} {pS} card"
        | _, _ =>
          let rawP := toOracleStr (ObjectFilter.mk .exile pred) { ctx with capitalize := false }
          let rawP := (rawP.replace " in exile" "").trimAscii.copy
          let pS := if rawP.endsWith " card" then (rawP.dropEnd 5).copy else rawP
          match printCountInt cnt with
          | some 1 =>
            s!"{indefinite pS} {pS} card"
          | some n => s!"{englishNumber n} {pS} cards"
          | none => s!"X {pS} cards, where X is {printVal ctx cnt}"
      if w == .eachPlayer then
        let v3 := if ex then "exiles" else "reveals"
        s!"each player {v3} cards from the top of their library until they {verb} {cntS}"
      else
        s!"{verb} cards from the top of {printPossessivePlayer ctx targets w} library until you {verb} {cntS}"
    | .exileUntilTotalMv w minMv =>
      s!"exile cards from the top of {printPossessivePlayer ctx targets w} library until you exile cards with total mana value {printVal ctx minMv} or greater"
    | .millCards w cnt =>
      let cntS := match printCountInt cnt with | some n => cardPhrase n | none => s!"{printVal ctx cnt} cards"
      match w with
      | .you => s!"mill {cntS}"
      | _ => s!"{printPlayerRef ctx targets w} mills {cntS}"
    | .allButBottom w keepCount =>
      let bottomS := if keepCount == 1 then "the bottom card" else s!"the bottom {englishNumber keepCount} cards"
      let faceDownS :=
        match spec.action with
        | .moveAll .exile mods _ => if mods.enterFaceDown then " face down" else ""
        | _ => ""
      let isSimpleExile :=
        (match spec.action with | .moveAll .exile _ .anyObject => true | _ => false) && spec.rest == .leaveInPlace
      if isSimpleExile then
        if w == .eachPlayer then s!"each player exiles all but {bottomS} of their library{faceDownS}"
        else s!"exile all but {bottomS} of {printPossessivePlayer ctx targets w} library{faceDownS}"
      else
        s!"exile all cards from {printPossessivePlayer ctx targets w} library except {bottomS}"
    | .exileAsManyAsYouChoose w =>
      if w == .you then "as many times as you choose, you may exile the top card of your library"
      else s!"as many times as {printPlayerRef ctx targets w} chooses, they may exile the top card of {printPossessivePlayer ctx targets w} library"
    | .outsideTheGame _ n =>
      let base := s!"choose {englishNumber n} card(s) from outside the game"
      if spec.chooser == .you then base
      else
        let chS :=
          if spec.chooser == .opponents then "An opponent"
          else capitalizeAscii (printPlayerRef ctx targets spec.chooser)
        s!"{base}. {chS} chooses one of them"
    | .revealSideboardRandomUntil w pred =>
      let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
      if w == .you then
        s!"reveal cards from outside the game at random until you reveal {indefinite pS} {pS} card"
      else
        s!"{printPlayerRef ctx targets w} reveals cards from their sideboard at random until they reveal {indefinite pS} {pS} card"
  let srcS :=
    match spec.action with
    | .faceDownFaceUpPiles .. => ""
    | _ => srcS
  let actS :=
    match spec.action with
    | .takeMatching pred cnt dest mods rev rand sec? split? gc? attachEq? altDest? splitOpt =>
      let revS := if rev then "reveal it and " else ""
      let randS := if rand then " at random" else ""
      let sfx := printMoveSuffix ctx targets mods
      let renderTakeWhat (p : ObjectPred) (c : ExprCountRange) : String :=
        if p == .all #[] || p == .isKind .card then
          s!"{printExprCount ctx c} card(s)"
        else if p == .any #[.hasType .land, .isKind .hasXInManaCost] then
          s!"{printExprCount ctx c} land card or card with \{X} in its mana cost"
        else if let .not (.hasType t) := p then
          s!"{printExprCount ctx c} non{t.oracleWord} card(s)"
        else if let .any ps := p then
          let hasCompound := ps.any fun | .all _ => true | _ => false
          if hasCompound && ps.size >= 2 then
            let branchStrs := ps.toList.map fun sub =>
              let rawP := toOracleStr sub { ctx with capitalize := false }
              if rawP.endsWith " card" || rawP.contains " card " then rawP else s!"{rawP} card"
            let joined :=
              match branchStrs with
              | [] => ""
              | [a] => a
              | first :: rest =>
                String.intercalate " or " (first :: rest.map fun s => s!"{indefinite s} {s}")
            s!"{printExprCount ctx c} {joined}"
          else
            let rawP := toOracleStr p { ctx with capitalize := false }
            let pS := if rawP.endsWith " card" then (rawP.dropEnd 5).copy else rawP
            if pS.contains " permanent card" || pS.contains " card " then
              s!"{printExprCount ctx c} {pS}"
            else
              s!"{printExprCount ctx c} {pS} card(s)"
        else
          let rawP := toOracleStr p { ctx with capitalize := false }
          let pS := if rawP.endsWith " card" then (rawP.dropEnd 5).copy else rawP
          if pS.contains " permanent card" || pS.contains " card " then
            s!"{printExprCount ctx c} {pS}"
          else
            s!"{printExprCount ctx c} {pS} card(s)"
      let gcS := match gc? with
        | some (.totalManaValueAtMost cap) => s!" with total mana value {printVal ctx cap} or less"
        | some (.totalPowerAtMost cap) => s!" with total power {printVal ctx cap} or less"
        | some .distinctControllers => " with different controllers"
        | some .distinctNames => " with different names"
        | some .distinctCardTypes => " of each card type"
        | some (.shareCharacteristic c) => s!" that share {printSharedCharacteristic c}"
        | some .sameOwner => " from a single graveyard"
        | some .sameController => " controlled by the same player"
        | some .distinctPowers => " with different powers"
        | some .distinctManaValues => " with different mana values"
        | some (.minCardTypes n) => s!" with {englishNumber n} or more card types among them"
        | some .sameToughness => " with equal toughness"
        | some .atLeastOneCombined => ""
        | none => ""
      let attachEqS := match attachEq? with
        | some ap =>
          let apS := toOracleStr ap { ctx with plural := false, capitalize := false }
          s!". If an Equipment is put onto the battlefield this way, you may attach it to {indefinite apS} {apS}"
        | none => ""
      let whatS := renderTakeWhat pred cnt
      let firstS :=
        match altDest? with
        | some (ac, ad, am) =>
          let condS := toOracleStr ac { ctx with capitalize := false }
          let altDestS := s!"{printDestZone ctx targets ad}{printMoveSuffix ctx targets am}"
          let mainDestS := s!"{printDestZone ctx targets dest}{sfx}"
          s!"you may reveal {whatS}{gcS} from among them. You may put it {altDestS} if {condS}. If you don't put it {altDestS}, put it {mainDestS}{attachEqS}"
        | none =>
          match split? with
          | none =>
            let sourceWho? : Option PlayerExpr :=
              match spec.source with
              | .topCards w .. | .revealUntil w .. | .exileUntilTotalMv w .. | .millCards w .. | .allButBottom w .. => some w
              | _ => none
            if mods.enterAsCloak && dest == .battlefield .controller && !rev && !rand && pred == .anyObject && gc?.isNone && attachEq?.isNone then
              s!"cloak {printExprCount ctx cnt} of them"
            else if spec.chooser != .you && sourceWho? != some spec.chooser && !rev && !rand && gc?.isNone && attachEq?.isNone &&
                (match spec.source with | .outsideTheGame .. => false | _ => true) then
              let chS :=
                if spec.chooser == .opponents then "An opponent"
                else capitalizeAscii (printPlayerRef ctx targets spec.chooser)
              let pickWhat :=
                if cnt == .exact (.const 1) then
                  let rawP := toOracleStr pred { ctx with plural := false, capitalize := false }
                  let pS := if rawP.endsWith " card" then rawP else s!"{rawP} card"
                  s!"{indefinite pS} {pS}"
                else whatS
              s!"{chS} chooses {pickWhat} from among them. Put that card {printDestZone ctx targets dest}{sfx}"
            else
              s!"{revS}put {whatS}{gcS} from among them{randS} {printDestZone ctx targets dest}{sfx}{attachEqS}"
          | some (sp, sd, sm) =>
            if splitOpt then
              let spS := toOracleStr sp { ctx with capitalize := false }
              let condPhrase :=
                if spS.startsWith "with " then s!"has {(spS.drop 5).copy}"
                else if spS.startsWith "permanent with " then s!"has {(spS.drop 15).copy}"
                else s!"is {indefinite spS} {spS}"
              let sdS := s!"{printDestZone ctx targets sd}{printMoveSuffix ctx targets sm}"
              s!"you may reveal {whatS}{gcS} from among them. If that card {condPhrase}, you may put it {sdS}. If you didn't put the revealed card onto the battlefield this way, put it {printDestZone ctx targets dest}{sfx}{attachEqS}"
            else
              let spS := toOracleStr sp { ctx with capitalize := false }
              s!"reveal {whatS}{gcS} from among them, put all {spS} cards revealed this way {printDestZone ctx targets sd}{printMoveSuffix ctx targets sm} and the rest {printDestZone ctx targets dest}{sfx}{attachEqS}"
      match sec?, altDest? with
      | some (p2, c2, d2, m2), some (ac, ad, am) =>
        if d2 == dest && m2 == mods && cnt == .upTo (.const 1) && c2 == .upTo (.const 1) && !rev && !rand && gc?.isNone && attachEq?.isNone then
          let p1S := toOracleStr pred { ctx with plural := false, capitalize := false }
          let p2S := toOracleStr p2 { ctx with plural := false, capitalize := false }
          let condS := toOracleStr ac { ctx with capitalize := false }
          let mainDestS := s!"{printDestZone ctx targets dest}{sfx}"
          let altDestS := s!"{printDestZone ctx targets ad}{printMoveSuffix ctx targets am}"
          s!"choose {indefinite p1S} {p1S} card and/or {indefinite p2S} {p2S} card from among them. Put those cards {mainDestS}. If {condS}, instead put the chosen cards {altDestS} or {mainDestS}"
        else
          let what2 := renderTakeWhat p2 c2
          s!"{firstS}. You may put {what2} from among them {printDestZone ctx targets d2}{printMoveSuffix ctx targets m2}"
      | some (p2, c2, d2, m2), none =>
        let what2 := renderTakeWhat p2 c2
        s!"{firstS}. You may put {what2} from among them {printDestZone ctx targets d2}{printMoveSuffix ctx targets m2}"
      | none, _ => firstS
    | .sequentialPicks picks byOpp =>
      if !byOpp.isEmpty && byOpp.any id then
        Id.run do
          let mut strs : List String := []
          let mut oppChosen := false
          for i in [0:picks.size] do
            if hi : i < picks.size then
              let (dest, mods) := picks[i]
              let isOpp := byOpp[i]?.getD false
              let actS :=
                match dest with
                | .exile => s!"exile one of them{printMoveSuffix ctx targets mods}"
                | _ => s!"put one of them {printDestZone ctx targets dest}{printMoveSuffix ctx targets mods}"
              if isOpp then
                if !oppChosen then
                  oppChosen := true
                  strs := strs ++ ["Then choose an opponent", s!"They {actS}"]
                else
                  strs := strs ++ [s!"Then they {actS}"]
              else
                if i == 0 then strs := strs ++ [actS]
                else strs := strs ++ [s!"Then you {actS}"]
          return String.intercalate ". " strs
      else
      let pickStrs := picks.toList.map fun (dest, mods) =>
        match dest with
        | .exile => s!"exile one of them{printMoveSuffix ctx targets mods}"
        | _ => s!"put one of them {printDestZone ctx targets dest}{printMoveSuffix ctx targets mods}"
      match pickStrs with
      | [] => ""
      | [a] => a
      | [a, b] => s!"{a}, and {b}"
      | x :: xs =>
        let all := x :: xs
        s!"{String.intercalate ", " all.dropLast}, and {all.getLast (List.cons_ne_nil _ _)}"
    | .splitIntoPiles _ ch n d1 d2 faceDownAndFaceUp =>
      let pilesS :=
        if faceDownAndFaceUp then
          "a face-down pile and a face-up pile"
        else s!"{englishNumber n} piles"
      let chS :=
        if ch == .opponents then "An opponent"
        else capitalizeAscii (printPlayerRef ctx targets ch)
      let d2S :=
        if d2 == .graveyard && d1 == .hand .controller then "into your graveyard"
        else printDestZone ctx targets d2
      s!"separate them into {pilesS}. {chS} chooses one of the piles. Put that pile {printDestZone ctx targets d1} and the other {d2S}"
    | .faceDownFaceUpPiles countEach ch chosenDest otherCastPerm otherRestDest =>
      let chS :=
        if ch == .opponents then "An opponent"
        else capitalizeAscii (printPlayerRef ctx targets ch)
      let cntS := match printCountInt countEach with | some n => englishNumber n | none => printVal ctx countEach
      s!"exile the top {cntS} cards of your library in a face-down pile, then exile the top {cntS} cards of your library in a face-up pile. {chS} chooses one of those piles. Put that pile {printDestZone ctx targets chosenDest}. Look at the cards in the other pile. {capitalizeAscii (printGrantPlayPerm ctx targets "them" otherCastPerm)}. Put the rest {printDestZone ctx targets otherRestDest}"
    | .excludeOneThenCast ch castPerm =>
      let chS :=
        if ch == .opponents then "An opponent"
        else capitalizeAscii (printPlayerRef ctx targets ch)
      s!"{chS} chooses a card exiled this way. {capitalizeAscii (printGrantPlayPerm ctx targets "the other cards exiled this way" castPerm)}"
    | .exileOnePerControlledColor castPerm =>
      s!"for each of those colors, you may exile a card of that color from among the revealed cards. {capitalizeAscii (printGrantPlayPerm ctx targets "the exiled cards" castPerm)}"
    | .takeOnePerCardType dest none =>
      s!"for each card type, you may put a card of that type from among the revealed cards {printDestZone ctx targets dest}"
    | .takeOnePerCardType dest (some ofObjs) =>
      let ofS := printObjRef { ctx with plural := true, capitalize := false } targets ofObjs
      s!"for each card type among {ofS}, you may put a card of that type from among the revealed cards {printDestZone ctx targets dest}"
    | .takeOnePerExactColorPair dest =>
      s!"for each color pair, choose a card that's exactly those colors from among them. Put the chosen cards {printDestZone ctx targets dest}"
    | .distributeEachOpponent dest mods =>
      s!"put one of those cards {printDestZone ctx targets dest} for each opponent{printMoveSuffix ctx targets mods}"
    | .moveAll dest mods filter =>
      match spec.source, dest with
      | .allButBottom _ _, .exile =>
        if spec.rest == .leaveInPlace && (mods == {} || mods == { enterFaceDown := true }) && filter == .anyObject then ""
        else s!"put all of them {printDestZone ctx targets dest}{printMoveSuffix ctx targets mods}"
      | .exileUntilTotalMv _ _, .exile =>
        if spec.rest == .leaveInPlace && filter == .anyObject then
          let sfx := printMoveSuffix ctx targets mods
          if sfx.startsWith ". " then (sfx.drop 2).copy else sfx
        else s!"put all of them {printDestZone ctx targets dest}{printMoveSuffix ctx targets mods}"
      | .revealUntil _ _ _ _, .exile =>
        if filter == .anyObject && mods.grantPlayPerm?.isSome then
          let sfx := printMoveSuffix ctx targets mods
          if sfx.startsWith ". " then (sfx.drop 2).copy else sfx
        else if filter == .anyObject then
          s!"put all of them {printDestZone ctx targets dest}{printMoveSuffix ctx targets mods}"
        else
          let rawP := toOracleStr filter { ctx with capitalize := false }
          let pS :=
            if rawP.endsWith " card" then s!"{rawP}s"
            else match rawP.splitOn " with " with
              | [lhs, rhs] =>
                let lhsS := if lhs.endsWith " card" then s!"{lhs}s" else s!"{lhs} cards"
                s!"{lhsS} with {rhs}"
              | _ => s!"{rawP} cards"
          s!"put all {pS} revealed this way {printDestZone ctx targets dest}{printMoveSuffix ctx targets mods}"
      | _, _ =>
        if filter == .anyObject then
          s!"put all of them {printDestZone ctx targets dest}{printMoveSuffix ctx targets mods}"
        else if (match filter with | .matchesChosenLandOrNonland _ => true | _ => false) then
          s!"put that card {printDestZone ctx targets dest}{printMoveSuffix ctx targets mods}"
        else
          let rawP := toOracleStr filter { ctx with capitalize := false }
          let pS :=
            if rawP.endsWith " card" then s!"{rawP}s"
            else match rawP.splitOn " with " with
              | [lhs, rhs] =>
                let lhsS := if lhs.endsWith " card" then s!"{lhs}s" else s!"{lhs} cards"
                s!"{lhsS} with {rhs}"
              | _ => s!"{rawP} cards"
          s!"put all {pS} revealed this way {printDestZone ctx targets dest}{printMoveSuffix ctx targets mods}"
    | .none => ""
  let restS :=
    match spec.rest with
    | .leaveInPlace => ""
    | .topAnyOrder => "put them back in any order"
    | .bottomRandom => "put the rest on the bottom of your library in a random order"
    | .bottomAnyOrder => "put the rest on the bottom of your library in any order"
    | .hand => "put the rest into your hand"
    | .graveyard => "put the rest into your graveyard"
    | .optionalGraveyard => "if you don't put the card into your hand, you may put it into your graveyard"
    | .optionalBottom => "if you don't put the card onto the battlefield, you may put it on the bottom of your library"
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

def printSearchLibrary (ctx : PrintCtx) (targets : TargetSpec) (spec : SearchLibrarySpec)
    (anaphor0 : Array Nat := #[]) : String :=
  -- `Surgical Extraction`: `"Choose target card in a graveyard other than a basic land card. Search its owner's graveyard, hand, and library for any number of cards with the same name as that card and exile them. Then that player shuffles."`
  let surgical? : Option String :=
    match spec.searcher, spec.zones, spec.filter, spec.count, spec.dest, spec.shuffle with
    | .you, { zones := #[.graveyard, .hand, .library], owner := .ofPlayer (.ownerOf (.target i)) },
      .shares .name (.target j), .anyNumber, .exile, true =>
      if i == j && !spec.reveal && spec.mods == {} && !anaphor0.contains i &&
          targets.slots[i]?.any (fun s =>
            s.domain == .object { zones := #[.graveyard], owner := .any }
              (.all #[.isKind .card, .not (.all #[.hasSupertype .basic, .hasType .land])])) then
        some (applyCap ctx "choose target card in a graveyard other than a basic land card. Search its owner's graveyard, hand, and library for any number of cards with the same name as that card and exile them. Then that player shuffles")
      else none
    | _, _, _, _, _, _ => none
  if let some s := surgical? then s else
  let libOwner : PlayerExpr :=
    match spec.zones.owner with
    | .ofPlayer p => p
    | _ => spec.searcher
  let seenSearcher := mergeSlots anaphor0 (playerMentionedSlots spec.searcher)
  let zonesS :=
    if spec.zones == .yourLibrary || spec.zones == .libraryOf .you || spec.zones.zones == #[.library] then
      s!"{printPossessivePlayer ctx targets libOwner seenSearcher} library"
    else
      let sep := if spec.exileRest then " and " else " and/or "
      let fmtZone (z : ZoneKind) : String :=
        if z == .outside then "outside the game"
        else s!"{printPossessivePlayer ctx targets libOwner seenSearcher} {z.englishName}"
      if spec.zones.zones.contains .outside then
        String.intercalate sep (spec.zones.zones.toList.map fmtZone)
      else
        let zs := String.intercalate sep (spec.zones.zones.toList.map ZoneKind.englishName)
        s!"{printPossessivePlayer ctx targets libOwner seenSearcher} {zs}"
  let isAnyCard := spec.filter == .all #[] || spec.filter == .isKind .card
  let isSingle :=
    match spec.count with
    | .exact (.const 1) => true
    | .upTo (.const 1) => !isAnyCard
    | _ => false
  let hasPermCardPred : Bool :=
    match spec.filter with
    | .isKind .permanentCard => true
    | .all ps => ps.any (· == .isKind .permanentCard)
    | _ => false
  let isTopAny : Bool :=
    match spec.filter with
    | .any ps =>
      let hasTrailing (x : ObjectPred) : Bool :=
        match x with
        | .all qs => qs.any fun | .stat .. | .hasKeyword _ | .counterCount .. | .history _ => true | _ => false
        | .stat .. | .hasKeyword _ | .counterCount .. | .history _ => true
        | _ => false
      !(ps.size == 2 && ps.any hasTrailing)
    | _ => false
  let filterAndCard :=
    if isAnyCard then (if isSingle then "card" else "cards")
    else if hasPermCardPred then
      toOracleStr spec.filter { ctx with plural := !isSingle, capitalize := false }
    else if isTopAny then
      let filterS := toOracleStr spec.filter { ctx with capitalize := false }
      s!"{filterS} {if isSingle then "card" else "cards"}"
    else
      toOracleStr (ObjectPred.andAll #[spec.filter, .isKind .card])
        { ctx with plural := !isSingle, capitalize := false }
  let (cntS, searchWhereX) : String × String :=
    if isSingle then (indefinite filterAndCard, "")
    else
      match spec.count with
      | .upTo v@(.playerMetric .one (.matching _ (.controlsMoreThan _ _))) =>
        ("up to X", s!", where X is {printVal ctx v}")
      | .exact v@(.playerMetric .one (.matching _ (.controlsMoreThan _ _))) =>
        ("X", s!", where X is {printVal ctx v}")
      | _ => (printExprCount ctx spec.count, "")
  let secondFilterS :=
    match spec.secondFilter? with
    | some sf =>
      let sfS := toOracleStr (ObjectPred.andAll #[sf, .isKind .card]) { ctx with plural := false, capitalize := false }
      s!" and {indefinite sfS} {sfS}"
    | none =>
      if spec.extraFilters.isEmpty then ""
      else
        let parts := spec.extraFilters.toList.map fun ef =>
          let efS := toOracleStr (ObjectPred.andAll #[ef, .isKind .card]) { ctx with plural := false, capitalize := false }
          s!"{indefinite efS} {efS}"
        match parts.reverse with
        | [] => ""
        | [last] => s!" and {last}"
        | last :: revInit => s!", {String.intercalate ", " revInit.reverse}, and {last}"
  let pronWord := if isSingle && spec.secondFilter?.isNone && spec.extraFilters.isEmpty then "it" else "them"
  let gcS := match spec.groupConstraint? with
    | some .distinctNames => " with different names"
    | some (.totalManaValueAtMost v) => s!" with total mana value {printVal ctx v} or less"
    | some (.totalPowerAtMost v) => s!" with total power {printVal ctx v} or less"
    | some .distinctCardTypes => " of different card types"
    | some .distinctControllers => " with different controllers"
    | some (.shareCharacteristic c) => s!" that share {printSharedCharacteristic c}"
    | some .sameOwner => " from a single graveyard"
    | some .sameController => " controlled by the same player"
    | some .distinctPowers => " with different powers"
    | some .distinctManaValues => " with different mana values"
    | some (.minCardTypes n) => s!" with {englishNumber n} or more card types among them"
    | some .sameToughness => " with equal toughness"
    | some .atLeastOneCombined => ""
    | none => ""
  let revS := if spec.reveal then s!", reveal {pronWord}," else ","
  let destS :=
    if spec.zones == .libraryOf .you || spec.zones == .yourLibrary then
      match spec.dest with
      | .battlefield .controller => "onto the battlefield"
      | .graveyard => "into your graveyard"
      | d => printDestZone ctx targets d seenSearcher
    else if spec.dest == .battlefield (.player spec.searcher) then "onto the battlefield"
    else printDestZone ctx targets spec.dest seenSearcher
  let sfx := printMoveSuffix ctx targets spec.mods
  let secondS := match spec.secondDest? with
    | some (d2, m2) =>
      if spec.firstDestCount > 1 then
        s!" and the other {printDestZone ctx targets d2}{printMoveSuffix ctx targets m2}"
      else
        s!" and one {printDestZone ctx targets d2}{printMoveSuffix ctx targets m2}"
    | none => ""
  let altS := match spec.altDest?, spec.altDestIf? with
    | some (d2, m2), none =>
      let d2S :=
        if spec.zones == ZoneSetSpec.libraryOf .you || spec.zones == ZoneSetSpec.yourLibrary then
          match d2 with
          | .graveyard => "or graveyard"
          | _ => s!" or {printDestZone ctx targets d2 seenSearcher}"
        else s!" or {printDestZone ctx targets d2 seenSearcher}"
      let space := if d2S.startsWith "or " then " " else ""
      s!"{space}{d2S}{printMoveSuffix ctx targets m2}"
    | _, _ => ""
  let altIfS := match spec.altDest?, spec.altDestIf? with
    | some (d2, m2), some cond =>
      let cS := toOracleStr cond { ctx with capitalize := false }
      let d2S := printDestZone ctx targets d2 seenSearcher
      s!". If {cS}, you may put that card {d2S}{printMoveSuffix ctx targets m2} instead"
    | _, _ => ""
  let shufS := if spec.shuffle then ", then shuffle" else ""
  let untapS := match spec.untapIf? with
    | some c => s!". If {toOracleStr c { ctx with capitalize := false }}, untap it"
    | none => ""
  let whoPfx := match spec.searcher with
    | .you => "search"
    | w => s!"{printPlayerRef ctx targets w anaphor0} searches"
  let condDestS := match spec.conditionalDest? with
    | some (cond, pred, d2, m2) =>
      let cS := toOracleStr cond { ctx with capitalize := false }
      let d2S := printDestZone ctx targets d2
      let sfx2 := printMoveSuffix ctx targets m2
      if pred == ObjectPred.anyObject then
        s!". If {cS}, put that card {d2S}{sfx2} instead"
      else if cond == Condition.all #[] then
        match pred with
        | .stat .manaValue .le mvVal false =>
          s!". If its mana value is {toOracleStr mvVal { ctx with capitalize := false }} or less, put that card {d2S}{sfx2} instead of putting it {destS}"
        | _ =>
          let pS := if pred == ObjectPred.hasSubtype .chosenOnSource then "the chosen type"
            else toOracleStr pred { ctx with capitalize := false }
          s!". If the revealed card is {pS}, put that card {d2S}{sfx2} instead of putting it {destS}"
      else
        let pS := if pred == ObjectPred.hasSubtype .chosenOnSource then "the chosen type"
          else toOracleStr pred { ctx with capitalize := false }
        s!". If {cS} and the revealed card is {pS}, put that card {d2S}{sfx2} instead of putting it {destS}"
    | none => ""
  let attachMatchS :=
    match spec.attachToMatching? with
    | some pred =>
      let predS := ToOracle.toOracle { ctx with capitalize := false, plural := false } pred
      s!", attach it to {indefinite predS} {predS}"
    | none => ""
  if let some (oppExpr, pickN) := spec.oppChooseToHand? then
    let oppS :=
      match oppExpr with
      | .chosenBy .you (.exact 1) { relation := .opponent, pred := .any } => "An opponent"
      | _ => capitalizeAscii (printPlayerRef ctx targets oppExpr seenSearcher)
    let exactPfx := match spec.count with | .exact _ => "exactly " | _ => ""
    match spec.oppChooseDest? with
    | some (chosenDest, chosenMods) =>
      let chosenDestS :=
        if spec.zones == .libraryOf .you || spec.zones == .yourLibrary then
          match chosenDest with
          | .graveyard => "into your graveyard"
          | d => printDestZone ctx targets d seenSearcher
        else printDestZone ctx targets chosenDest seenSearcher
      let chosenSfx := printMoveSuffix ctx targets chosenMods
      applyCap ctx s!"{whoPfx} {zonesS} for {exactPfx}{cntS} {filterAndCard}{secondFilterS}{gcS}, then reveal those cards. {oppS} chooses {englishNumber pickN} of them. Put the chosen cards {chosenDestS}{chosenSfx} and the rest {destS}{sfx}{shufS}"
    | none =>
      applyCap ctx s!"{whoPfx} {zonesS} for {exactPfx}{cntS} {filterAndCard}{secondFilterS}{gcS}, then reveal those cards. {oppS} chooses {englishNumber pickN} of them. Put the chosen cards into your hand and shuffle the rest into your library"
  else if spec.exileRest then
    let topS :=
      if spec.dest == .library .owner .top false false then
        s!"on top of {printPossessivePlayer ctx targets libOwner seenSearcher} library in any order"
      else destS
    applyCap ctx s!"{whoPfx} {zonesS} for {cntS} {filterAndCard}{secondFilterS}{gcS} and exile the rest. Put the chosen cards {topS}{sfx}{shufS}{untapS}"
  else if spec.dest == .library .owner .top false false && spec.shuffle && secondS.isEmpty && altS.isEmpty && sfx.isEmpty then
    applyCap ctx s!"{whoPfx} {zonesS} for {cntS} {filterAndCard}{secondFilterS}{gcS}{revS} then shuffle and put that card on top{untapS}{condDestS}"
  else if spec.alsoPutToDest?.isSome then
    applyCap ctx s!"{whoPfx} {zonesS} for {cntS} {filterAndCard}{secondFilterS}{gcS}. Put both cards {destS}{sfx}{shufS}{untapS}"
  else if spec.dest == .exile && spec.mods.linkToSource && spec.mods.enterFaceDown && secondS.isEmpty && altS.isEmpty then
    applyCap ctx s!"{whoPfx} {zonesS} for {cntS} {filterAndCard}{secondFilterS}{gcS}{revS} exile {pronWord} face down{shufS}{untapS}"
  else if spec.dest == .exile && !spec.mods.linkToSource && secondS.isEmpty && altS.isEmpty && sfx.isEmpty then
    let exObj := if isSingle && spec.secondFilter?.isNone && spec.extraFilters.isEmpty then "that card" else "those cards"
    applyCap ctx s!"{whoPfx} {zonesS} for {cntS} {filterAndCard}{secondFilterS}{gcS}{revS} exile {exObj}{shufS}{untapS}"
  else
    let putObj :=
      if spec.secondDest?.isSome && spec.firstDestCount > 1 then
        s!"{englishNumber spec.firstDestCount} of them"
      else pronWord
    if !searchWhereX.isEmpty then
      let revWord := if spec.reveal then s!". Reveal {pronWord}, put " else ". Put "
      applyCap ctx s!"{whoPfx} {zonesS} for {cntS} {filterAndCard}{secondFilterS}{gcS}{searchWhereX}{revWord}{putObj} {destS}{sfx}{attachMatchS}{altS}{secondS}{shufS}{altIfS}{untapS}{condDestS}"
    else
      applyCap ctx s!"{whoPfx} {zonesS} for {cntS} {filterAndCard}{secondFilterS}{gcS}{revS} put {putObj} {destS}{sfx}{attachMatchS}{altS}{secondS}{shufS}{altIfS}{untapS}{condDestS}"

def printDividedAmong (maxTargets : Nat) : String :=
  if maxTargets == 3 then "one, two, or three targets"
  else if maxTargets == 2 then "one or two targets"
  else if maxTargets == 1 then "one target"
  else s!"up to {maxTargets} targets"


end PrintOracle

@[noinline] private def modalAltSubtype? (c : Condition) : Option CardSubtype :=
  match c with
  | .playerPred .you (.controls { zones := zs, pred := .hasSubtype (.literal sub) } (.const 1)) =>
    if zs == .battlefield then some sub else none
  | .exists (.inZones zs (.all ps)) =>
    if zs.zones == #[.battlefield] then
      match ps.toList with
      | [.hasSubtype (.literal sub), .controlledBy _] => some sub
      | _ => none
    else none
  | _ => none

@[noinline] private def modalHeaderFallback (ctx : PrintCtx) (ms : ModalSpec) : String :=
  if ms.minModes == .const 0 && ms.maxModes == .chosenX then
    if ms.allowRepeat then "choose up to X. You may choose the same mode more than once."
    else "choose up to X —"
  else if ms.unusedThisTurn then
    "choose one that hasn't been chosen this turn —"
  else if ms.unusedEver then
    "choose one that hasn't been chosen —"
  else
    let core :=
      match ms.minModes, ms.maxModes with
      | .const 1, .const 1 => "choose one"
      | .const 1, .const 2 => "choose one or both"
      | .const 1, .const n =>
        if n.toNat >= ms.modes.size && ms.modes.size >= 3 then "choose one or more"
        else s!"choose 1 to {n.toNat}"
      | .const n, .const m =>
        if n == m && n ≥ 2 then s!"choose {englishNumber n.toNat}"
        else if n == 0 && m == 1 then "choose up to one"
        else if n == 0 then s!"choose up to {englishNumber m.toNat}"
        else s!"choose {n.toNat} to {m.toNat}"
      | .const 0, .eventAmount => "choose up to that many"
      | .chosenX, .chosenX => "choose X"
      | .const 0, maxV =>
        s!"choose up to X, where X is {PrintOracle.printVal { ctx with capitalize := false } maxV}"
      | _, _ =>
        s!"choose {PrintOracle.printVal ctx ms.minModes} to {PrintOracle.printVal ctx ms.maxModes}"
    let core := if ms.optional then s!"you may {core}" else core
    let core := if ms.atRandom then s!"{core} at random" else core
    let distS := if ms.distinctTargetsAcrossModes then ". Each mode must target a different player" else ""
    if ms.allowRepeat then s!"{core}{distS}. You may choose the same mode more than once."
    else s!"{core}{distS} —"

/-- Shared modal header string used by spell, activated, triggered, and `CardDef` printing. -/
def ModalSpec.modalHeader (ctx : PrintCtx := { capitalize := true }) (ms : ModalSpec) : String :=
  let raw :=
    match ms.randomUnless?, ms.chooser? with
    | some cond, _ =>
      s!"choose one at random. If {toOracleStr cond { ctx with capitalize := false }}, you choose one instead —"
    | none, some who =>
      let whoS := PrintOracle.printPlayerRef { ctx with capitalize := false } .none who
      s!"{whoS} faces a villainous choice —"
    | none, none =>
      match ms.altCountIf? with
      | some (.castPred (.teamworkPaid .this), _, _) =>
        "choose one. If this spell was cast using teamwork, choose both instead —"
      | some (cond, minM, maxM) =>
        if let some sub := modalAltSubtype? cond then
          s!"choose one. If you control a {sub}, you may choose two instead —"
        else
          match minM, maxM with
          | .const 0, .const n =>
            if n >= 3 then
              s!"choose one. If {toOracleStr cond { ctx with capitalize := false }}, choose any number instead —"
            else
              s!"choose one. If {toOracleStr cond { ctx with capitalize := false }}, you may choose two instead —"
          | .const 1, .const n =>
            if n >= 3 then
              s!"choose one. If {toOracleStr cond { ctx with capitalize := false }}, choose one or more instead —"
            else
              s!"choose one. If {toOracleStr cond { ctx with capitalize := false }}, you may choose two instead —"
          | .const 2, .const 2 =>
            s!"choose one. If {toOracleStr cond { ctx with capitalize := false }}, choose both instead —"
          | _, .const 2 =>
            s!"choose one. If {toOracleStr cond { ctx with capitalize := false }}, you may choose two instead —"
          | _, _ => modalHeaderFallback ctx ms
      | none => modalHeaderFallback ctx ms
  if ctx.capitalize then capitalizeAscii raw else raw

end Mtg.Engine
