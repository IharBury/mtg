import Std.Data.HashMap
import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.Trigger
import Mtg.Engine.Card.TriggeredAbility
import Mtg.Engine.Card.ActivatedAbility
import Mtg.Engine.Card.StaticAbility
import Mtg.Engine.Card.Keywords
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.KeywordGrammar
import Mtg.Engine.Card.Parser.ManaGrammar
import Mtg.Engine.Card.Parser.TriggerGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
import Mtg.Engine.Card.Parser.StaticGrammar
import Mtg.Engine.Card.Parser.InstructionGrammar

/-!
# Stage-4c Compositional Ability Grammar & Recursive Quoted-Ability Knot

Ties the recursive `QuotedAbilityParsers` knot across:
- `parseStaticAbilityComp` (CR 113.3d / 604 / 613 / 614–616 / 722.2): thin
  delegator into unified `StaticGrammar.parseStaticAbilityWith`.
- `parseActivatedAbilityComp` (CR 113.3b / 602 / 605.1a / 606): loyalty, mana,
  `Power-up` / `Exhaust` / `Boast` mechanic labels, Equip-with-cost-reduction,
  zone inference (hand/graveyard/battlefield), and trailing activation restrictions.
- `parseTriggeredAbilityComp` (CR 113.3c / 603 / 715.2b): Saga chapters,
  em-dash mechanic labels (`Mardu`, `Jeskai`, `Eminence`, `Threshold`, `Corrupted`),
  all trigger headers, modal triggers, and one-shot effect bodies.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Helper: Activation Cost-Zone & Trailing Restrictions -/

private def inferActiveZonesFromCost (cost : CostSpec) (rawCost : String) : Array ZoneKind :=
  let l := lower rawCost
  if l.contains "this card from your graveyard" || l.contains "this permanent from your graveyard" ||
      l.contains "this card is in your graveyard" ||
      (l.contains "this card" && l.contains "from your graveyard") then
    #[.graveyard]
  else if l.contains "discard this" || l.contains "this card from your hand" then
    #[.hand]
  else
    let hasGraveyardSelfExile := cost.items.any fun
      | .exile _ zs .self _ => zs.zones.contains .graveyard
      | .putOnLibrary _ zs .self _ => zs.zones.contains .graveyard
      | _ => false
    let hasHandSelfCost := cost.items.any fun
      | .discard _ .self | .revealSelf => true
      | _ => false
    if hasGraveyardSelfExile then #[.graveyard]
    else if hasHandSelfCost then #[.hand]
    else #[.battlefield]

private structure ActRestrictions where
  timing : ActivationTiming := .instant
  turnLimit? : Option Nat := none
  lifetimeLimit? : Option Nat := none
  condition? : Option Condition := none
  extraZones? : Option (Array ZoneKind) := none
  costReductions : Array ActivationCostReduction := #[]
  anyPlayerCanActivate : Bool := false
  opponentsOnlyCanActivate : Bool := false
  xCantBeZero : Bool := false
  cantBeCopied : Bool := false
  convokeCreatures : Bool := false
  spendOnlyChosenColor : Bool := false
  spendOnlyColorOnX? : Option Color := none

private def conjoinCond? (prev? : Option Condition) (next : Condition) : Option Condition :=
  match prev? with
  | none => some next
  | some prev =>
    if prev == next then some prev
    else
      let flat (c : Condition) : Array Condition :=
        match c with
        | .all #[.exists .this, .forAll .this (.hasDesignation .solved)] => #[c]
        | .all #[.exists .this, .forAll .this (.hasDesignation .harnessed)] => #[c]
        | .all cs => cs
        | other => #[other]
      let merged := (flat prev).foldl (fun acc c => if acc.contains c then acc else acc.push c) #[]
      let merged := (flat next).foldl (fun acc c => if acc.contains c then acc else acc.push c) merged
      if h0 : merged.size = 0 then none
      else if h1 : merged.size = 1 then some (merged[0]'(by omega))
      else some (.all merged)

private def exactActRestrMap : Std.HashMap String (ActRestrictions → ActRestrictions) :=
  Std.HashMap.ofList [
    ("activate only as a sorcery", fun r => { r with timing := .sorcery }),
    ("any player may activate this ability", fun r => { r with anyPlayerCanActivate := true }),
    ("any player may activate this ability but only as a sorcery",
      fun r => { r with anyPlayerCanActivate := true, timing := .sorcery }),
    ("only your opponents may activate this ability", fun r => { r with opponentsOnlyCanActivate := true }),
    ("only your opponents may activate this ability and only as a sorcery",
      fun r => { r with opponentsOnlyCanActivate := true, timing := .sorcery }),
    ("activate only during your turn", fun r => { r with condition? := conjoinCond? r.condition? .isYourTurn }),
    ("activate only during an opponent's turn", fun r => { r with condition? := conjoinCond? r.condition? (.not .isYourTurn) }),
    ("activate only during your upkeep", fun r => { r with condition? := conjoinCond? r.condition? (.all #[.isYourTurn, .duringStep .upkeep]) }),
    ("activate only during your turn, before attackers are declared", fun r => { r with condition? := conjoinCond? r.condition? .beforeFirstCombatAttackers }),
    ("activate only once each turn", fun r => { r with turnLimit? := some 1 }),
    ("activate only once", fun r => { r with lifetimeLimit? := some 1 }),
    ("activate only during your turn and only once each turn",
      fun r => { r with condition? := conjoinCond? r.condition? .isYourTurn, turnLimit? := some 1 }),
    ("activate only as a sorcery and only once each turn",
      fun r => { r with timing := .sorcery, turnLimit? := some 1 }),
    ("activate only as a sorcery and only once",
      fun r => { r with timing := .sorcery, lifetimeLimit? := some 1 }),
    ("activate only if this card is in your graveyard", fun r => { r with extraZones? := some #[.graveyard] }),
    ("activate only from your graveyard", fun r => { r with extraZones? := some #[.graveyard] }),
    ("activate only if this card is in your hand", fun r => { r with extraZones? := some #[.hand] }),
    ("activate only from your hand", fun r => { r with extraZones? := some #[.hand] }),
    ("activate only if this card is exiled", fun r => { r with extraZones? := some #[.exile] }),
    ("activate only from exile", fun r => { r with extraZones? := some #[.exile] }),
    ("activate only from the command zone", fun r => { r with extraZones? := some #[.command] }),
    ("activate only during your turn and only if this card is exiled",
      fun r => { r with condition? := conjoinCond? r.condition? .isYourTurn, extraZones? := some #[.exile] }),
    ("activate only during your turn and only if this permanent is exiled",
      fun r => { r with condition? := conjoinCond? r.condition? .isYourTurn, extraZones? := some #[.exile] }),
    ("x can't be 0", fun r => { r with xCantBeZero := true }),
    ("this ability can't be copied", fun r => { r with cantBeCopied := true }),
    ("this ability can't be copied and x can't be 0", fun r => { r with cantBeCopied := true, xCantBeZero := true }),
    ("for each mana in this ability's activation cost, you may tap an untapped creature you control rather than pay that mana",
      fun r => { r with convokeCreatures := true }),
    ("spend only mana of the chosen color to activate this ability",
      fun r => { r with spendOnlyChosenColor := true })
  ]

/-- Peel trailing activation restriction sentences (`"Activate only as a sorcery."`,
`"Activate only during your turn."`, `"Activate only once each turn."`,
`"Activate only once."`, `"Activate only if <cond>."`,
`"This ability costs {N} less to activate for each <X>."`) from an activated
ability's effect sentences. -/
private def peelActivatedRestrictions (sents : Array String) (cardName : String) :
    Array String × ActRestrictions := Id.run do
  let mut kept : Array String := #[]
  let mut r : ActRestrictions := {}
  for s0 in sents do
    let sl := LowerSlice.ofClean s0
    if let some upd := exactActRestrMap.get? sl.low then
      r := upd r
    else if let some condStr := sl.dropPrefixLow? "activate only as a sorcery and only if " then
      if let some c := parseStaticOrInstrCond? condStr cardName then
        r := { r with timing := .sorcery, condition? := conjoinCond? r.condition? c }
      else
        kept := kept.push s0
    else if let some condStr := sl.dropPrefixLow? "activate only during your turn and only if " then
      if let some c := parseStaticOrInstrCond? condStr cardName then
        r := { r with condition? := conjoinCond? r.condition? (.all #[.isYourTurn, c]) }
      else
        kept := kept.push s0
    else if let some condStr := sl.dropPrefixLow? "activate only once each turn and only if " then
      if let some c := parseStaticOrInstrCond? condStr cardName then
        r := { r with turnLimit? := some 1, condition? := conjoinCond? r.condition? c }
      else
        kept := kept.push s0
    else if let some condStr0 := sl.dropPrefixLow? "activate only if " then
      let (condStr1, asSorcery) :=
        match dropSuffixCI? condStr0 " and only as a sorcery" with
        | some pre => (pre, true)
        | none => (condStr0, false)
      let (condStr2, onceTurn) :=
        match dropSuffixCI? condStr1 " and only once each turn" with
        | some pre => (pre, true)
        | none => (condStr1, false)
      let (condStr, onceEver) :=
        match dropSuffixCI? condStr2 " and only once" with
        | some pre => (pre, true)
        | none => (condStr2, false)
      if let some c := parseStaticOrInstrCond? condStr cardName then
        r := { r with
          timing := if asSorcery then .sorcery else r.timing
          turnLimit? := if onceTurn then some 1 else r.turnLimit?
          lifetimeLimit? := if onceEver then some 1 else r.lifetimeLimit?
          condition? := conjoinCond? r.condition? c }
      else
        kept := kept.push s0
    else if let some duringStr := sl.dropPrefixLow? "activate only during " then
      if let some c := parseStaticOrInstrCond? ("during " ++ duringStr) cardName then
        r := { r with condition? := conjoinCond? r.condition? c }
      else
        kept := kept.push s0
    else if let some colRest := sl.dropPrefixLow? "spend only " then
      if let some colStr := dropSuffixCI? colRest " mana on x" then
        if let some col := parseColorWord? (cleanClause colStr) then
          r := { r with spendOnlyColorOnX? := some col }
        else kept := kept.push s0
      else kept := kept.push s0
    else if let some redRest := sl.dropPrefixLow? "this ability costs " then
      let rSl := LowerSlice.of redRest
      if let some valStr := rSl.dropPrefixLow? "{x} less to activate, where x is " then
        if let some v := parseValueExpr valStr then
          r := { r with costReductions := r.costReductions.push { amount := v } }
        else kept := kept.push s0
      else if let some (amtPart, eachPart) := rSl.splitFirstLow? " less to activate for each " then
        let perN :=
          match parseManaCost? amtPart with
          | some mc => mc.genericCount
          | none => (parseNatWord? amtPart).getD 1
        let eLow := lower eachPart
        if eLow.contains "+1/+1 counter on the creature it targets" ||
            eLow.contains "+1/+1 counter on target creature" ||
            eLow.contains "+1/+1 counter on that creature" then
          let val := ValueExpr.counterCount (some .plusOnePlusOne) (.target 0)
          let scaled := if perN == 1 then val else .binary .mul (.const (Int.ofNat perN)) val
          r := { r with costReductions := r.costReductions.push { amount := scaled } }
        else if eLow == "color of the creature it targets" || eLow == "color among the creature it targets" then
          let val := ValueExpr.colorCountAmong (.target 0)
          let scaled := if perN == 1 then val else .binary .mul (.const (Int.ofNat perN)) val
          r := { r with costReductions := r.costReductions.push { amount := scaled } }
        else if let some np := parseNounPhrase eachPart then
          let cnt := ValueExpr.aggregate .count .one (.inZones np.filter.zones np.filter.pred)
          let scaled := if perN == 1 then cnt else .binary .mul (.const (Int.ofNat perN)) cnt
          r := { r with costReductions := r.costReductions.push { amount := scaled } }
        else if let some v := (parseValueExpr ("for each " ++ eachPart)).orElse (fun _ => parseValueExpr eachPart) then
          let scaled := if perN == 1 then v else .binary .mul (.const (Int.ofNat perN)) v
          r := { r with costReductions := r.costReductions.push { amount := scaled } }
        else kept := kept.push s0
      else if let some (amtPart, condPart) := rSl.splitFirstLow? " less to activate if " then
        let mcOpt := parseManaCost? amtPart
        let isColoredMc : Bool := match mcOpt with | some mc => mc.symbols.any (fun | .generic _ => false | _ => true) | none => false
        let amt :=
          match mcOpt with
          | some mc => ValueExpr.const (Int.ofNat mc.genericCount)
          | none => (parseCountVal? amtPart).getD (.const 1)
        let cond? : Option Condition :=
          if let some tgtPredStr := dropPrefixCI? condPart "it targets " then
            let tws := splitWords tgtPredStr
            let multiTargetCond? : Option Condition :=
              if htws : tws.size >= 2 then
                match parseNatWord? tws[0] with
                | some n =>
                  if n >= 2 then
                    let restNp := String.intercalate " " (tws.extract 1 tws.size).toList
                    (parseNounPhrase restNp).map fun np =>
                      Condition.cmp .ge (.aggregate .count .one (.filter .allTargets np.filter.pred)) (.const (Int.ofNat n))
                  else none
                | none => none
              else none
            multiTargetCond?.orElse fun _ =>
              (parseNounPhrase tgtPredStr).map fun np =>
                Condition.exists (.filter (.target 0) np.filter.pred)
          else parseStaticOrInstrCond? condPart cardName
        match cond? with
        | some cond =>
          let red : ActivationCostReduction :=
            if isColoredMc then { amount := .const 0, manaReduction? := mcOpt, condition? := some cond }
            else { amount := amt, condition? := some cond }
          r := { r with costReductions := r.costReductions.push red }
        | none => kept := kept.push s0
      else if let some amtPart := rSl.dropSuffixLow? " less to activate during your turn" then
        match parseManaCost? amtPart with
        | some mc =>
          let red : ActivationCostReduction :=
            if mc.symbols.any (fun | .generic _ => false | _ => true) then
              { amount := .const 0, manaReduction? := some mc, condition? := some .isYourTurn }
            else { amount := .const (Int.ofNat mc.genericCount), condition? := some .isYourTurn }
          r := { r with costReductions := r.costReductions.push red }
        | none => kept := kept.push s0
      else if let some amtPart := rSl.dropSuffixLow? " less to activate" then
        match parseManaCost? amtPart with
        | some mc =>
          let red : ActivationCostReduction :=
            if mc.symbols.any (fun | .generic _ => false | _ => true) then { amount := .const 0, manaReduction? := some mc }
            else { amount := .const (Int.ofNat mc.genericCount) }
          r := { r with costReductions := r.costReductions.push red }
        | none => kept := kept.push s0
      else kept := kept.push s0
    else
      kept := kept.push s0
  return (kept, r)

/-! ### Trigger Pattern Classification Helpers -/

private def isSelfTriggerPattern : TriggerPattern → Bool
  | .zoneChange (.sameAs .this) .. => true
  | .zoneChange (.all #[.sameAs .this, .any #[.hasType .instant, .hasType .sorcery]]) .. => true
  | .attacks (.sameAs .this) .. => true
  | .attacks _ _ _ _ _ true _ _ _ => true
  | .unlockThisDoor => true
  | .attacksWithGreaterPower (.sameAs .this) => true
  | .blocks (.sameAs .this) => true
  | .blocksCreature .. => false
  | .becomesBlocked (.sameAs .this) _ => true
  | .becomesBlockedBy .. => false
  | .becomesTapped (.sameAs .this) .. => true
  | .becomesUntapped (.sameAs .this) _ => true
  | .exiledWhileActivating (.sameAs .this) .. => true
  | .explores (.sameAs .this) _ => true
  | .exerts (.sameAs .this) _ _ => true
  | .evolves (.sameAs .this) => true
  | .trains (.sameAs .this) => true
  | .becomesDesignation (.sameAs .this) _ => true
  | .becomesPlotted (.sameAs .this) => true
  | .phasesOut (.sameAs .this) => true
  | .phasesIn (.sameAs .this) => true
  | .becomesTarget (.object (.sameAs .this)) .. => true
  | .damageDealt (.sameAs .this) (.object _) .. => false
  | .damageDealt (.sameAs .this) .. => true
  | .damageDealt _ (.object { pred := .sameAs .this, .. }) .. => true
  | .stateCondition _ => true
  | .putCounters _ _ (.sameAs .this) => true
  | .discard _ (.sameAs .this) _ => true
  | .stepBegins _ _ _ => true
  | .setSchemeInMotion true _ => true
  | .whenCond inner _ => isSelfTriggerPattern inner
  | .or l r =>
    let isPA (p : TriggerPattern) : Bool := match p with | .playerAction .. => true | _ => false
    (isSelfTriggerPattern l && (isSelfTriggerPattern r || isPA r)) ||
    (isSelfTriggerPattern r && isPA l)
  | _ => false

private def isAttachedHostTriggerPattern : TriggerPattern → Bool
  | .zoneChange (.sameAs .attachedHost) .. => true
  | .attacks (.sameAs .attachedHost) .. => true
  | .attacksWithGreaterPower (.sameAs .attachedHost) => true
  | .blocks (.sameAs .attachedHost) => true
  | .blocksCreature .. => false
  | .becomesBlocked (.sameAs .attachedHost) _ => true
  | .becomesBlockedBy .. => false
  | .becomesTapped (.sameAs .attachedHost) .. => true
  | .becomesUntapped (.sameAs .attachedHost) _ => true
  | .phasesOut (.sameAs .attachedHost) => true
  | .phasesIn (.sameAs .attachedHost) => true
  | .evolves (.sameAs .attachedHost) => true
  | .trains (.sameAs .attachedHost) => true
  | .becomesDesignation (.sameAs .attachedHost) _ => true
  | .damageDealt (.sameAs .attachedHost) .. => true
  | .castSpell { relation := .anyPlayer, pred := .matchesExpr .enchantedPlayer } .. => true
  | .stepBegins _ .enchantedPlayer _ => true
  | .whenCond inner _ => isAttachedHostTriggerPattern inner
  | .or l r => isAttachedHostTriggerPattern l && isAttachedHostTriggerPattern r
  | _ => false

private def triggerPlayerRoleOf : TriggerPattern → Option PlayerExpr
  | .damageDealt _ (.player { relation := .you, pred := .any }) .. =>
    some (.triggerPlayer .actor)
  | .damageDealt _ (.player _) .. => some (.triggerPlayer .damagedPlayer)
  | .damageDealt _ (.playerOrObject _ _) .. => some (.triggerPlayer .damagedPlayer)
  | .stepBegins _ (.controllerOf obj) _ => some (.controllerOf obj)
  | .stepBegins _ .enchantedPlayer _ => some .enchantedPlayer
  | .stepBegins _ (.player pf) _ =>
    if pf.pred == .matchesExpr (.controllerOf .attachedHost) then some (.controllerOf .attachedHost)
    else some .activePlayer
  | .zoneChange pred _ toZ _ _ causedBy? _ =>
    if causedBy?.isSome then some (.triggerPlayer .actor)
    else if pred == .sameAs .this ||
        pred == .all #[.sameAs .this, .any #[.hasType .instant, .hasType .sorcery]] then none
    else
      match toZ with
      | .inZones { zones := #[.graveyard], owner := .matching .opponent } =>
        some (.ownerOf .triggerSubject)
      | _ =>
        let mentionsOppOwner : ObjectPred → Bool
          | .ownedBy { relation := .opponent, pred := .any } => true
          | .all ps => ps.any (· == .ownedBy { relation := .opponent, pred := .any })
          | _ => false
        if mentionsOppOwner pred then some (.ownerOf .triggerSubject)
        else some (.controllerOf .triggerSubject)
  | .attacks pred atkTgt .. =>
    match atkTgt with
    | .player { relation := .you, pred := .any } => some (.controllerOf .triggerSubject)
    | .player { relation := .anyPlayer, pred := .matchesExpr p } => some p
    | .player _ => some (.triggerPlayer .defendingPlayer)
    | _ => if pred == .sameAs .this then none else some (.controllerOf .triggerSubject)
  | .attackersUnblocked _ atkTgt =>
    match atkTgt with
    | .player { relation := .you, pred := .any } => some (.triggerPlayer .actor)
    | .player _ => some (.triggerPlayer .damagedPlayer)
    | _ => none
  | .blocks pred | .becomesBlocked pred _ | .attacksWithGreaterPower pred
  | .becomesTapped pred .. | .becomesUntapped pred _ | .explores pred _ | .exiledWhileActivating pred .. | .phasesOut pred | .phasesIn pred | .evolves pred | .trains pred
  | .becomesDesignation pred _ =>
    if pred == .sameAs .this then none else some (.controllerOf .triggerSubject)
  | .becomesBlockedBy _ _ | .blocksCreature _ _ => some (.controllerOf .triggerSubject)
  | .castSpell _ _ _ (some .byAnotherPlayer) .. =>
    some (.triggerPlayer .assistingPlayer)
  | .castSpell { relation := .you, pred := .any } _ _ _ _ _ _ _ (some _) .. =>
    some .activePlayer
  | .castSpell .. | .copySpell .. | .playLand .. | .activateAbility .. | .playerAction ..
  | .drawCard .. | .discard .. | .sacrifice .. | .gainLife .. | .loseLife .. | .createTokens .. =>
    some (.triggerPlayer .actor)
  | .whenCond inner _ => triggerPlayerRoleOf inner
  | .or l r => (triggerPlayerRoleOf l).orElse fun _ => triggerPlayerRoleOf r
  | _ => none

private def condMentionsThisFold : ExprFold Bool := {
  shortCircuit := id
  onObjectExpr := fun o acc => acc || o == .this
  onObjectRef := fun r acc => acc || r == .this
}

def condMentionsThis (c : Condition) : Bool :=
  condMentionsThisFold.foldCondition false c

/-! ### Mutual Recursive Stage-4c Ability Parsers -/

mutual

/-- Build the `QuotedAbilityParsers` callback table tied to this mutual block. -/
partial def mkQuotedParsers (_ : Unit := ()) : QuotedAbilityParsers := {
  parseStatic := fun raw cn => (parseStaticAbilityComp raw cn).bind (·[0]?)
  parseTriggered := fun raw cn => (parseTriggeredAbilityComp raw cn).bind (·[0]?)
  parseTriggeredMany := fun raw cn => parseTriggeredAbilityComp raw cn
  parseActivated := fun raw cn => parseActivatedAbilityComp raw cn
  parseEffect := fun raw cn => parseCompositionalEffect (mkQuotedParsers ()) raw { cardName := cn }
}

/-- Stage-4c compositional parser for `StaticAbility` lines (CR 113.3d / 604 / 613 / 614–616 / 722.2),
delegating directly to unified `StaticGrammar.parseStaticAbilityWith`. -/
partial def parseStaticAbilityComp (raw : String) (cardName : String := "") :
    Option (Array StaticAbility) :=
  parseStaticAbilityWith (mkQuotedParsers ()) raw cardName

/-- Stage-4c compositional parser for `ActivatedAbility` lines (CR 113.3b / 602 / 605.1a / 606),
including loyalty abilities, mana abilities, `Power-up` / `Exhaust` / `Boast`,
Equip-with-cost-reduction, and recursive quoted effects. -/
partial def parseActivatedAbilityComp (raw : String) (cardName : String := "")
    (isCreatureSource : Bool := false) :
    Option ActivatedAbility := Id.run do
  let pre := (preprocessOracleLine raw).trimAscii.copy
  if pre.isEmpty then return none
  let (lbl?, body0) := extractLeadingLabel pre
  -- CR 702.178a / 702.186a: `Max speed — [Ability]` and `∞ — [Ability]` are static abilities
  -- (parsed by `StaticGrammar`), not activated abilities.
  if lbl? == some .infinity || lbl? == some .maxSpeed then return none
  let qp := mkQuotedParsers ()

  -- 1. Equip with explicit cost-reduction or turn-limit/condition sentence (`"Equip {3}. This ability costs ..."`, `"Equip—Sacrifice ... Activate only once each turn."`)
  if ((lower body0).startsWith "equip " || (lower body0).startsWith "equip—") && !hasTopLevelColon body0 then
    let sents := splitTopLevelSentences body0
    if hs : sents.size >= 2 then
      if let some (.equip eqFilter eqCost) := parseKeywordAbility sents[0] then
        let (_, restr) := peelActivatedRestrictions (sents.extract 1 sents.size) cardName
        if !restr.costReductions.isEmpty || restr.turnLimit?.isSome || restr.condition?.isSome then
          let isPlain := eqFilter == .all #[.hasType .creature, .controlledBy .you]
          let extraPred? : Option ObjectPred := if isPlain then none else some eqFilter
          let pred : ObjectPred :=
            if isPlain then eqFilter
            else .all #[eqFilter, .hasType .creature, .controlledBy .you]
          let eqCond? :=
            if lbl? == some .solved then
              conjoinCond? restr.condition? (Condition.thisMatches (.hasDesignation .solved))
            else restr.condition?
          return some {
            cost := eqCost
            effect := {
              targets := TargetSpec.single { domain := .object .battlefield pred }
              body := .permanent (.attach .this (.target 0))
            }
            timing := .sorcery
            turnLimit? := restr.turnLimit?
            condition? := eqCond?
            costReductions := restr.costReductions
            tag? := some (.equip extraPred?)
          }

  -- 2. Must have a top-level unquoted `:` separating `<Cost>` and `<Effect>`
  let some (rawCost0, rawEff0) := splitTopLevelColon body0 | return none

  -- 3. Try `ManaGrammar.parseManaAbilityLine` first when there's no mechanic label
  -- and no quoted sub-ability inside the effect
  if lbl?.isNone && !rawEff0.contains '"' then
    if let some manaAb := parseManaAbilityLine body0 cardName then
      return some manaAb

  -- 4. Parse `<CostSpec>` — ensure bare loyalty costs (`+1`, `0`, `−2`, `-X`) are bracketed
  -- because `CostKeywordGrammar.parseLoyaltySymbol?` expects `[+1]` / `[0]` / `[-2]`.
  let costNorm := replaceCardNameOutsideQuotes rawCost0 cardName "this permanent"
  let costStr :=
    let c0 := costNorm.trimAscii.copy.replace "\u2212" "-"
    if c0.startsWith "[" && c0.endsWith "]" then c0
    else if c0 == "0" || c0 == "+X" || c0 == "-X" || c0 == "+x" || c0 == "-x" ||
        ((c0.startsWith "+" || c0.startsWith "-") && c0.length >= 2 && (c0.drop 1).all Char.isDigit) then
      s!"[{c0}]"
    else costNorm
  let some cost0 := parseCostSpec costStr | return none

  -- 4b. CR 717.2a Class level-up activated ability (`{cost}: Level N`).
  if lbl?.isNone then
    let effTrim := lower (stripTrailingPeriod (cleanClause rawEff0))
    if let some nStr := dropPrefixCI? effTrim "level " then
      if let some n := parseNatWord? nStr then
        if n ≥ 2 then
          let lvlCond : Condition :=
            if n == 2 then
              .not (Condition.thisMatches (.hasDesignation (.classLevel 2)))
            else
              .all #[Condition.thisMatches (.hasDesignation (.classLevel (n - 1))),
                     .not (Condition.thisMatches (.hasDesignation (.classLevel n)))]
          return some {
            cost := cost0
            effect := { body := .permanent (.setDesignation .this (.classLevel n) true) }
            timing := .sorcery
            activeZones := #[.battlefield]
            condition? := some lvlCond
          }

  -- 5. Peel trailing activation restrictions from effect sentences
  let rawEffNorm := replaceCardNameOutsideQuotes rawEff0 cardName "this permanent"
  let effSents := splitTopLevelSentences rawEffNorm
  let (keptSents, restr) := peelActivatedRestrictions effSents cardName
  let some k0 := keptSents[0]? | return none
  let effBodyText := String.intercalate ". " keptSents.toList
  let k0Low := lower k0
  let costHasExileObj : Bool :=
    cost0.items.any fun
      | .exile (.totalManaValueAtLeast _) _ _ _ => false
      | .exile _ _ (.filter _) _ => true
      | _ => false
  let costHasSacrificeObj : Bool :=
    cost0.items.any fun
      | .sacrifice _ _ => true
      | _ => false
  let actInitSubj? : Option ObjectExpr :=
    if costHasExileObj then
      if costHasSacrificeObj then some .costPaidExiled else some .costPaidObjects
    else none
  let eff? : Option Effect :=
    if k0Low.startsWith "add " ||
        (lower (cleanClause k0) == "choose a color" &&
          (keptSents[1]?.map (fun s => (lower s).startsWith "add ") |>.getD false)) then
      match parseManaProductionSpec keptSents cardName with
      | some mp => some { targets := .none, body := .player (.addMana .you mp) }
      | none => parseCompositionalEffect qp effBodyText { cardName, isCreatureSource, initLastSubject? := actInitSubj? }
    else
      parseCompositionalEffect qp effBodyText { cardName, isCreatureSource, initLastSubject? := actInitSubj? }
  let some eff0 := eff? | return none
  let costRemovesOneOrMoreCounters : Bool :=
    cost0.items.any fun
      | .removeCounters .oneOrMore _ _ _ _ => true
      | _ => false
  let eff1 : Effect :=
    if costRemovesOneOrMoreCounters then
      ({ expr := { onValueExpr := fun | .eventAmount => .chosenX | v => v } } : AstTransform).mapEffect eff0
    else eff0
  let eff : Effect :=
    if cost0.items.contains .revealSecretPlayer then
      ({ expr := { onPlayerPred := fun | .isChosenPlayer => .isSecretChosenPlayer | p => p } } : AstTransform).mapEffect eff1
    else eff1

  let cost : CostSpec :=
    if cost0.bindVar?.isNone && Effect.usesCostPaidObjects eff.body then
      { cost0 with bindVar? := some ⟨0⟩ }
    else cost0

  -- 6. Derive timing, zones, limits, tag, and condition from loyalty + `MechanicLabel` + restrictions
  let isLoyalty := cost.items.any fun | .loyalty _ => true | _ => false
  let timing := if isLoyalty then ActivationTiming.loyalty else restr.timing
  let mut turnLimit? := restr.turnLimit?
  let mut lifetimeLimit? := restr.lifetimeLimit?
  let mut condition? := restr.condition?
  let mut tag? : Option ActivationMechanicTag := none
  let effLow := lower effBodyText
  let effGyOrExile : Bool :=
    effLow.contains "from your graveyard or from exile"
  let effGyZone : Bool :=
    !cost.items.contains .tapSelf && (
      effLow.contains "this card from your graveyard" ||
      effLow.contains "return this permanent from your graveyard" ||
      effLow.contains "put this permanent from your graveyard" ||
      effLow.contains "cast this permanent from your graveyard" ||
      effLow.contains "exile this permanent from your graveyard" ||
      (effLow.contains "this card and " && effLow.contains "from your graveyard"))
  let effHandZone : Bool :=
    effLow.contains "this card from your hand" ||
    effLow.contains "put this permanent from your hand" ||
    effLow.contains "discard this permanent from your hand" ||
    effLow.contains "exile this permanent from your hand" ||
    effLow.contains "reveal this permanent from your hand"
  let effCmdZone : Bool :=
    !cost.items.contains .tapSelf && !cost.sacrificeSource &&
      (effLow.contains "this card onto the battlefield from the command zone" ||
       effLow.contains "this permanent onto the battlefield from the command zone" ||
       effLow.contains "this creature onto the battlefield from the command zone" ||
       effLow.contains "this card from the command zone" ||
       effLow.contains "this permanent from the command zone")
  let activeZones :=
    if lbl? == some .forecast then #[.hand]
    else restr.extraZones?.getD
      (if effGyOrExile then #[.graveyard, .exile]
       else if effGyZone then #[.graveyard]
       else if effHandZone then #[.hand]
       else if effCmdZone then #[.command]
       else inferActiveZonesFromCost cost costNorm)

  match lbl? with
  | some .powerUp =>
    tag? := some .powerUp
    if lifetimeLimit?.isNone then lifetimeLimit? := some 1
  | some .exhaust =>
    tag? := some .exhaust
    if lifetimeLimit?.isNone then lifetimeLimit? := some 1
  | some .boast =>
    tag? := some .boast
    if turnLimit?.isNone then turnLimit? := some 1
    condition? := conjoinCond? condition? ActivatedAbility.condSourceAttackedThisTurn
  | some .forecast =>
    tag? := some .forecast
    if turnLimit?.isNone then turnLimit? := some 1
    condition? := conjoinCond? condition? (.all #[.isYourTurn, .duringStep .upkeep])
  | some .solved =>
    -- CR 702.169d / 720.3c: "Solved — [Activated]" means "[Activated]. Activate only if this Case is solved."
    condition? := conjoinCond? condition? (Condition.thisMatches (.hasDesignation .solved))
  | _ => pure ()

  return some {
    cost
    effect := eff
    timing
    activeZones
    turnLimit?
    lifetimeLimit?
    condition?
    costReductions := restr.costReductions
    tag?
    anyPlayerCanActivate := restr.anyPlayerCanActivate
    opponentsOnlyCanActivate := restr.opponentsOnlyCanActivate
    xCantBeZero := restr.xCantBeZero
    cantBeCopied := restr.cantBeCopied
    convokeCreatures := restr.convokeCreatures
    spendOnlyChosenColor := restr.spendOnlyChosenColor
    spendOnlyColorOnX? := restr.spendOnlyColorOnX?
  }

/-- Stage-4c compositional parser for `TriggeredAbility` lines (CR 113.3c / 603 / 715.2b),
including Saga chapters (`I, II — ...`), mechanic labels (`Mardu —`, `Jeskai —`, `Eminence —`),
all trigger headers via `parseTriggerClauses`, and compositional effect bodies. -/
partial def parseTriggeredAbilityComp (raw : String) (cardName : String := "")
    (isCreatureSource : Bool := false) :
    Option (Array TriggeredAbility) := Id.run do
  let pre := (preprocessOracleLine raw).trimAscii.copy
  if pre.isEmpty then return none
  let qp := mkQuotedParsers ()

  -- 1. Saga chapter lines (`"I — ..."`, `"I, II — ..."`, `"III — ..."`) (CR 715.2b)
  if let some (roman, body) := parseChapterHeader pre then
    let (_, bodyClean) := extractLeadingLabel body
    if let some eff := parseCompositionalEffect qp bodyClean { cardName, isTrigger := true, isCreatureSource } then
      return some #[TriggeredAbility.sagaChapters (parseChapterNumbers roman) eff]

  -- 2. Extract optional mechanic label (`Mardu —`, `Jeskai —`, `Eminence —`, `Threshold —`, `Corrupted —`, `To solve —`)
  let (lbl?, body0) := extractLeadingLabel pre
  -- CR 702.178a / 702.186a: `Max speed — [Ability]` and `∞ — [Ability]` are static abilities
  -- (parsed by `StaticGrammar`), not triggered abilities.
  if lbl? == some .infinity || lbl? == some .maxSpeed then return none
  if lbl? == some .toSolve then
    if let some solveCond := parseStaticCondition? body0 cardName then
      return some #[{
        word := .at
        pattern := TriggerPattern.stepYourEndStep
        interveningIf? := some (.all #[solveCond, .not (Condition.thisMatches (.hasDesignation .solved))])
        effect := { body := .permanent (.setDesignation .this .solved true) }
      }]
    return none
  let hdrs := parseTriggerClauses body0 cardName
  if hdrs.isEmpty then return none

  let mut out : Array TriggeredAbility := #[]
  for hdr in hdrs do
    let trigRole? := triggerPlayerRoleOf hdr.pattern
    let initSubj? : Option ObjectExpr :=
      match hdr.interveningIf? with
      | some (.exists oe@(.linkedExile _)) => some oe
      | some (.exists (.inZones _ (.isKind .exiledWithSource))) => some (.linkedExile .this)
      | some (.exists (.inZones _ (.all ps))) =>
        if ps.contains (.isKind .exiledWithSource) then some (.linkedExile .this)
        else if condMentionsThis (.exists (.inZones .battlefield (.all ps))) then some .this else none
      | some c => if condMentionsThis c then some .this else none
      | none => none
    let diffThresh? : Option Int :=
      match hdr.interveningIf? with
      | some (.cmp .lt (.playerMetric .handSize .you) (.const n)) => some n
      | _ => none
    let initCmpDiff? : Option (ValueExpr × ValueExpr) :=
      match hdr.interveningIf? with
      | some (.cmp .lt a b) => some (b, a)
      | some (.cmp .gt a b) => some (a, b)
      | _ => none
    let some eff0 := parseCompositionalEffect qp hdr.effectText {
      cardName
      isTrigger := true
      isSelfTrigger := isSelfTriggerPattern hdr.pattern
      isCreatureSource
      initTriggerPlayerRole? := trigRole?
      attachedHostCtx := isAttachedHostTriggerPattern hdr.pattern
      initLastSubject? := initSubj?
      diffThreshold? := diffThresh?
      initLastCmpDiff? := initCmpDiff?
    } | return none
    let mut zones := hdr.activeZones
    let mut interv? := hdr.interveningIf?
    let mut eff := eff0
    -- On `"Whenever you cast a spell that targets one or more <pred>, those creatures ..."`,
    -- `"those creatures"` refers to the targeted objects of the triggering spell, not the spell itself.
    match hdr.pattern, eff.body with
    | .castSpell _ _ _ _ _ _ (some (.object tgtFilter)) .., .installEffect (.applyContinuous dur .triggerSubject mod) =>
      if (lower hdr.effectText).contains "those creatures" then
        eff := { eff with body := .installEffect (.applyContinuous dur (.filter (.targetsOf .triggerSubject) tgtFilter.pred) mod) }
    | _, _ => pure ()
    -- On a non-self dies trigger targeting another card in a graveyard (`Puca's Covenant`),
    -- `"another target ... from your graveyard"` means other than the dying creature (`triggerSubject`),
    -- not other than this permanent on the battlefield.
    -- On an any-player cast-spell trigger (`The Lord of Pain`), `"another target player"` means
    -- a player other than the spell's caster (`triggerPlayer .actor`), not other than you.
    if !isSelfTriggerPattern hdr.pattern then
      match hdr.pattern with
      | .zoneChange _ _ (.ofZone .graveyard) .. =>
        let patchedSlots := eff.targets.slots.map fun sl =>
          match sl.domain with
          | .object zs pred =>
            if zs.zones.contains .graveyard then
              let pred' := ({ onObjectPred := fun | .otherThan .this => .otherThan .triggerSubject | p => p } : ExprTransform).mapObjectPred pred
              { sl with domain := .object zs pred' }
            else sl
          | _ => sl
        eff := { eff with targets := { eff.targets with slots := patchedSlots } }
      | .castSpell { relation := .anyPlayer, pred := .any } .. =>
        let patchedSlots := eff.targets.slots.map fun sl =>
          match sl.domain with
          | .player { relation := .anyPlayer, pred := .not (.matchesExpr .you) } =>
            { sl with domain := .player { relation := .anyPlayer, pred := .not (.matchesExpr (.triggerPlayer .actor)) } }
          | _ => sl
        eff := { eff with targets := { eff.targets with slots := patchedSlots } }
      | _ => pure ()
    -- On `"When this creature dies, you may exile it ..."` (`Lamplight Phoenix`), the dead card is in
    -- its owner's graveyard, not on the battlefield.
    if isSelfTriggerPattern hdr.pattern then
      match hdr.pattern with
      | .zoneChange (.sameAs .this) (.inZones zFrom) (.inZones zTo) .. =>
        if zFrom.zones.contains .battlefield && zTo.zones.contains .graveyard then
          let fixCost (c : CostSpec) : CostSpec :=
            { c with items := c.items.map fun
                | .exile cnt zs .self rev =>
                  if zs == .battlefield then .exile cnt .yourGraveyard .self rev
                  else .exile cnt zs .self rev
                | other => other }
          let tr : AstTransform := {
            onInstrPost := fun
              | .optional w (some c) y n mt => .optional w (some (fixCost c)) y n mt
              | other => other
          }
          eff := { eff with body := tr.mapInstruction eff.body }
      | _ => pure ()
    -- On `"if it had one or more <kind> counters on it, ... that many / that much"` (`Oft-Nabbed Goat`),
    -- resolve `.eventAmount` to the checked counter count on the triggering object.
    let findIntervCounterVal? : Condition → Option ValueExpr
      | .cmp .ge (.counterCount k? obj) (.const _) => some (.counterCount k? obj)
      | .all cs => cs.findSome? fun | .cmp .ge (.counterCount k? obj) (.const _) => some (.counterCount k? obj) | _ => none
      | _ => none
    if let some ctrV := interv?.bind findIntervCounterVal? then
      let tr : AstTransform := {
        expr := { onValueExpr := fun | .eventAmount => ctrV | other => other }
      }
      eff := { eff with body := tr.mapInstruction eff.body }
    -- On `"if you sacrificed one or more <pred> this turn, ... that much / that many"` (`Sawblade Skinripper`),
    -- resolve `.eventAmount` to `.countSacrificedThisTurn whoExpr pred false`.
    let mkSacVal (who : PlayerFilter) (pred : ObjectPred) : ValueExpr :=
      let whoExpr : PlayerExpr := if who == .you then .you else .matching who.relation who.pred
      .countSacrificedThisTurn whoExpr pred false
    let findIntervSacrificedVal? : Condition → Option ValueExpr
      | .turnHistory (.eventOccurredThisTurn who (.sacrificedPermanent pred)) => some (mkSacVal who pred)
      | .all cs => cs.findSome? fun
          | .turnHistory (.eventOccurredThisTurn who (.sacrificedPermanent pred)) => some (mkSacVal who pred)
          | _ => none
      | _ => none
    if let some sacV := interv?.bind findIntervSacrificedVal? then
      let tr : AstTransform := {
        expr := { onValueExpr := fun | .eventAmount => sacV | other => other }
      }
      eff := { eff with body := tr.mapInstruction eff.body }
    -- On `"if one or more <pred> died this turn, ... that much / that many"` (`Feast of the Victorious Dead`),
    -- resolve `.eventAmount` to `.countTurnEvents .died who pred`.
    let findIntervDiedVal? : Condition → Option ValueExpr
      | .turnHistory (.eventOccurredThisTurn who (.permanentDied pred _)) => some (.countTurnEvents .died who pred)
      | .all cs => cs.findSome? fun
          | .turnHistory (.eventOccurredThisTurn who (.permanentDied pred _)) => some (.countTurnEvents .died who pred)
          | _ => none
      | _ => none
    if let some diedV := interv?.bind findIntervDiedVal? then
      let tr : AstTransform := {
        expr := { onValueExpr := fun | .eventAmount => diedV | other => other }
      }
      eff := { eff with body := tr.mapInstruction eff.body }
    -- On `"if you gained life this turn, ... that many"` (`Lathiel, the Bounteous Dawn`),
    -- resolve `.eventAmount` in both `eff.body` and `eff.targets` (e.g. `division?`) to `.playerMetric .lifeGainedThisTurn .you`.
    let findIntervLifeGainedVal? : Condition → Option ValueExpr
      | .turnHistory (.eventOccurredThisTurn who (.gainedLife _)) =>
        let whoExpr : PlayerExpr := if who == .you then .you else .matching who.relation who.pred
        some (.playerMetric .lifeGainedThisTurn whoExpr)
      | .all cs => cs.findSome? fun
          | .turnHistory (.eventOccurredThisTurn who (.gainedLife _)) =>
            let whoExpr : PlayerExpr := if who == .you then .you else .matching who.relation who.pred
            some (.playerMetric .lifeGainedThisTurn whoExpr)
          | _ => none
      | _ => none
    if let some lgV := interv?.bind findIntervLifeGainedVal? then
      let tr : AstTransform := {
        expr := { onValueExpr := fun | .eventAmount => lgV | other => other }
      }
      eff := { eff with targets := tr.mapTargetSpec eff.targets, body := tr.mapInstruction eff.body }
    -- On `"if ... and you control a prime number of <lands>, ... put that many +1/+1 counters"` (`Zimone, All-Questioning`),
    -- `"that many"` refers to the prime-checked count expression from the intervening-if condition.
    let findPrimeVal? : Condition → Option ValueExpr
      | .isPrime v => some v
      | .all cs => cs.findSome? fun | .isPrime v => some v | _ => none
      | _ => none
    if let some primeV := interv?.bind findPrimeVal? then
      let tr : AstTransform := {
        expr := { onValueExpr := fun | .eventAmount => primeV | other => other }
      }
      eff := { eff with body := tr.mapInstruction eff.body }
    -- On `"Whenever you cast a spell with one or more targets, ... that many"` (`Voracious Bibliophile`),
    -- resolve `.eventAmount` to `.targetCountOf .triggerSubject`.
    if match hdr.pattern with | .castSpell (requireTargets := true) .. => true | _ => false then
      let tr : AstTransform := {
        expr := { onValueExpr := fun | .eventAmount => .targetCountOf .triggerSubject | other => other }
      }
      eff := { eff with body := tr.mapInstruction eff.body }
    -- Fold `chosenAnchorIs` intervening-if onto `effect.body` for round-trip parity with `Core.lean`.
    match interv? with
    | some cond@(.exists (.filter .this (.chosenAnchorIs _))) =>
      eff := { eff with body := .ifCond cond eff.body .noop }
      interv? := none
    | _ => pure ()
    let mut pat := hdr.pattern
    match lbl? with
    | some .eminence =>
      if !zones.contains .command then zones := zones.push .command
    | some .solved =>
      -- CR 702.169c / 720.3c: "Solved — [Triggered]" means "[Triggered]. This ability triggers only if this Case is solved."
      let solvedCond := Condition.thisMatches (.hasDesignation .solved)
      match pat with
      | .whenCond _ c => if c != solvedCond then pat := .whenCond pat solvedCond
      | _ => pat := .whenCond pat solvedCond
    | some (.anchor name) =>
      let anchorCond := Condition.exists (.filter .this (.chosenAnchorIs name))
      eff := { eff with body := .ifCond anchorCond eff.body .noop }
    | _ => pure ()
    out := out.push {
      word := hdr.word
      pattern := pat
      grouping := hdr.grouping
      interveningIf? := interv?
      activeZones := zones
      limit := hdr.limit
      effect := eff
    }
  return some out

end

/-- Parse an arbitrary one-shot spell/ability `Effect` using the fully-tied
Stage-4b/4c compositional grammar. -/
def parseEffectComp (raw : String) (cardName : String := "") (isTrigger : Bool := false)
    (isSpell : Bool := false) :
    Option Effect :=
  parseCompositionalEffect (mkQuotedParsers ()) raw { cardName, isTrigger, isSpell }

end Mtg.Engine.Parser
