import Std.Data.HashMap
import Mtg.Engine.Card.Parser.ExprConditionGeneral

/-!
# Stage-4 Condition Grammar (`ExprCondition`)

Decoupled general (`ExprConditionGeneral`), static-ability, and discourse-aware
instruction `Condition` parsers behind the unified `parseConditionWith` entry
point.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-- Mode selector for the unified `parseConditionWith` parser. -/
inductive ConditionMode where
  | general
  | static
  | instr
deriving DecidableEq, Inhabited, BEq

/-- Parameter record for the unified `parseConditionWith` parser, consolidating
general, static-ability, and discourse-aware instruction condition parsing into
a single parameterized grammar. -/
structure CondParseOpts where
  mode : ConditionMode := .general
  cardName : String := ""
  lastActionVar? : Option VarId := none
  lastSubject? : Option ObjectExpr := none
  lastPlayer? : Option PlayerExpr := none
  triggerPlayerRole? : Option PlayerExpr := none
  isTrigger : Bool := false
  isSelfTrigger : Bool := false
  parseObj? : String → Option ObjectExpr := fun _ => none
  parsePlayer? : String → Option PlayerExpr := fun _ => none
  parsePossessivePlayer? : String → Option PlayerExpr := fun _ => none
  resolveStepMetric? : String → Option ValueExpr := fun _ => none

private def condTargetsCreaturePred (pred : ObjectPred) : Condition :=
  .all #[.exists (.target 0), .forAll (.target 0) (.all #[.hasType .creature, pred])]

private def staticExactCondMap : Std.HashMap String Condition :=
  Std.HashMap.ofList [
    ("you control a legendary creature", .exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you]))),
    ("you control a legendary", .exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you]))),
    ("you control an equipment", .exists (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .controlledBy .you]))),
    ("you control a planeswalker", .exists (.inZones .battlefield (.all #[.hasType .planeswalker, .controlledBy .you]))),
    ("you control a commander", .exists (.inZones .battlefield (.all #[.isCommander, .controlledBy .you]))),
    ("you control your commander", .exists (.inZones .battlefield (.all #[.isCommander, .controlledBy .you, .ownedBy .you]))),
    ("you control enchanted creature", .exists (.filter .attachedHost (.controlledBy .you))),
    ("you control enchanted permanent", .exists (.filter .attachedHost (.controlledBy .you))),
    ("you control two or more other lands", .cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you]))) (.const 2)),
    ("you control two or fewer other lands", .cmp .le (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you]))) (.const 2)),
    ("a creature died this turn", .turnHistory (.eventOccurredThisTurn .any (.permanentDied (.hasType .creature)))),
    ("you've cast a noncreature spell this turn", .turnHistory (.eventOccurredThisTurn .you (.castSpell (.not (.hasType .creature))))),
    ("an opponent has cast a spell this turn", .turnHistory (.eventOccurredThisTurn .opponent (.castSpell .anyObject))),
    ("an opponent was dealt noncombat damage this turn", .turnHistory (.eventOccurredThisTurn .opponent (.dealtDamage false true))),
    ("you have an enduring story", .playerPred .you (.hasDesignation .enduringStory)),
    ("it targets a creature that was dealt damage this turn", condTargetsCreaturePred (.history .wasDealtDamageThisTurn)),
    ("it targets a tapped creature", condTargetsCreaturePred (.tapped true)),
    ("it targets an attacking nontoken creature", condTargetsCreaturePred (.all #[.combatRole .attacking, .isToken false])),
    ("it targets an attacking creature", condTargetsCreaturePred (.combatRole .attacking)),
    ("there is a creature card in your graveyard", .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isKind .card, .hasType .creature]))) (.const 1)),
    ("you've scried or surveilled this turn", condScriedOrSurveilled),
    ("you've scried this turn or you've surveilled this turn", condScriedOrSurveilled),
    ("they haven't dealt combat damage yet", .not (.exists (.filter .this (.history (.dealtDamageThisTurn true none false))))),
    ("it hasn't dealt combat damage yet", .not (.exists (.filter .this (.history (.dealtDamageThisTurn true none false))))),
    ("they haven't dealt damage yet", .not (.exists (.filter .this (.history (.dealtDamageThisTurn false none false))))),
    ("it hasn't dealt damage yet", .not (.exists (.filter .this (.history (.dealtDamageThisTurn false none false))))),
    ("this permanent hasn't dealt damage yet", .not (.exists (.filter .this (.history (.dealtDamageThisTurn false none false))))),
    ("this creature hasn't dealt damage yet", .not (.exists (.filter .this (.history (.dealtDamageThisTurn false none false))))),
    ("this has a shield counter on it", .exists (.filter .this (.counterCount (some .shield) .ge (.const 1)))),
    ("this permanent has a shield counter on it", .exists (.filter .this (.counterCount (some .shield) .ge (.const 1)))),
    ("its power is 1 or less", .forAll .this (.stat .power .le (.const 1))),
    ("this permanent's power is 1 or less", .forAll .this (.stat .power .le (.const 1))),
    ("this permanent isn't on the battlefield", .not (.exists (.inZones .battlefield (.sameAs .this)))),
    ("this planeswalker isn't on the battlefield", .not (.exists (.inZones .battlefield (.sameAs .this)))),
    ("this creature isn't on the battlefield", .not (.exists (.inZones .battlefield (.sameAs .this)))),
    ("this card isn't on the battlefield", .not (.exists (.inZones .battlefield (.sameAs .this)))),
    ("this permanent is suspected", Condition.thisMatches (.hasDesignation .suspected)),
    ("this creature is suspected", Condition.thisMatches (.hasDesignation .suspected)),
    ("it's not suspected", .not (Condition.thisMatches (.hasDesignation .suspected))),
    ("this permanent isn't suspected", .not (Condition.thisMatches (.hasDesignation .suspected))),
    ("this creature isn't suspected", .not (Condition.thisMatches (.hasDesignation .suspected))),
    ("it was attacking or blocking alone", .exists (.filter .this (.any #[.combatRole .attackingAlone, .combatRole .blockingAlone])))
  ]

/-- Static-mode canonical shortcuts (preserving `StaticAbility.cond*` canonical shapes). -/
private def parseStaticModeCondition? (recCond : String → Option Condition) (s0 : String) :
    Option Condition := Id.run do
  let slS := LowerSlice.of s0
  if let some c := staticExactCondMap.get? slS.low then
    return some c
  if let some rest := (slS.dropPrefixLow? "its power is ").orElse
      (fun _ => (slS.dropPrefixLow? "this permanent's power is ").orElse
        (fun _ => slS.dropPrefixLow? "this creature's power is ")) then
    if lower rest == "even" then
      return some (.forAll .this (.statParity .power .even))
    if lower rest == "odd" then
      return some (.forAll .this (.statParity .power .odd))
    if let some nStr := dropSuffixCI? rest " or less" then
      if let some n := parseNatWord? nStr then
        return some (.forAll .this (.stat .power .le (.const (Int.ofNat n))))
    if let some nStr := dropSuffixCI? rest " or greater" then
      if let some n := parseNatWord? nStr then
        return some (.forAll .this (.stat .power .ge (.const (Int.ofNat n))))
  if let some rest := slS.dropPrefixLow? "you control " then
    let rSl := LowerSlice.of rest
    if let some nStr := rSl.dropSuffixLow? " or more basic lands" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.hasSupertype .basic, .hasType .land, .controlledBy .you]))) (.const n))
    if let some nStr := rSl.dropSuffixLow? " or more other lands" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you]))) (.const n))
    if let some nStr := rSl.dropSuffixLow? " or fewer other lands" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .le (.aggregate .count .one (.inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you]))) (.const n))
    if let some subStr := rSl.dropPrefixLow? "another " then
      if let some sub := CardSubtype.ofOracle? subStr then
        return some (.exists (.inZones .battlefield (.all #[.otherThan .this, .hasSubtype (.literal sub), .controlledBy .you])))
    if rSl.low.contains " or " then
      if let some subs := parseOrSubtypes? rest then
        if subs.size ≥ 2 && subs.all (·.kind == .land) then
          let subPred : ObjectPred := .any (subs.map fun st => .hasSubtype (.literal st))
          return some (.exists (.inZones .battlefield (.all #[.hasType .land, subPred, .controlledBy .you])))
    let afterArt := (rSl.dropPrefixLow? "an ").orElse (fun _ => rSl.dropPrefixLow? "a ") |>.getD rest
    if let some sub := CardSubtype.ofOracle? afterArt then
      return some (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal sub), .controlledBy .you])))
    if let some np := parseNounPhrase (rest ++ " you control") then
      return some (.exists np.filter.toExpr)
    if let some (a, b) := rSl.splitFirstLow? " or " then
      match recCond ("you control " ++ a), recCond ("you control " ++ b) with
      | some c1, some c2 => return some (.any #[c1, c2])
      | _, _ => pure ()
  if let some rest := slS.dropPrefixLow? "your opponents control " then
    if let some (cntStr, npStr) := splitFirstCI? rest " or more " then
      if let some n := parseNatWord? cntStr then
        if let some np := parseNounPhrase (npStr ++ " your opponents control") then
          return some (.cmp .ge (.aggregate .count .one np.filter.toExpr) (.const n))
  if let some rest := slS.dropPrefixLow? "there are " then
    let rSl := LowerSlice.of rest
    if let some nStr := rSl.dropSuffixLow? " or more creature cards in your graveyard" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.hasType .creature, .isKind .card]))) (.const n))
    if let some nStr := rSl.dropSuffixLow? " or more other cards in your graveyard" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.otherThan .this))) (.const n))
    if let some nStr := rSl.dropSuffixLow? " or more cards in your graveyard" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.playerMetric .graveyardSize .you) (.const n))
    if let some nStr := rSl.dropSuffixLow? " or more lore counters among sagas you control" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.aggregate .sum (.counterCount (some .lore)) (.inZones .battlefield (.all #[.hasSubtype (.literal .saga), .controlledBy .you]))) (.const n))
    for exSfx in #[" or more cards exiled with this permanent", " or more cards exiled with this artifact",
                   " or more cards exiled with this creature", " or more cards exiled with this enchantment",
                   " or more cards exiled with this"] do
      if let some nStr := rSl.dropSuffixLow? exSfx then
        if let some n := parseNatWord? nStr then
          return some (.cmp .ge (.aggregate .count .one (.linkedExile .this)) (.const (Int.ofNat n)))
  if let some rest := slS.dropPrefixLow? "an opponent lost " then
    if let some nStr := dropSuffixCI? rest " or more life this turn" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.playerMetric .one (.matching .opponent (.metric .lifeLostThisTurn .ge (.const (Int.ofNat n))))) (.const 1))
  if let some rest := slS.dropPrefixLow? "an opponent has " then
    if let some nStr := dropSuffixCI? rest " or more poison counters" then
      if let some n := parseNatWord? nStr then
        return some (.playerPred (.matching .opponent (.metric .poisonCounters .ge (.const n))) .any)
  for pfx in #["she wasn't ", "he wasn't ", "it wasn't ", "she was not ", "he was not ", "it was not "] do
    if let some predStr := slS.dropPrefixLow? pfx then
      if let some np := parseNounPhrase predStr then
        return some (.not (.exists (.filter .this np.filter.pred)))
  for pfx in #["she was ", "he was ", "it was "] do
    if let some predStr := slS.dropPrefixLow? pfx then
      let pl := lower predStr
      if pl != "enchanted or equipped" && pl != "equipped or enchanted" then
        if let some np := parseNounPhrase predStr then
          return some (.exists (.filter .this np.filter.pred))
  return none

@[noinline] private def parseInstrStepAndRoleCondA? (opts : CondParseOpts)
    (recCond : String → Option Condition) (slI : LowerSlice) (stepVar : VarId)
    (actorP : PlayerExpr) : Option Condition := Id.run do
  let l := slI.low
  if l == "not" || l == "not " || l == "not (you do)" || l == "you don't" ||
      l == "no life is lost this way" || l == "no life was lost this way" then
    return some (.not (.stepSucceeded stepVar))
  if l == "a player does" || l == "an opponent does" then
    return some (.stepSucceeded stepVar)
  if let some boundStr := slI.dropPrefixLow? "the total power of those objects is " then
    if let some (op, v) := parseCmpBound? boundStr then
      return some (.cmp op (.aggregate .sum (.stat .power) (.stepObjects stepVar)) v)
  if let some inner := slI.dropPrefixLow? "not (" then
    if let some core := dropSuffixCI? inner ")" then
      if let some c := recCond core then
        return some (.not c)
  if l == "another creature died this turn" then
    match opts.lastSubject? with
    | some (.target i) =>
      return some (.turnHistory (.eventOccurredThisTurn .any (.permanentDied (.all #[.otherThan (.target i), .hasType .creature]))))
    | _ => pure ()
  if l == "that card is still on top of your library" || l == "it is still on top of your library" ||
      l == "it's still on top of your library" then
    return some (.exists (.filter (.topOfLibrary .you (.const 1)) (.sameAs (.stepVar stepVar))))
  if let some restOpp := (slI.dropPrefixLow? "the player is your opponent and has ").orElse
      (fun _ => slI.dropPrefixLow? "that player is your opponent and has ") then
    if let some nStr := dropSuffixCI? restOpp " or more cards in hand" then
      if let some n := parseNatWord? nStr then
        return some (.all #[
          .playerPred actorP (.matchesExpr .opponents),
          .cmp .ge (.playerMetric .handSize actorP) (.const (Int.ofNat n))
        ])
  if l == "the player is your opponent" || l == "that player is your opponent" ||
      l == "that player is each opponent" || l == "that player is an opponent" then
    return some (.playerPred actorP (.matchesExpr .opponents))
  if let some lifeRest := (slI.dropPrefixLow? "that player has ").orElse
      (fun _ => slI.dropPrefixLow? "that opponent has ") then
    if let some boundStr := dropSuffixCI? lifeRest " life" then
      if let some (op, v) := parseCmpBound? boundStr then
        return some (.cmp op (.playerMetric .life actorP) v)
  if let some lifeRest := (slI.dropPrefixLow? "that player's life total is ").orElse
      (fun _ => slI.dropPrefixLow? "that opponent's life total is ") then
    if let some (op, v) := parseCmpBound? lifeRest then
      return some (.cmp op (.playerMetric .life actorP) v)
  if let some putCtrRest := slI.dropPrefixLow? "you put " then
    if let some (nPart, tailCtr) := splitFirstUnquotedCI? putCtrRest " or more " then
      let tLow := lower tailCtr
      if tLow.contains "counter" && tLow.endsWith " this way" then
        if let some n := parseNatWord? nPart then
          return some (.cmp .ge (.stepMetric .countersChanged stepVar) (.const (Int.ofNat n)))
  if let some (nPart, tailCtr) := slI.splitFirstLow? " or more " then
    let tLow := lower tailCtr
    if tLow.contains "counter" && (tLow.endsWith " are moved this way" || tLow.endsWith " were moved this way") then
      if let some n := parseNatWord? nPart then
        return some (.cmp .ge (.stepMetric .countersChanged stepVar) (.const (Int.ofNat n)))
  if l == "it attacked this turn" || l == "that creature attacked this turn" || l == "that permanent attacked this turn" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.all #[.exists subj, .forAll subj (.history .attackedThisTurn)])
  if l == "it's attacking a battle" || l == "it is attacking a battle" ||
      l == "that creature is attacking a battle" || l == "that permanent is attacking a battle" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.exists (.filter subj (.combatRole .attackingBattle)))
  if l == "an opponent protects it" || l == "it's protected by an opponent" ||
      l == "it is protected by an opponent" || l == "that battle is protected by an opponent" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.exists (.filter subj (.protectedBy .opponent)))
  if l == "it was dealt excess damage this turn" || l == "that creature was dealt excess damage this turn" ||
      l == "that permanent was dealt excess damage this turn" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.all #[.exists subj, .forAll subj (.history .wasDealtExcessDamageThisTurn)])
  if l == "it was activated this turn" || l == "that permanent was activated this turn" ||
      l == "that planeswalker was activated this turn" || l == "that creature was activated this turn" ||
      l == "that artifact was activated this turn" || l == "that land was activated this turn" ||
      l == "that enchantment was activated this turn" || l == "that battle was activated this turn" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.all #[.exists subj, .forAll subj (.history .activatedThisTurn)])
  if l == "it wasn't activated this turn" || l == "it was not activated this turn" ||
      l == "that permanent wasn't activated this turn" || l == "that permanent was not activated this turn" ||
      l == "that planeswalker wasn't activated this turn" || l == "that planeswalker was not activated this turn" ||
      l == "that creature wasn't activated this turn" || l == "that creature was not activated this turn" ||
      l == "that artifact wasn't activated this turn" || l == "that artifact was not activated this turn" ||
      l == "that land wasn't activated this turn" || l == "that land was not activated this turn" ||
      l == "that enchantment wasn't activated this turn" || l == "that enchantment was not activated this turn" ||
      l == "that battle wasn't activated this turn" || l == "that battle was not activated this turn" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    if subj == .this then
      return some (.not (.all #[.exists .this, .forAll .this (.history .activatedThisTurn)]))
    else
      return some (.all #[.exists subj, .forAll subj (.not (.history .activatedThisTurn))])
  if l == "that land had a nonbasic land type" || l == "that land has a nonbasic land type" ||
      l == "that permanent had a nonbasic land type" then
    return some (.exists (.filter .costPaidObjects .hasNonbasicLandType))
  if l == "that land didn't have a nonbasic land type" || l == "that land did not have a nonbasic land type" then
    return some (.not (.exists (.filter .costPaidObjects .hasNonbasicLandType)))
  if l == "another opponent controls one or more nonland permanents that spell could target" then
    return some (.exists (.inZones .battlefield (.all #[.not (.hasType .land), .couldBeTargetedByTriggerSpell true])))
  if l == "it was dealt damage this turn" || l == "that creature was dealt damage this turn" || l == "that permanent was dealt damage this turn" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.all #[.exists subj, .forAll subj (.history .wasDealtDamageThisTurn)])
  if l == "it wasn't dealt damage this turn" || l == "it was not dealt damage this turn" ||
      l == "that creature wasn't dealt damage this turn" || l == "that creature was not dealt damage this turn" ||
      l == "that permanent wasn't dealt damage this turn" || l == "that permanent was not dealt damage this turn" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.all #[.exists subj, .forAll subj (.not (.history .wasDealtDamageThisTurn))])
  if l == "that creature was cast for its warp cost" || l == "that permanent was cast for its warp cost" ||
      l == "it was cast for its warp cost" || l == "that creature's warp cost was paid" then
    let subj := (opts.parseObj? "that creature").orElse (fun _ => opts.lastSubject?) |>.getD .this
    let objRef : ObjectRef := match subj with
      | .target i => .target i
      | .triggerSubject => .triggerSubject
      | .stepObjects v => .stepVar v
      | _ => .this
    return some (.castPred (.warpPaid objRef))
  if l == "that spell was cast for its freerunning cost" ||
      l == "that creature was cast for its freerunning cost" ||
      l == "that permanent was cast for its freerunning cost" ||
      l == "that spell's freerunning cost was paid" ||
      l == "that creature's freerunning cost was paid" ||
      l == "that permanent's freerunning cost was paid" then
    let subj :=
      (if l.startsWith "that spell" then opts.parseObj? "that spell"
       else opts.parseObj? "that creature").orElse (fun _ => opts.lastSubject?) |>.getD .this
    let objRef : ObjectRef := match subj with
      | .target i => .target i
      | .triggerSubject => .triggerSubject
      | .stepObjects v => .stepVar v
      | _ => .this
    return some (.castPred (.freerunningPaid objRef))
  if l == "that spell was cast for its surge cost" ||
      l == "that creature was cast for its surge cost" ||
      l == "that permanent was cast for its surge cost" ||
      l == "that spell's surge cost was paid" ||
      l == "that creature's surge cost was paid" ||
      l == "that permanent's surge cost was paid" then
    let subj :=
      (if l.startsWith "that spell" then opts.parseObj? "that spell"
       else opts.parseObj? "that creature").orElse (fun _ => opts.lastSubject?) |>.getD .this
    let objRef : ObjectRef := match subj with
      | .target i => .target i
      | .triggerSubject => .triggerSubject
      | .stepObjects v => .stepVar v
      | _ => .this
    return some (.castPred (.surgePaid objRef))
  if l == "that spell was cast for its prowl cost" ||
      l == "that creature was cast for its prowl cost" ||
      l == "that permanent was cast for its prowl cost" ||
      l == "that spell's prowl cost was paid" ||
      l == "that creature's prowl cost was paid" ||
      l == "that permanent's prowl cost was paid" then
    let subj :=
      (if l.startsWith "that spell" then opts.parseObj? "that spell"
       else opts.parseObj? "that creature").orElse (fun _ => opts.lastSubject?) |>.getD .this
    let objRef : ObjectRef := match subj with
      | .target i => .target i
      | .triggerSubject => .triggerSubject
      | .stepObjects v => .stepVar v
      | _ => .this
    return some (.castPred (.prowlPaid objRef))
  if l == "that spell was cast for its emerge cost" ||
      l == "that creature was cast for its emerge cost" ||
      l == "that permanent was cast for its emerge cost" ||
      l == "that spell's emerge cost was paid" ||
      l == "that creature's emerge cost was paid" ||
      l == "that permanent's emerge cost was paid" ||
      l == "that creature emerged" ||
      l == "that permanent emerged" then
    let subj :=
      (if l.startsWith "that spell" then opts.parseObj? "that spell"
       else opts.parseObj? "that creature").orElse (fun _ => opts.lastSubject?) |>.getD .this
    let objRef : ObjectRef := match subj with
      | .target i => .target i
      | .triggerSubject => .triggerSubject
      | .stepObjects v => .stepVar v
      | _ => .this
    return some (.castPred (.emergePaid objRef))
  if l == "that spell was cast using its jump-start ability" ||
      l == "that card was cast using its jump-start ability" ||
      l == "that spell was cast using jump-start" then
    let subj :=
      (opts.parseObj? "that spell").orElse (fun _ => opts.lastSubject?) |>.getD .this
    let objRef : ObjectRef := match subj with
      | .target i => .target i
      | .triggerSubject => .triggerSubject
      | .stepObjects v => .stepVar v
      | _ => .this
    return some (.castPred (.jumpStartPaid objRef))
  if l == "the amount of mana spent to cast it was less than its mana value" ||
      l == "the amount of mana spent to cast that spell was less than its mana value" ||
      l == "the amount of mana spent to cast that object was less than its mana value" ||
      l == "the amount of mana spent to cast that object is less than that object's mana value" ||
      l == "mana spent to cast that object is less than that object's mana value" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger then .triggerSubject else .this)
    return some (.cmp .lt (.manaSpent subj false) (.objectStat .manaValue subj))
  if l == "it's attacking" || l == "this permanent is attacking" || l == "this creature is attacking" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.exists (.filter subj (.combatRole .attacking)))
  if l == "it's face down" || l == "it is face down" ||
      l == "that creature is face down" || l == "that permanent is face down" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.exists (.filter subj (.isFaceDown true)))
  if l == "it isn't face down" || l == "it is not face down" || l == "it's face up" || l == "it is face up" ||
      l == "that creature isn't face down" || l == "that permanent isn't face down" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.exists (.filter subj (.isFaceDown false)))
  if l == "it's renowned" || l == "it is renowned" ||
      l == "that creature is renowned" || l == "that permanent is renowned" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.all #[.exists subj, .forAll subj (.hasDesignation .renowned)])
  if l == "it isn't renowned" || l == "it is not renowned" || l == "it's not renowned" ||
      l == "that creature isn't renowned" || l == "that creature is not renowned" ||
      l == "that permanent isn't renowned" || l == "that permanent is not renowned" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
    return some (.not (.all #[.exists subj, .forAll subj (.hasDesignation .renowned)]))
  if l == "that creature is attacking" || l == "that permanent is attacking" then
    let key := if l.startsWith "that creature" then "that creature" else "that permanent"
    let subj := (opts.parseObj? key).orElse (fun _ => opts.lastSubject?) |>.getD .triggerSubject
    return some (.exists (.filter subj (.combatRole .attacking)))
  if l == "it wasn't attacking" || l == "it isn't attacking" then
    let subj := opts.lastSubject?.getD (if opts.isTrigger then .triggerSubject else .this)
    return some (.not (.exists (.filter subj (.combatRole .attacking))))
  if l == "that creature isn't attacking" || l == "that creature wasn't attacking" then
    let subj := (opts.parseObj? "that creature").orElse (fun _ => opts.lastSubject?) |>.getD .triggerSubject
    return some (.not (.exists (.filter subj (.combatRole .attacking))))
  if l == "it isn't a token" || l == "it's not a token" || l == "it is not a token" || l == "they're not a token" then
    let subj := opts.lastSubject?.getD (if opts.isSelfTrigger then .this else .triggerSubject)
    return some (.not (.exists (.filter subj .isToken)))
  if l == "it isn't a creature" || l == "the token isn't a creature" then
    let subj := opts.lastActionVar?.map .stepObjects |>.getD (opts.lastSubject?.getD .this)
    return some (.not (.exists (.filter subj (.hasType .creature))))
  if l == "this permanent isn't a creature" || l == "this equipment isn't a creature" then
    return some (.not (.exists (.filter .this (.hasType .creature))))
  if (l.contains "excess damage was dealt" || l.contains "is dealt excess damage" || l.contains "was dealt excess damage") && l.contains "this way" then
    return some (.cmp .gt (.stepMetric .excessDamage stepVar) (.const 0))
  if l == "that creature dies this way" || l == "it dies this way" || l == "that permanent dies this way" then
    return some (.exists (.inZones .anyGraveyard (.sameAs (.stepVar stepVar))))
  if l == "a creature card is put into a graveyard this way" ||
      l == "a creature card was put into a graveyard this way" then
    return some (.exists (.inZones .anyGraveyard (.all #[.sameAs (.stepVar stepVar), .isKind .card, .hasType .creature])))
  if l == "a player is dealt damage this way" || l == "that player is a player" then
    return some (.playerPred (.stepPlayers stepVar) .any)
  if l == "the discarded card wasn't a land card" || l == "the discarded card was not a land card" then
    return some (.not (.exists (.filter .costPaidObjects (.hasType .land))))
  if let some predStr := slI.dropPrefixLow? "the discarded card was " then
    if let some np := parseNounPhrase predStr then
      let pred := match np.filter.pred with
        | .isKind .card => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
        | other => other
      let src : ObjectExpr := if opts.lastActionVar?.isSome then .stepObjects stepVar else .costPaidObjects
      return some (.exists (.filter src pred))
  if l == "you discarded a card this way" || l == "you discard a card this way" then
    return some (.exists (.filter (.stepObjects stepVar) (.ownedBy .you)))
  if l == "you put no cards into your hand this way" || l == "you didn't put a card into your hand this way" ||
      l == "you didn't draw cards this way" || l == "you didn't draw a card this way" ||
      l == "you didn't draw any cards this way" then
    return some (.cmp .eq (.stepMetric .movedCount stepVar) (.const 0))
  if l == "you do" || l == "they do" || l == "that player does" || l == "that opponent does" ||
      l == "you win" || l == "you win the clash" ||
      l == "a card is exiled this way" || l == "a card was exiled this way" ||
      l == "you exiled a card this way" || l == "you put a card into your hand this way" ||
      l == "you revealed it this way" || l == "you revealed a card this way" ||
      l == "you cast a spell this way" || l == "you cast it this way" ||
      l == "you play a card this way" then
    return some (.stepSucceeded stepVar)
  if l == "that player has more cards in hand than you" ||
      l == "that opponent has more cards in hand than you" ||
      l == "they have more cards in hand than you" then
    return some (.cmp .gt (.playerMetric .handSize actorP) (.playerMetric .handSize .you))
  if l == "they lost life this turn" || l == "that player lost life this turn" ||
      l == "that opponent lost life this turn" then
    return some (.cmp .ge (.playerMetric .lifeLostThisTurn actorP) (.const 1))
  return none

@[noinline] private def parseInstrStepAndRoleCondB? (opts : CondParseOpts)
    (slI : LowerSlice) (stepVar : VarId) : Option Condition := Id.run do
  let l := slI.low
  if let some drawRest := slI.dropPrefixLow? "you draw " then
    if let some nStr := dropSuffixCI? drawRest " or more cards this way" then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.stepMetric .movedCount stepVar) (.const (Int.ofNat n)))
  if let some movedRest := slI.dropPrefixLow? "the number of cards moved this way is " then
    if let some nStr := (dropSuffixCI? movedRest " or greater").orElse (fun _ => dropSuffixCI? movedRest " or more") then
      if let some n := parseNatWord? nStr then
        return some (.cmp .ge (.stepMetric .movedCount stepVar) (.const (Int.ofNat n)))
    if let some (op, v) := parseCmpBound? movedRest then
      return some (.cmp op (.stepMetric .movedCount stepVar) v)
  if let some sacRest := (slI.dropPrefixLow? "you sacrificed ").orElse
      (fun _ => slI.dropPrefixLow? "you've sacrificed ") then
    if let some whatStr := dropSuffixCI? sacRest " this way" then
      if let some np := parseNounPhrase whatStr then
        let obj := match opts.lastActionVar? with | some v => ObjectExpr.stepObjects v | none => .costPaidObjects
        return some (.exists (.filter obj np.filter.pred))
    if let some whatTurn := dropSuffixCI? sacRest " this turn" then
      if let some (nStr, nounStr) := splitFirstUnquotedCI? whatTurn " or more " then
        if let some n := parseNatWord? nStr then
          if let some np := parseNounPhrase nounStr then
            return some (.cmp .ge (.countSacrificedThisTurn .you np.filter.pred false) (.const (Int.ofNat n)))
  if let some exRest := slI.dropPrefixLow? "you exiled " then
    if let some whatStr := dropSuffixCI? exRest " this way" then
      if let some np := parseNounPhrase whatStr then
        let pred := match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
        if pred == .anyObject then return some (.stepSucceeded stepVar)
        else return some (.exists (.filter (.stepObjects stepVar) pred))
  if let some putRest := (slI.dropPrefixLow? "you put ").orElse
      (fun _ => (slI.dropPrefixLow? "you returned ").orElse (fun _ => slI.dropPrefixLow? "returned ")) then
    if let some whatStr := (dropSuffixCI? putRest " into your hand this way").orElse
        (fun _ => dropSuffixCI? putRest " to your hand this way") then
      if let some np := parseNounPhrase whatStr then
        let pred := match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
        if pred == .anyObject then return some (.stepSucceeded stepVar)
        else return some (.exists (.inZones .yourHand (.all #[.sameAs (.stepVar stepVar), pred])))
    if let some whatStr := (dropSuffixCI? putRest " into your graveyard this way").orElse
        (fun _ => dropSuffixCI? putRest " onto the battlefield this way") then
      if let some np := parseNounPhrase whatStr then
        let pred := match np.filter.pred with
          | .isKind .card => .anyObject
          | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
          | other => other
        if pred == .anyObject then return some (.stepSucceeded stepVar)
        else return some (.exists (.filter (.stepObjects stepVar) pred))
  if let some discRest := slI.dropPrefixLow? "you discard " then
    if let some whatStr := dropSuffixCI? discRest " this way" then
      if let some np := parseNounPhrase whatStr then
        return some (.exists (.filter (.stepObjects stepVar) np.filter.pred))
  if l == "you lose the flip" || l == "they lose the flip" || l == "that player loses the flip" then
    return some (.not (.stepSucceeded stepVar))
  if l == "you win the flip" || l == "they win the flip" || l == "that player wins the flip" then
    return some (.stepSucceeded stepVar)
  if l == "two nonland cards that share a color were milled this way" then
    let nonlandMilled : ObjectExpr := .filter (.stepObjects stepVar) (.not (.hasType .land))
    return some (.all #[.cmp .eq (.aggregate .count .one nonlandMilled) (.const 2), .allShare nonlandMilled .color])
  if l == "two cards that share a color were milled this way" then
    let milled : ObjectExpr := .stepObjects stepVar
    return some (.all #[.cmp .eq (.aggregate .count .one milled) (.const 2), .allShare milled .color])
  if l == "two cards that share a card type were milled this way" then
    let milled : ObjectExpr := .stepObjects stepVar
    return some (.all #[.cmp .eq (.aggregate .count .one milled) (.const 2), .allShare milled .cardType])
  if l == "two cards that share all their card types were milled this way" then
    let milled : ObjectExpr := .stepObjects stepVar
    return some (.all #[.cmp .eq (.aggregate .count .one milled) (.const 2), .sameCardTypeSet milled])
  if let some objsStr := slI.dropSuffixLow? " share all their card types" then
    if let some obj := opts.parseObj? objsStr then
      return some (.sameCardTypeSet obj)
  if let some restAll := slI.dropPrefixLow? "all " then
    for (sfx, ch) in [
        (" share a card type", SharedCharacteristic.cardType),
        (" share a permanent type", SharedCharacteristic.permanentType),
        (" share a color", SharedCharacteristic.color),
        (" share a creature type", SharedCharacteristic.creatureType),
        (" share a subtype", SharedCharacteristic.subtype),
        (" share a name", SharedCharacteristic.name)
      ] do
      if let some objStr := dropSuffixCI? restAll sfx then
        if let some objs := opts.parseObj? objStr then
          return some (.allShare objs ch)
  if l == "no other creature has greater power" || l == "target has the greatest power among all creatures" then
    let subj := opts.lastSubject?.getD (.target 0)
    return some (.forAll subj (.greatestStatAmongControllers .power true .creature))
  if let some whatStr0 := (slI.dropSuffixLow? " is sacrificed this way").orElse
      (fun _ => slI.dropSuffixLow? " was sacrificed this way") then
    let whatStr := (dropPrefixCI? whatStr0 "at least one ").getD whatStr0
    if let some np := parseNounPhrase whatStr then
      let pred := match np.filter.pred with
        | .isKind .card => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
        | other => other
      let src := match opts.lastActionVar? with | some v => ObjectExpr.stepObjects v | none => .costPaidObjects
      return some (.exists (.filter src pred))
  if let some whatStr0 := (slI.dropSuffixLow? " is returned this way").orElse
      (fun _ => slI.dropSuffixLow? " was returned this way") then
    let whatStr := (dropPrefixCI? whatStr0 "at least one ").getD whatStr0
    if let some np := parseNounPhrase whatStr then
      let pred := match np.filter.pred with
        | .isKind .card => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
        | other => other
      if pred == .anyObject then return some (.exists (.stepObjects stepVar))
      else return some (.exists (.filter (.stepObjects stepVar) pred))
  if let some whatStr0 := (slI.dropSuffixLow? " is discarded this way").orElse
      (fun _ => (slI.dropSuffixLow? " was discarded this way").orElse
      (fun _ => (slI.dropSuffixLow? " is destroyed this way").orElse
      (fun _ => (slI.dropSuffixLow? " was destroyed this way").orElse
      (fun _ => (slI.dropSuffixLow? " is exiled this way").orElse
      (fun _ => (slI.dropSuffixLow? " was exiled this way").orElse
      (fun _ => (slI.dropSuffixLow? " is milled this way").orElse
      (fun _ => (slI.dropSuffixLow? " was milled this way").orElse
      (fun _ => slI.dropSuffixLow? " was among those objects")))))))) then
    let whatStr := (dropPrefixCI? whatStr0 "at least one ").getD whatStr0
    if let some np := parseNounPhrase whatStr then
      let pred := match np.filter.pred with
        | .isKind .card => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != .isKind .card))
        | other => other
      return some (.exists (.filter (.stepObjects stepVar) pred))
  if let some whatStr := slI.dropSuffixLow? " is dealt damage this way" then
    if let some np := parseNounPhrase whatStr then
      return some (.exists (.filter (.stepObjects stepVar) np.filter.pred))
  if let some (oStr, pStr) := slI.splitFirstLow? " was " then
    if !(lower oStr).contains "mana value" && lower pStr != "foretold" then
      match opts.parseObj? oStr, parseNounPhrase pStr with
      | some obj, some np => return some (.exists (.filter obj np.filter.pred))
      | _, _ => pure ()
  if let some tail := (slI.dropPrefixLow? "its mana value was ").orElse
      (fun _ => (slI.dropPrefixLow? "it had mana value ").orElse
        (fun _ => slI.dropPrefixLow? "it has mana value ")) then
    let obj := opts.lastSubject?.getD .this
    if let some (op, v) := parseCmpBound? tail then
      return some (.cmp op (.objectStat .manaValue obj) v)
  if let some (oStr, tail) := slI.splitFirstLow? "'s mana value was " then
    if let some nStr := dropSuffixCI? tail " or less" then
      match opts.parseObj? oStr, parseNatWord? nStr with
      | some obj, some n => return some (.cmp .le (.objectStat .manaValue obj) (.const (Int.ofNat n)))
      | _, _ => pure ()
    if let some nStr := dropSuffixCI? tail " or greater" then
      match opts.parseObj? oStr, parseNatWord? nStr with
      | some obj, some n => return some (.cmp .ge (.objectStat .manaValue obj) (.const (Int.ofNat n)))
      | _, _ => pure ()
  if let some (oStr, tail) := slI.splitFirstLow? " had power " then
    match opts.parseObj? oStr, parseCmpBound? tail with
    | some obj, some (op, v) => return some (.cmp op (.objectStat .power obj) v)
    | _, _ => pure ()
  if let some (oStr, tail) := slI.splitFirstLow? " had toughness " then
    match opts.parseObj? oStr, parseCmpBound? tail with
    | some obj, some (op, v) => return some (.cmp op (.objectStat .toughness obj) v)
    | _, _ => pure ()
  return none

private def parseInstrStepAndRoleCond? (opts : CondParseOpts)
    (recCond : String → Option Condition) (slI : LowerSlice) (stepVar : VarId)
    (actorP : PlayerExpr) : Option Condition :=
  (parseInstrStepAndRoleCondA? opts recCond slI stepVar actorP).orElse fun _ =>
    parseInstrStepAndRoleCondB? opts slI stepVar

@[noinline] private def parseInstrCtrlAndCombinatorCond? (opts : CondParseOpts)
    (recCond : String → Option Condition) (slI : LowerSlice) : Option Condition := Id.run do
  let l := slI.low
  if let some oppRest := slI.dropPrefixLow? "an opponent controls more " then
    if let some predStr := dropSuffixCI? oppRest " than you" then
      if let some np := parseNounPhrase predStr then
        return some (.playerPred (.matching .opponent (.controlsMoreThan .you np.filter.pred)) .any)
  if let some ctrlObjStr := slI.dropPrefixLow? "you controlled " then
    if let some obj := opts.parseObj? ctrlObjStr then
      return some (.exists (.filter obj (.controlledBy .you)))
  if let some ctrlObjStr := slI.dropPrefixLow? "you don't control " then
    let cLow := lower ctrlObjStr
    if cLow == "it" || cLow.startsWith "that " then
      if let some obj := opts.parseObj? ctrlObjStr then
        return some (.not (.exists (.filter obj (.controlledBy .you))))
  if let some ctrlRest := slI.dropPrefixLow? "an opponent controls " then
    let cLow := lower ctrlRest
    if cLow == "it" || cLow.startsWith "that " then
      if let some obj := opts.parseObj? ctrlRest then
        return some (.exists (.filter obj (.controlledBy .opponent)))
  if let some ctrlRest := slI.dropPrefixLow? "you control " then
    let cLow := lower ctrlRest
    if cLow == "it" || cLow.startsWith "that " then
      if let some obj := opts.parseObj? ctrlRest then
        return some (.exists (.filter obj (.controlledBy .you)))
    if let some (predStr, thanStr) := splitFirstUnquotedCI? ctrlRest " with greater mana value than " then
      match parseNounPhrase predStr, opts.parseObj? thanStr with
      | some np, some thanObj =>
        return some (.exists (.inZones .battlefield (.all #[np.filter.pred, .controlledBy .you, .stat .manaValue .gt (.objectStat .manaValue thanObj)])))
      | _, _ => pure ()
  if let some (a, b) := slI.splitFirstLow? " and " then
    if !(lower a).contains "between " then
      match recCond a, recCond b with
      | some c1, some c2 => return some (.all #[c1, c2])
      | _, _ => pure ()
  if let some (a, b) := slI.splitFirstLow? " or if " then
    match recCond a, recCond b with
    | some c1, some c2 => return some (.any #[c1, c2])
    | _, _ => pure ()
  if let some (a, b) := slI.splitFirstLow? " or " then
    if l != "you've scried or surveilled this turn" && l != "you have scried or surveilled this turn" &&
        !l.startsWith "one or more of them " then
      match recCond a, recCond b with
      | some c1, some c2 => return some (.any #[c1, c2])
      | _, _ =>
        for (a2, b2) in splitAllCI slI.orig " or " do
          if a2 != a then
            match recCond a2, recCond b2 with
            | some c1, some c2 => return some (.any #[c1, c2])
            | _, _ => pure ()
  if let some rest0 := slI.dropPrefixLow? "there is " then
    let rest := (dropPrefixCI? rest0 "an another ").map ("another " ++ ·) |>.getD rest0
    if let some obj := opts.parseObj? rest then
      return some (.exists obj)
  if let some rest := slI.dropPrefixLow? "every " then
    if let some (oStr, pStr) := splitFirstUnquotedCI? rest " is " then
      match opts.parseObj? oStr, parseNounPhrase pStr with
      | some obj, some np => return some (.forAll obj np.filter.pred)
      | _, _ => pure ()
  if let some oStr := slI.dropSuffixLow? "'s controller is you" then
    if let some obj := opts.parseObj? oStr then
      return some (.playerPred (.controllerOf obj) (.matchesExpr .you))
  return none

@[noinline] private def parseInstrCondVal (opts : CondParseOpts) (actorP : PlayerExpr)
    (vRaw : String) : Option ValueExpr :=
  let vl := lower (cleanClause vRaw)
  if vl == "x" then some .chosenX
  else if let some sm := opts.resolveStepMetric? vRaw then some sm
  else if vl == "target's mana value" then
    some (.objectStat .manaValue (.target 0))
  else if vl == "target's power" then
    some (.objectStat .power (.target 0))
  else if vl == "target's toughness" then
    some (.objectStat .toughness (.target 0))
  else if vl == "its mana value" || vl == "that card's mana value" then
    let o :=
      match vl == "its mana value", opts.lastSubject? with
      | true, some (subj@(.target _)) => subj
      | _, _ =>
        match opts.lastActionVar? with
        | some v => .stepObjects v
        | none => opts.lastSubject?.getD .triggerSubject
    some (.objectStat .manaValue o)
  else if vl == "its power" || vl == "that creature's power" || vl == "that card's power" then
    let fallback := if opts.isTrigger && !opts.isSelfTrigger then ObjectExpr.triggerSubject else .this
    let o := opts.lastSubject?.getD (match opts.lastActionVar? with | some v => .stepObjects v | none => fallback)
    some (.objectStat .power o)
  else if vl == "its toughness" || vl == "that creature's toughness" || vl == "that card's toughness" then
    let fallback := if opts.isTrigger && !opts.isSelfTrigger then ObjectExpr.triggerSubject else .this
    let o := opts.lastSubject?.getD (match opts.lastActionVar? with | some v => .stepObjects v | none => fallback)
    some (.objectStat .toughness o)
  else if vl == "that player's number of cards in hand" then
    some (.playerMetric .handSize actorP)
  else if let some ofRest := dropPrefixCI? vRaw "the number of " then
    if let some handStr := dropPrefixCI? ofRest "cards in " then
      let byPoss? : Option ValueExpr :=
        match dropSuffixCI? handStr " hand" with
        | some wRaw => (opts.parsePossessivePlayer? wRaw).map fun p => ValueExpr.playerMetric .handSize p
        | none => none
      byPoss?.orElse fun _ =>
        (parseValueExpr vRaw).orElse (fun _ => (opts.parseObj? ofRest).map fun o => .aggregate .count .one o)
    else
      (opts.parseObj? ofRest).map (fun o => .aggregate .count .one o)
        |>.orElse (fun _ => parseValueExpr vRaw)
  else
    if vl == "a" || vl == "an" then some (.const 1)
    else if vl == "that many" || vl == "that much" then some .eventAmount
    else match parseNatWord? vRaw with
      | some n => some (.const (Int.ofNat n))
      | none => parseValueExpr vRaw

@[noinline] private def parseInstrCmpCond? (opts : CondParseOpts) (slI : LowerSlice)
    (stepVar : VarId) (actorP : PlayerExpr) : Option Condition := Id.run do
  let parseCondVal := parseInstrCondVal opts actorP
  if let some whoRaw := slI.dropSuffixLow? " speed is greater than each other player's speed" then
    if let some who := opts.parsePossessivePlayer? whoRaw then
      return some (.playerPred who .highestSpeedStrict)
  if let some lhsStr := (slI.dropSuffixLow? " is greater than each other creature's power").orElse
      (fun _ => slI.dropSuffixLow? " is greater than the power of each other creature") then
    let ll := lower (cleanClause lhsStr)
    if ll == "its power" || ll == "that creature's power" || ll == "that object's power" then
      let subj : ObjectExpr := opts.lastSubject?.getD (if opts.isTrigger && !opts.isSelfTrigger then .triggerSubject else .this)
      let ref : ObjectRef := match subj with | .triggerSubject => .triggerSubject | _ => .this
      return some (.not (.exists (.inZones .battlefield (.all #[.hasType .creature, .otherThan ref, .stat .power .ge (.objectStat .power subj) false]))))
  if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is less than or equal to " then
    match parseCondVal lhsStr, parseCondVal rhsStr with
    | some v1, some v2 => return some (.cmp .le v1 v2)
    | _, _ => pure ()
  if let some objStr := (slI.dropSuffixLow? " shares a color with the mana that land produced").orElse
      (fun _ => slI.dropSuffixLow? " share a color with the mana that land produced") then
    if let some obj := opts.parseObj? objStr then
      return some (.sharesColorWithTriggerMana obj)
  if slI.low == "you rolled 6 exactly seven times" || slI.low == "you rolled 6 exactly 7 times" then
    let v := opts.lastActionVar?.getD ⟨0⟩
    return some (.cmp .eq (.stepMetric .rolledSixCount v) (.const 7))
  if let some (pStr, noTail) := (slI.splitFirstLow? " don't have any ").orElse
      (fun _ => slI.splitFirstLow? " doesn't have any ") then
    if let some kCore := (dropSuffixCI? noTail " counters").orElse (fun _ => dropSuffixCI? noTail " counter") then
      let kWords := (splitWordsRaw kCore).toList.map lower
      if let some (k, consumed) := CounterKind.ofPrefix kWords then
        if consumed == kWords.length then
          if let some who := opts.parsePlayer? pStr then
            return some (.cmp .eq (.playerMetric (.counterCount k) who) (.const 0))
  if let some numTail := slI.dropPrefixLow? "the number of " then
    if let some (kStr, afterCtrs) := splitFirstCI? numTail " counters " then
      if let some (pStr, rhsStr) := (splitFirstCI? afterCtrs " has is ").orElse (fun _ => splitFirstCI? afterCtrs " have is ") then
        let kWords := (splitWordsRaw kStr).toList.map lower
        if let some (k, consumed) := CounterKind.ofPrefix kWords then
          if consumed == kWords.length then
            if let (some who, some rhs) := (opts.parsePlayer? pStr, parseCondVal rhsStr) then
              return some (.cmp .eq (.playerMetric (.counterCount k) who) rhs)
  if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is less than " then
    match parseCondVal lhsStr, parseCondVal rhsStr with
    | some v1, some v2 => return some (.cmp .lt v1 v2)
    | _, _ => pure ()
  if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is greater than or equal to " then
    match parseCondVal lhsStr, parseCondVal rhsStr with
    | some v1, some v2 => return some (.cmp .ge v1 v2)
    | _, _ => pure ()
  if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is greater than " then
    match parseCondVal lhsStr, parseCondVal rhsStr with
    | some v1, some v2 => return some (.cmp .gt v1 v2)
    | _, _ => pure ()
  if let some (objStr, hasRest) := slI.splitFirstLow? " has " then
    if let some pTail := dropPrefixCI? hasRest "fewer than " then
      if let some nStr := (dropSuffixCI? pTail " poison counters").orElse (fun _ => dropSuffixCI? pTail " poison counter") then
        match opts.parsePlayer? objStr, parseNatWord? nStr with
        | some p, some n =>
          return some (.cmp .lt (.playerMetric .poisonCounters p) (.const (Int.ofNat n)))
        | _, _ => pure ()
    if let some obj := opts.parseObj? objStr then
      let hrSl := LowerSlice.of hasRest
      for (pfx, sk) in #[("greater power than ", StatKind.power), ("greater toughness than ", .toughness), ("greater mana value than ", .manaValue)] do
        if let some rhsObjStr := hrSl.dropPrefixLow? pfx then
          if let some rhsObj := opts.parseObj? rhsObjStr then
            return some (.cmp .gt (.objectStat sk obj) (.objectStat sk rhsObj))
      for (pfx, sk) in #[("less power than ", StatKind.power), ("less toughness than ", .toughness), ("less mana value than ", .manaValue)] do
        if let some rhsObjStr := hrSl.dropPrefixLow? pfx then
          if let some rhsObj := opts.parseObj? rhsObjStr then
            return some (.cmp .lt (.objectStat sk obj) (.objectStat sk rhsObj))
      for (pfx, sk) in #[("power ", StatKind.power), ("toughness ", .toughness), ("mana value ", .manaValue)] do
        if let some boundStr := hrSl.dropPrefixLow? pfx then
          if let some (op, v) := parseCmpBound? boundStr then
            return some (.cmp op (.objectStat sk obj) v)
      if let some kw := KeywordTag.ofOracle? hasRest then
        return some (.exists (.filter obj (.hasKeyword kw)))
      if let some ctrBody := (hrSl.dropSuffixLow? " on it").orElse (fun _ => hrSl.dropSuffixLow? " on them") then
        let cbSl := LowerSlice.of ctrBody
        if let some preCtr := (cbSl.dropSuffixLow? " counters").orElse (fun _ => cbSl.dropSuffixLow? " counter") then
          let ws := splitWordsRaw preCtr
          if ws.size >= 2 then
            for kLen in #[1, 2] do
              if ws.size > kLen then
                let kWords := (ws.extract (ws.size - kLen) ws.size).toList.map lower
                if let some (k, consumed) := CounterKind.ofPrefix kWords then
                  if consumed == kLen then
                    let cntStr := String.intercalate " " (ws.extract 0 (ws.size - kLen)).toList
                    if lower cntStr == "a" || lower cntStr == "an" then
                      return some (.cmp .ge (.counterCount (some k) obj) (.const 1))
                    else if let some (op, v) := parseCmpBound? cntStr then
                      if obj == .this && op == .eq && v == .const 0 then
                        return some (.all #[.exists .this, .cmp .eq (.counterCount (some k) .this) (.const 0)])
                      return some (.cmp op (.counterCount (some k) obj) v)
  if let some (lhsStr, rhsStr) := slI.splitFirstLow? " is " then
    let rLow := lower (cleanClause rhsStr)
    if rLow == "odd" || rLow == "even" then
      let par : ParityRef := if rLow == "odd" then .odd else .even
      let lLow := lower (cleanClause lhsStr)
      for (statSfx, sk) in #[("'s mana value", StatKind.manaValue), ("'s power", .power), ("'s toughness", .toughness)] do
        if let some oStr := dropSuffixCI? lhsStr statSfx then
          if let some obj := opts.parseObj? oStr then
            return some (.exists (.filter obj (.statParity sk par)))
      if lLow == "its mana value" || lLow == "its power" || lLow == "its toughness" then
        let sk : StatKind :=
          if lLow == "its mana value" then .manaValue
          else if lLow == "its power" then .power
          else .toughness
        let o :=
          match opts.lastSubject? with
          | some (subj@(.target _)) => subj
          | _ =>
            match opts.lastActionVar? with
            | some v => .stepObjects v
            | none => opts.lastSubject?.getD .triggerSubject
        return some (.exists (.filter o (.statParity sk par)))
    if let some nStr := (dropSuffixCI? rhsStr " or greater").orElse (fun _ => dropSuffixCI? rhsStr " or more") then
      match parseCondVal lhsStr, parseCondVal nStr with
      | some v1, some v2 => return some (.cmp .ge v1 v2)
      | _, _ => pure ()
    if let some nStr := (dropSuffixCI? rhsStr " or less").orElse (fun _ => dropSuffixCI? rhsStr " or fewer") then
      match parseCondVal lhsStr, parseCondVal nStr with
      | some v1, some v2 => return some (.cmp .le v1 v2)
      | _, _ => pure ()
    if let some n := parseNatWord? rhsStr then
      if let some v1 := parseCondVal lhsStr then
        return some (.cmp .eq v1 (.const (Int.ofNat n)))
    match opts.parsePlayer? lhsStr, opts.parsePlayer? rhsStr with
    | some p1, some p2 => return some (.playerPred p1 (.matchesExpr p2))
    | _, _ => pure ()
    match opts.parseObj? lhsStr, parseNounPhrase rhsStr with
    | some obj, some np => return some (.exists (.filter obj np.filter.pred))
    | _, _ => pure ()
  if let some predStr := (slI.dropPrefixLow? "it's not ").orElse
      (fun _ => (slI.dropPrefixLow? "it isn't ").orElse
      (fun _ => (slI.dropPrefixLow? "it is not ").orElse
      (fun _ => (slI.dropPrefixLow? "that creature isn't ").orElse
      (fun _ => slI.dropPrefixLow? "that creature is not ")))) then
    if let some np := parseNounPhrase predStr then
      let defaultSubj := if opts.isTrigger && !opts.isSelfTrigger then ObjectExpr.triggerSubject else .this
      let subj := opts.lastSubject?.getD (opts.lastActionVar?.map .stepObjects |>.getD defaultSubj)
      return some (.not (.exists (.filter subj np.filter.pred)))
  if let some predStr := (slI.dropPrefixLow? "any of them are ").orElse
      (fun _ => slI.dropPrefixLow? "any of them is ") then
    if let some np := parseNounPhrase predStr then
      let defaultSubj := if opts.isTrigger && !opts.isSelfTrigger then ObjectExpr.triggerSubject else .this
      let subj := opts.lastSubject?.getD (opts.lastActionVar?.map .stepObjects |>.getD defaultSubj)
      return some (.exists (.filter subj np.filter.pred))
  if let some predStr := (slI.dropPrefixLow? "it's ").orElse (fun _ => slI.dropPrefixLow? "that creature's ") then
    if let some np := parseNounPhrase predStr then
      let defaultSubj := if opts.isTrigger && !opts.isSelfTrigger then ObjectExpr.triggerSubject else .this
      let subj := opts.lastSubject?.getD (opts.lastActionVar?.map .stepObjects |>.getD defaultSubj)
      return some (.exists (.filter subj np.filter.pred))
  if (slI.dropPrefixLow? "excess damage was dealt").isSome then
    return some (.cmp .ge (.stepMetric .excessDamage stepVar) (.const 1))
  return none

/-- Instruction-mode discourse-aware conditions (checked before general fallback so
discourse bindings `lastActionVar?`, `lastSubject?`, `lastPlayer?`, `parseObj?` win). -/
private def parseInstrModeCondition? (opts : CondParseOpts)
    (recCond : String → Option Condition) (s0 : String) : Option Condition :=
  let slI := LowerSlice.of s0
  let stepVar : VarId := opts.lastActionVar?.getD ⟨0⟩
  let actorP : PlayerExpr := opts.lastPlayer?.getD (opts.triggerPlayerRole?.getD (.triggerPlayer .actor))
  (parseInstrStepAndRoleCond? opts recCond slI stepVar actorP).orElse fun _ =>
    (parseInstrCtrlAndCombinatorCond? opts recCond slI).orElse fun _ =>
      parseInstrCmpCond? opts slI stepVar actorP

/-- Unified compositional Oracle condition parser (`Condition`), consolidating
general (`mode := .general`), static-ability (`mode := .static`), and
discourse-aware instruction (`mode := .instr`) condition grammars. -/
partial def parseConditionWith (opts : CondParseOpts) (raw : String) : Option Condition :=
  let s0 :=
    if opts.cardName.isEmpty then cleanClause raw
    else cleanClause (replaceCardNameOutsideQuotes raw opts.cardName "this permanent")
  if s0.isEmpty then none
  else
    let recCond := parseConditionWith opts
    let modeRes? : Option Condition :=
      match opts.mode with
      | .static => parseStaticModeCondition? recCond s0
      | .instr => parseInstrModeCondition? opts recCond s0
      | .general => none
    modeRes?.orElse fun _ => parseGeneralCondition? s0


/-- General Stage-4 Oracle condition parser (`Condition`). -/
def parseCondition (raw : String) : Option Condition :=
  parseConditionWith { mode := .general } raw

/-- Static-ability condition parser (`Condition`), preserving canonical `StaticAbility.cond*` shapes. -/
def parseStaticCondition? (raw : String) (cardName : String := "") : Option Condition :=
  parseConditionWith { mode := .static, cardName } raw

end Mtg.Engine.Parser
