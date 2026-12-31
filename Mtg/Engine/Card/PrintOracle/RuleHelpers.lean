import Mtg.Engine.Card.PrintOracle.Helpers

/-!
# `PrintOracle` Rule, Cost, Trigger-Prefix & Static Helpers

Non-mutual printers for activation cost reductions, trigger prefixes and
intervening-`if` clauses, static conditions, CDAs, rule modifications, cost
modifiers, and enchant restrictions.
-/

namespace Mtg.Engine

namespace PrintOracle

/-! ### 2. Non-Mutual Activated-Ability Printing Helpers -/

@[noinline] private def matchSubtypeControlledCount? (v : ValueExpr) : Option CardSubtype :=
  match v with
  | .aggregate .count .one (.inZones zs (.all ps)) =>
    if zs == .battlefield then
      match ps.toList with
      | [.hasSubtype (.literal s), .controlledBy .you] => some s
      | _ => none
    else none
  | _ => none

@[noinline] private def isControlLegendaryCreatureCond (c : Condition) : Bool :=
  c == .exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you]))

@[noinline] private def matchTargetsPowerLe? (c : Condition) : Option Int :=
  match c with
  | .all cs =>
    match cs.toList with
    | [.exists (.target 0), .forAll (.target 0) (.all ps)] =>
      match ps.toList with
      | [.hasType .creature, .stat .power .le (.const maxP) false] => some maxP
      | _ => none
    | _ => none
  | _ => none

@[noinline] private def matchTargetsCountPred? (c : Condition) : Option (Nat × ObjectPred) :=
  match c with
  | .cmp .ge (.aggregate .count .one (.filter .allTargets pred)) (.const n) =>
    if n >= 2 then some (n.toNat, pred) else none
  | _ => none

def renderCostReduction (ctx : PrintCtx) (r : ActivationCostReduction) : String :=
  if let some mc := r.manaReduction? then
    match r.condition? with
    | some c =>
      s!"This ability costs {mc} less to activate if {toOracleStr c { ctx with capitalize := false }}."
    | none =>
      s!"This ability costs {mc} less to activate."
  else
  match r.amount, r.condition? with
  | .const n, some c =>
    if isControlLegendaryCreatureCond c then
      if n > 0 then
        s!"This ability costs \{{n.toNat}} less to activate if you control a legendary creature."
      else ""
    else if let some maxP := matchTargetsPowerLe? c then
      if n > 0 then
        s!"This ability costs \{{n.toNat}} less to activate if it targets a creature with power {maxP} or less."
      else ""
    else if let some (cnt, pred) := matchTargetsCountPred? c then
      if n > 0 then
        let pS := toOracleStr pred { ctx with plural := true, capitalize := false }
        s!"This ability costs \{{n.toNat}} less to activate if it targets {englishNumber cnt} {pS}."
      else ""
    else
      s!"This ability costs \{{n.toNat}} less to activate if {toOracleStr c { ctx with capitalize := false }}."
  | amt, none =>
    if let some s := matchSubtypeControlledCount? amt then
      if s == .equipment then
        "This ability costs {1} less to activate for each Equipment you control."
      else
        s!"This ability costs \{X} less to activate, where X is {toOracleStr amt { ctx with capitalize := false }}."
    else
      match amt with
      | .binary .mul (.const n) inner =>
        match matchSubtypeControlledCount? inner with
        | some s =>
          if s == .equipment then
            if n > 0 then
              s!"This ability costs \{{n.toNat}} less to activate for each Equipment you control."
            else ""
          else
            s!"This ability costs \{X} less to activate, where X is {toOracleStr amt { ctx with capitalize := false }}."
        | none =>
          s!"This ability costs \{X} less to activate, where X is {toOracleStr amt { ctx with capitalize := false }}."
      | .counterCount (some .plusOnePlusOne) (.target 0) =>
        "This ability costs {1} less to activate for each +1/+1 counter on that creature."
      | .colorCountAmong (.target 0) =>
        "This ability costs {1} less to activate for each color of the creature it targets."
      | .const n =>
        s!"This ability costs \{{n.toNat}} less to activate."
      | _ =>
        s!"This ability costs \{X} less to activate, where X is {toOracleStr amt { ctx with capitalize := false }}."
  | amt, some c =>
    s!"This ability costs \{X} less to activate if {toOracleStr c { ctx with capitalize := false }}, where X is {toOracleStr amt { ctx with capitalize := false }}."


/-! ### 3. Non-Mutual Triggered-Ability Prefix & Intervening-If Helpers -/

end PrintOracle

namespace TriggeredAbility

private def renderDefaultEventPrefix (word : TriggerWord) (grouping : BatchGrouping)
    (limit : TriggerLimit) (p : TriggerPattern) : String :=
  let ctx : PrintCtx :=
    match p with
    | .attacks (.sameAs .this) .. | .attacksWithGreaterPower (.sameAs .this)
    | .blocks (.sameAs .this) | .blocksCreature (.sameAs .this) _ | .becomesBlocked (.sameAs .this) _
    | .becomesBlockedBy (.sameAs .this) _
    | .evolves (.sameAs .this) | .trains (.sameAs .this) | .mutates (.sameAs .this) | .exploits (.sameAs .this) _
    | .zoneChange (.sameAs .this) (.inZones { zones := #[.battlefield], .. }) (.inZones { zones := #[.graveyard], .. }) _ _ _ _
    | .zoneChange (.sameAs .this) (.inZones { zones := #[.battlefield], .. }) (.notIn .battlefield) _ _ _ _ =>
      { selfRef := "this creature", capitalize := false }
    | .damageDealt (.sameAs .this) .. | .damageDealt _ (.object { pred := .sameAs .this, .. }) ..
    | .becomesTapped (.sameAs .this) .. =>
      { selfRef := "this", capitalize := false }
    | .becomesTarget (.object (.sameAs .this)) .. =>
      { selfRef := "this creature", capitalize := false }
    | .becomesPlotted (.sameAs .this) | .counterRemoved _ _ (.sameAs .this) =>
      { selfRef := "this card", capitalize := false }
    | _ => { selfRef := "this permanent", capitalize := false }
  let w := word.toOracleStr
  s!"{w} {p.renderClause ctx grouping limit}"

@[noinline] private def isEntersBattlefieldZoneChange (fromZ toZ : ZoneEndpointSpec)
    (verb? : Option ZoneVerb) (actor? : Option PlayerFilter) : Bool :=
  match fromZ, toZ, verb?, actor? with
  | .notIn .battlefield, .inZones zs, none, none => zs.zones == #[.battlefield]
  | _, _, _, _ => false

@[noinline] private def matchSpecialOrPrefix? (word : TriggerWord) (a b : TriggerPattern) : Option String :=
  let w := word.toOracleStr
  let renderPredSubj (p : ObjectPred) : String :=
    if p == .sameAs .this then "this permanent"
    else if p == .sameAs .attachedHost then "enchanted creature"
    else ToOracle.toOracle { selfRef := "this permanent", capitalize := false, plural := false } p
  match a, b with
  | .zoneChange (.sameAs .this) fromZ toZ verb? actor? none none,
    .attacks (.sameAs .this) .any false 1 none false none false =>
    if isEntersBattlefieldZoneChange fromZ toZ verb? actor? then
      some "Whenever this creature enters or attacks"
    else none
  | .zoneChange (.sameAs .this) fromZ toZ verb? actor? none none,
    .attacks (.all #[.sameAs .this, .hasDesignation .saddled]) .any false 1 none false none false =>
    if isEntersBattlefieldZoneChange fromZ toZ verb? actor? then
      some "When this creature enters and whenever it attacks while saddled"
    else none
  | .becomesTapped p false false none none,
    .damageDealt .anyObject (.object { pred := p', .. }) false false false none none false none false =>
    if p == p' then
      some s!"{w} {renderPredSubj p} becomes tapped or is dealt damage"
    else none
  | .zoneChange p (.inZones { zones := #[.battlefield], .. }) (.inZones { zones := #[.graveyard], .. }) none none none none,
    .zoneChange p' (.inZones { zones := #[.battlefield], .. }) (.inZones { zones := #[.exile], .. }) none none none none =>
    if p == p' then
      some s!"{w} {renderPredSubj p} dies or is put into exile"
    else none
  | .castSpell pf (.hasColor (.literal .green)) none none false none none none none false none false false false false,
    .zoneChange (.all ps) fromZ toZ verb? actor? none none =>
    if pf == .you && isEntersBattlefieldZoneChange fromZ toZ verb? actor? then
      match ps.toList with
      | [.hasSubtype (.literal s), .controlledBy ctrl] =>
        if s == .forest && ctrl == .you then
          some "Whenever you cast a green spell and whenever a Forest you control enters"
        else none
      | _ => none
    else none
  | _, _ => none

@[noinline] private def matchSpecialEntersPred? (pred : ObjectPred) : Option String :=
  match pred with
  | .any ps =>
    match ps.toList with
    | [.sameAs .this, .all qs] =>
      match qs.toList with
      | [.hasSubtype (.literal s), .controlledBy _] =>
        some s!"Whenever this or another {s} you control enters"
      | [.isToken false, .hasSubtype (.literal s), .controlledBy _] =>
        some s!"Whenever this or another nontoken {s} you control enters"
      | _ => none
    | _ => none
  | .all ps =>
    match ps.toList with
    | [.otherThan .this, .controlledBy _, .any qs] =>
      match qs.toList with
      | [.hasSubtype (.literal s), .all rs] =>
        if rs == #[.hasType .artifact, .hasSubtype (.literal .equipment)] then
          some s!"Whenever another {s} or Equipment you control enters"
        else none
      | _ => none
    | [.otherThan .this, .hasSubtype (.literal s), .controlledBy _] =>
      some s!"Whenever another {s} you control enters"
    | [.otherThan .this, .hasType .creature, .controlledBy _, .stat .power .le (.const n) false] =>
      some s!"Whenever another creature you control with power {n} or less enters"
    | _ => none
  | _ => none

@[noinline] private def matchWhenCondPowerGe? (c : Condition) : Option Int :=
  match c with
  | .exists (.inZones zs (.all ps)) =>
    if zs == .battlefield then
      match ps.toList with
      | [.hasType .creature, .controlledBy _, .stat .power .ge (.const n) false] => some n
      | _ => none
    else none
  | _ => none

@[noinline] private def isWhenCondHarnessed (c : Condition) : Bool :=
  c == .all #[.exists .this, .forAll .this (.hasDesignation .harnessed)]

/-- Leading `"When / Whenever / At …"` prefix rendered from `word`, `pattern`,
`grouping`, and `limit`. -/
private def eventPrefixPattern (word : TriggerWord) (grouping : BatchGrouping)
    (limit : TriggerLimit) : TriggerPattern → String
  | p@(.or a b) =>
    (matchSpecialOrPrefix? word a b).getD (renderDefaultEventPrefix word grouping limit p)
  | p@(.zoneChange pred fromZ toZ verb? actor? _ enteredTapped?) =>
    if grouping != .oncePerBatch && enteredTapped?.isNone &&
        isEntersBattlefieldZoneChange fromZ toZ verb? actor? then
      (matchSpecialEntersPred? pred).getD (renderDefaultEventPrefix word grouping limit p)
    else renderDefaultEventPrefix word grouping limit p
  | p@(.whenCond inner cond) =>
    if let some n := matchWhenCondPowerGe? cond then
      let base := eventPrefixPattern word grouping limit inner
      s!"{base} while you control a creature with power {n} or greater"
    else if let some n := (match cond with | .forAll .this (.stat .power .ge (.const n) false) => some n | _ => none) then
      let base := eventPrefixPattern word grouping limit inner
      s!"{base} while its power is {n} or greater"
    else if isWhenCondHarnessed cond then
      s!"∞ — {eventPrefixPattern word grouping limit inner}"
    else renderDefaultEventPrefix word grouping limit p
  | p => renderDefaultEventPrefix word grouping limit p

/-- Leading `"When / Whenever / At …"` prefix rendered from `ab.word`,
`ab.pattern`, `ab.grouping`, and `ab.limit`. -/
def eventPrefix (ab : TriggeredAbility) : String :=
  let base := eventPrefixPattern ab.word ab.grouping ab.limit ab.pattern
  match ab.pattern with
  | .counterRemoved _ _ (.sameAs .this) =>
    if ab.activeZones == #[.exile] then s!"{base} while it's exiled" else base
  | _ => base

/-- Intervening `"if …"` clause rendered from `ab.interveningIf?`, or empty. -/
def interveningClause (ab : TriggeredAbility) : String :=
  match ab.interveningIf? with
  | none => ""
  | some cond =>
    match cond with
    | .exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy _, .stat .power .ge (.const n) false])) =>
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
        .turnHistory (.eventOccurredThisTurn _ (.attackedWith (.hasSubtype (.literal sub)) 1 false)),
        .turnHistory (.eventOccurredThisTurn _ (.permanentEntered (.hasSubtype (.literal _)) _))] =>
      let a := if sub == .hero then "a Hero" else s!"a {sub}"
      s!", if you attacked with {a} this turn or {a} entered the battlefield under your control this turn"
    | .all #[.exists .this, .forAll .this (.hasDesignation .suspected)] =>
      ", if this permanent is suspected"
    | .not (.all #[.exists .this, .forAll .this (.hasDesignation .suspected)]) =>
      ", if this permanent isn't suspected"
    | _ =>
      s!", if {ToOracle.toOracle { selfRef := "this permanent", capitalize := false } cond}"

end TriggeredAbility

namespace PrintOracle



/-! ### 4. Non-Mutual Static-Ability Printing Helpers -/

def unwrapScaled (v : ValueExpr) : Int × ValueExpr :=
  match v with
  | .binary .mul (.const k) inner => (k, inner)
  | other => (1, other)

def renderConditionClause (ctx : PrintCtx) (c : Condition) : String :=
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
  else if c == (.not (.exists (.filter .this (.history (.dealtDamageThisTurn false none false))))) then
    "it hasn't dealt damage yet"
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
    | .exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasSubtype (.literal sub), .controlledBy .you])) =>
      s!"you control a legendary {sub}"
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
    | .forAll .this (.stat .power .le (.const n) false) =>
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
    | .exists (.filter (.target 0) pred) =>
      let noun := toOracleStr pred { ctx with plural := false, capitalize := false }
      s!"it targets {indefinite noun} {noun}"
    | _ => toOracleStr c { ctx with capitalize := false }

def renderCda (ctx : PrintCtx) : CdaSpec → String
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
    if m.mode == .add && m.types.isEmpty && m.supertypes.isEmpty && !m.subtypes.isEmpty then
      let names := m.subtypes.toList.map CardSubtype.englishName
      let joined :=
        match names with
        | [] => ""
        | [a] => a
        | [a, b] => s!"{a} and {b}"
        | _ =>
          let init := names.dropLast
          let last := names.getLastD ""
          s!"{String.intercalate ", " init}, and {last}"
      s!"This card is also {indefinite joined} {joined}."
    else
      let subStr := String.intercalate " " (m.subtypes.toList.map CardSubtype.englishName)
      let typStr := String.intercalate " " (m.types.toList.map CardType.oracleWord)
      let combined := String.intercalate " " ([subStr, typStr].filter (!·.isEmpty))
      s!"This card is {indefinite combined} {combined}."
  | .allCreatureTypes => "This card is every creature type."
  | .allNonbasicLandTypes => "This land is every nonbasic land type."
  | .allCardNames => "This card has every card name."
  | .setColors cs =>
    if cs.isColorless then "This card is colorless."
    else if cs == ColorSet.ofList Color.all then "This card is all colors."
    else
      let names := Color.all.filter cs.contains |>.map Color.englishName
      s!"This card is {String.intercalate " and " names}."

def renderSubjectPhrase (ctx : PrintCtx) (subj : StaticSubject) (pluralDefault : Bool := false) :
    String × Bool :=
  match subj with
  | .self => ("This creature", false)
  | .matching f =>
    if f == StaticAbility.scopeEnchantedCreature then ("Enchanted creature", false)
    else if f == StaticAbility.scopeEquippedCreature then ("Equipped creature", false)
    else if f == StaticAbility.scopeFortifiedLand then ("Fortified land", false)
    else if f == StaticAbility.scopeEnchantedPermanent then ("Enchanted permanent", false)
    else
      (toOracleStr f { ctx with plural := pluralDefault, capitalize := true }, pluralDefault)

def renderScopeSubject (ctx : PrintCtx) (sc : ObjectFilter) : String × Bool :=
  if sc == StaticAbility.scopeSelf then ("this creature", false)
  else if sc == StaticAbility.scopeEquippedCreature then ("equipped creature", false)
  else if sc == StaticAbility.scopeFortifiedLand then ("fortified land", false)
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
  else if sc.zones == ZoneSetSpec.allZones && sc.pred == .sameAs .this then
    (ctx.selfRef, false)
  else if sc.zones == .stack && sc.pred == .all #[.isKind .permanentCard, .controlledBy .you] then
    ("permanent spells you control", true)
  else if sc.zones == ZoneSetSpec.allZones && sc.pred == .anyObject then
    ("all cards that aren't on the battlefield, spells, and permanents", true)
  else if sc.zones == ZoneSetSpec.allZones && sc.pred == .named .chosenOnSource then
    ("sources with the chosen name", true)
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
      if s.isCreatureType then (s!"{s.pluralName} you control", true)
      else (s!"{s} creatures you control", true)
    | [.battlefield], .all #[.hasSubtype (.literal s), .controlledBy .you] =>
      (s!"{s.pluralName} you control", true)
    | [.battlefield], .all #[.hasType .creature, .hasSubtype .chosenOnSource, .controlledBy .you] =>
      ("creatures you control of the chosen type", true)
    | [.battlefield], .all #[.otherThan .this, .hasType .creature, .hasSubtype .chosenOnSource, .controlledBy .you] =>
      ("each other creature you control of the chosen type", false)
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
    | [.battlefield], .any #[.sameAs .this, .pairedWith .this] =>
      ("each of those creatures", false)
    | _, _ => (toOracleStr sc { ctx with plural := true, capitalize := false }, true)

@[noinline] private def renderDynamicModifyPTPerPhrase? (inner : ValueExpr) : Option String :=
  match inner with
  | .aggregate .count .one (.inZones zs (.all ps)) =>
    if zs == .battlefield then
      if ps == #[.hasSubtype (.literal .mountain), .controlledBy .you] then
        some "each Mountain you control"
      else if ps == #[.otherThan .this, .hasType .artifact, .controlledBy .you] then
        some "each other artifact you control"
      else if ps == #[.hasSubtype (.literal .equipment), .attachedTo .this] then
        some "each Equipment attached to it"
      else if ps == #[.hasType .artifact, .isToken true, .controlledBy .you] then
        some "each artifact token you control"
      else none
    else if zs == .yourGraveyard then
      if ps == #[.isCard, .any #[.hasType .instant, .hasType .sorcery]] then
        some "each instant and sorcery card in your graveyard"
      else if ps == #[.isCard, .any #[.hasType .creature, .hasType .planeswalker]] then
        some "each creature and planeswalker card in your graveyard"
      else none
    else none
  | .playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7))) =>
    some "each graveyard with seven or more cards in it"
  | .playerMetric .partySize .you =>
    some "each creature in your party"
  | .counterCount (some k) .this =>
    some s!"each {k.oracleName} counter on this creature"
  | .aggregate .sum .timesAttackedThisTurn .candidate =>
    some "each time it has attacked this turn"
  | .colorCountAmong .attachedHost =>
    some "each of its colors"
  | _ => none

@[noinline] private def matchMulDivFloor? : ValueExpr → Option (Int × ValueExpr × Int)
  | .binary .mul (.const k) (.binary .divFloor inner (.const d)) => some (k, inner, d)
  | _ => none

@[noinline] private def matchNegatedExpr? : ValueExpr → Option ValueExpr
  | .binary .sub (.const 0) inner => some inner
  | _ => none

@[noinline] private def isUnspentManaYou : ValueExpr → Bool
  | .playerMetric .unspentMana .you => true
  | _ => false

@[noinline] private def isGraveyardDivSevenTimesTwo : ValueExpr → Bool
  | .binary .mul (.const 2) (.binary .divFloor (.playerMetric .graveyardSize .you) (.const 7)) => true
  | _ => false

@[noinline] private def renderDynamicModifyPTZeroToughness (ctx : PrintCtx) (verb : String)
    (pExpr : ValueExpr) : String :=
  let (k, inner) := unwrapScaled pExpr
  let perPhrase :=
    match inner with
    | .counterCount (some ck) .this => s!"each {ck.oracleName} counter on {ctx.selfRef}"
    | _ => (renderDynamicModifyPTPerPhrase? inner).getD (toOracleStr inner { ctx with capitalize := false })
  s!"{verb} {signedStat k}/+0 for {perPhrase}"

def renderDynamicModifyPT (ctx : PrintCtx) (verb : String) (p t : ValueExpr) : String :=
  match p, t with
  | .const pv, .const tv => s!"{verb} {signedStat pv}/{signedStat tv}"
  | .playerMetric (.unspentManaOfColor c1) .you, .playerMetric (.unspentManaOfColor c2) .you =>
    if c1 == c2 then s!"{verb} +1/+1 for each unspent {c1.englishName} mana you have"
    else s!"{verb} {printSignedValExpr ctx p}/{printSignedValExpr ctx t}"
  | _, _ =>
    if isUnspentManaYou p && isUnspentManaYou t then
      s!"{verb} +1/+1 for each unspent mana you have"
    else if t == .const 0 && isGraveyardDivSevenTimesTwo p then
      s!"{verb} +2/+0 for every seven cards in your graveyard"
    else if let (some (pk, inner1, d1), some (tk, inner2, d2)) :=
        (matchMulDivFloor? p, matchMulDivFloor? t) then
      if inner1 == inner2 && d1 == d2 && d1 > 0 then
        let innerS :=
          match inner1 with
          | .aggregate .count .one objs => toOracleStr objs { ctx with plural := true, capitalize := false }
          | _ => toOracleStr inner1 { ctx with capitalize := false }
        s!"{verb} {signedStat pk}/{signedStat tk} for every {englishNumber d1.toNat} {innerS}"
      else
        s!"{verb} {printSignedValExpr ctx p}/{printSignedValExpr ctx t}"
    else if t == .const 0 then
      renderDynamicModifyPTZeroToughness ctx verb p
    else if let (some pInner, some tInner) := (matchNegatedExpr? p, matchNegatedExpr? t) then
      if pInner == tInner && pInner != .chosenX then
        s!"{verb} -X/-X, where X is {toOracleStr pInner { ctx with capitalize := false }}"
      else
        s!"{verb} {printSignedValExpr ctx p}/{printSignedValExpr ctx t}"
    else if p == t && p != .chosenX then
      s!"{verb} +X/+X, where X is {toOracleStr p { ctx with capitalize := false }}"
    else
      s!"{verb} {printSignedValExpr ctx p}/{printSignedValExpr ctx t}"

def renderKeywordsAndWards (ks : Array KeywordAbility) : String :=
  if ks.size == 2 && KeywordAbility.hasFirstStrike ks && KeywordAbility.hasVigilance ks then
    "first strike and vigilance"
  else
    let formatSpecial (k : KeywordAbility) : String :=
      match k with
      | .ward cs =>
        if cs.isManaOnly then KeywordAbility.toOracleStr { capitalize := false } k
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}.\""
      | .outlast cs =>
        if cs.isManaOnly && !cs.isEmpty then KeywordAbility.toOracleStr { capitalize := false } k
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}\""
      | .reinforce _ cs =>
        if cs.isManaOnly && !cs.isEmpty then KeywordAbility.toOracleStr { capitalize := false } k
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}\""
      | .transfigure cs =>
        if cs.isManaOnly && !cs.isEmpty then KeywordAbility.toOracleStr { capitalize := false } k
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}\""
      | .transmute cs =>
        if cs.isManaOnly && !cs.isEmpty then KeywordAbility.toOracleStr { capitalize := false } k
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}\""
      | .escape cs =>
        if cs.isManaOnly && !cs.isEmpty then KeywordAbility.toOracleStr { capitalize := false } k
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}\""
      | .scavenge cs =>
        if cs.isManaOnly && !cs.isEmpty then KeywordAbility.toOracleStr { capitalize := false } k
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}\""
      | .offspring cs =>
        if cs.isManaOnly && !cs.isEmpty then KeywordAbility.toOracleStr { capitalize := false } k
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}\""
      | .reconfigure cs =>
        if cs.isManaOnly && !cs.isEmpty then KeywordAbility.toOracleStr { capitalize := false } k
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}\""
      | .recover cs =>
        if cs.isManaOnly && !cs.isEmpty then KeywordAbility.toOracleStr { capitalize := false } k
        else if cs.isEmpty then "recover"
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}\""
      | .fortify cs =>
        if cs.isManaOnly && !cs.isEmpty then KeywordAbility.toOracleStr { capitalize := false } k
        else if cs.isEmpty then "fortify"
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}\""
      | .auraSwap cs =>
        if cs.isManaOnly && !cs.isEmpty then KeywordAbility.toOracleStr { capitalize := false } k
        else if cs.isEmpty then "aura swap"
        else s!"\"{KeywordAbility.toOracleStr { capitalize := true } k}\""
      | _ => KeywordAbility.toOracleStr { capitalize := false } k
    let isSpecial : KeywordAbility → Bool
      | .ward _ => true
      | .outlast cs | .reinforce _ cs | .transfigure cs | .transmute cs | .escape cs | .scavenge cs | .offspring cs | .reconfigure cs | .recover cs | .fortify cs | .auraSwap cs => !cs.isManaOnly || cs.isEmpty
      | _ => false
    let nonSpecial := ks.filter (!isSpecial ·)
    let specials := ks.filter isSpecial
    if specials.isEmpty then KeywordAbility.joinedAnd ks
    else
      let specialStr := String.intercalate " and " (specials.toList.map formatSpecial)
      if nonSpecial.isEmpty then specialStr
      else s!"{KeywordAbility.joinedAnd nonSpecial} and {specialStr}"

def lowerFirstAscii (s : String) : String :=
  match s.toList with
  | [] => ""
  | ch :: cs => String.ofList (ch.toLower :: cs)

def finishRuleClause (isStatic : Bool) (s : String) : String :=
  if isStatic then
    let cap := capitalizeAscii s
    if cap.endsWith "." || cap.endsWith "\"" then cap else s!"{cap}."
  else s

def activationTagWord : ActivationMechanicTag → String
  | .powerUp => "power-up" | .exhaust => "exhaust" | .boast => "boast"
  | .equip _ => "equip" | .fortify => "fortify" | .auraSwap => "aura swap" | .cycling _ => "cycling" | .crew _ => "crew"
  | .saddle _ => "saddle" | .station => "station" | .loyalty => "loyalty"
  | .outlast => "outlast" | .ninjutsu => "ninjutsu" | .commanderNinjutsu => "commander ninjutsu"
  | .reinforce _ => "reinforce" | .transfigure => "transfigure" | .transmute => "transmute" | .scavenge => "scavenge"
  | .levelUp => "level up" | .shackle => "shackle" | .host => "host"
  | .equipmentSwap => "equipment swap" | .libraryNinjutsu => "library ninjutsu"
  | .reconfigureAttach | .reconfigureUnattach => "reconfigure"
  | .forecast => "forecast"
  | .craft => "craft"

@[noinline] private def ruleModPlayerRef (ctx : PrintCtx) (targets : TargetSpec)
    (anaphor0 : Array Nat) (pf : PlayerFilter) : String :=
  match pf with
  | { relation := .anyPlayer, pred := .matchesExpr pe } => printPlayerRef ctx targets pe anaphor0
  | _ => toOracleStr pf { ctx with capitalize := false }

@[noinline] private def ruleModPlayerRefPl (ctx : PrintCtx) (targets : TargetSpec)
    (anaphor0 : Array Nat) (isStatic : Bool) (pf : PlayerFilter) : String :=
  if isStatic then
    if pf == .opponent then "your opponents"
    else toOracleStr pf { ctx with plural := true, capitalize := false }
  else ruleModPlayerRef ctx targets anaphor0 pf

@[noinline] private def ruleModSubjPhrase (ctx : PrintCtx) (isStatic : Bool)
    (s : StaticSubject) : String × Bool :=
  if isStatic then renderSubjectPhrase ctx s
  else
    match s with
    | .self => (ctx.selfRef, false)
    | .matching f => (toOracleStr f { ctx with plural := true, capitalize := false }, false)

@[noinline] private def ruleModCondStr (ctx : PrintCtx) (isStatic : Bool) (c : Condition) : String :=
  if isStatic then renderConditionClause ctx c
  else toOracleStr c { ctx with capitalize := false }

@[noinline] private def printPlayerRuleMod (ctx : PrintCtx) (targets : TargetSpec)
    (anaphor0 : Array Nat) (isStatic : Bool) (pr : StaticPlayerRule) : String :=
  let fin := finishRuleClause isStatic
  let pRef := ruleModPlayerRef ctx targets anaphor0
  let pRefPl := ruleModPlayerRefPl ctx targets anaphor0 isStatic
  match pr with
  | .maxHandSize w none =>
    if w == .any then fin "players have no maximum hand size"
    else if isStatic || w == .you then fin "you have no maximum hand size"
    else fin s!"{pRef w} has no maximum hand size"
  | .maxHandSize w (some n) =>
    if isStatic || w == .you then fin s!"your maximum hand size is {n}"
    else fin s!"{pRef w}'s maximum hand size is {n}"
  | .maxHandSizeExpr w limit =>
    let poss :=
      if w == .you then "your"
      else if w == .opponent then "each opponent's"
      else s!"{pRef w}'s"
    fin s!"{poss} maximum hand size is equal to {toOracleStr limit { ctx with capitalize := false }}"
  | .maxHandSizeDelta w delta =>
    let poss :=
      if w == .you then "your"
      else if w == .opponent then "each opponent's"
      else s!"{pRef w}'s"
    if delta < 0 then
      fin s!"{poss} maximum hand size is reduced by {englishNumber (-delta).toNat}"
    else
      fin s!"{poss} maximum hand size is increased by {englishNumber delta.toNat}"
  | .additionalLands w n =>
    let cnt := if n == 1 then "an additional land" else s!"{englishNumber n} additional lands"
    if isStatic then
      if w == .any then fin s!"each player may play {cnt} on each of their turns"
      else if w == .opponent then fin s!"each opponent may play {cnt} on each of their turns"
      else if w == .you then fin s!"you may play {cnt} on each of your turns"
      else fin s!"{pRef w} may play {cnt} on each of their turns"
    else if w == .you then fin s!"you may play {cnt} this turn"
    else fin s!"{pRef w} may play {englishNumber n} additional land(s)"
  | .cantGainLife w => fin s!"{pRefPl w} can't gain life"
  | .cantLoseLife w => fin s!"{pRefPl w} can't lose life"
  | .cantDrawCards w => fin s!"{pRefPl w} can't draw cards"
  | .cantGetCounters w k? =>
    let kS := match k? with
      | some k => s!"{k.oracleName} counters"
      | none => "counters"
    fin s!"{pRefPl w} can't get {kS}"
  | .cantLoseGame w => fin s!"{pRef w} can't lose the game"
  | .dontLoseForZeroLife w => fin s!"{pRef w} don't lose the game for having 0 or less life"
  | .cantWinGame w =>
    let whoS := if w == .opponent then "your opponents" else pRefPl w
    fin s!"{whoS} can't win the game"
  | .cantSacrifice w pred fromOpp =>
    if fromOpp then
      let what := if pred == .anyObject then "permanents" else toOracleStr pred { ctx with plural := true, capitalize := false }
      fin s!"spells and abilities your opponents control can't cause {pRefPl w} to sacrifice {what}"
    else if isStatic && w == .any && pred == .sameAs .this then
      fin "this permanent can't be sacrificed"
    else
      fin s!"{pRefPl w} can't sacrifice {toOracleStr pred { ctx with plural := true, capitalize := false }}"
  | .cantAttack w => fin s!"{pRef w} can't attack"
  | .hexproof w q? =>
    let verb := if w == .you || isStatic then "have" else "has"
    match q? with
    | none => fin s!"{pRef w} {verb} hexproof"
    | some q => fin s!"{pRef w} {verb} hexproof from {toOracleStr q { ctx with capitalize := false }}"
  | .protectionFrom w q =>
    let verb := if w == .you || isStatic then "have" else "has"
    fin s!"{pRef w} {verb} protection from {toOracleStr q { ctx with capitalize := false }}"
  | .cantCastSpells w p onlyOutsideZone? fromZones =>
    if isStatic && w == .any && p == .named .chosenOnSource && onlyOutsideZone?.isNone && fromZones.isEmpty then
      fin "spells with the chosen name can't be cast"
    else
      let wS :=
        match w with
        | { relation := .opponent, pred } =>
          if pred == PlayerPred.any then pRefPl w
          else s!"each opponent who {toOracleStr pred { ctx with capitalize := false }}"
        | _ => if w == PlayerFilter.any then "players" else pRefPl w
      let spS :=
        match p with
        | .all #[] | .isKind .spell => "spells"
        | .isKind .permanentCard => "permanent spells"
        | .hasType t => s!"{t.oracleWord} spells"
        | .not (.hasType t) => s!"non{t.oracleWord} spells"
        | .shares .name (.linkedExile src) =>
          s!"spells with the same name as a card exiled with {toOracleStr src { ctx with plural := false, capitalize := false }}"
        | _ =>
          if isStatic then toOracleStr p { ctx with plural := true, capitalize := false }
          else s!"{toOracleStr p { ctx with capitalize := false }} spells"
      let zoneS :=
        if !fromZones.isEmpty then
          let zs := fromZones.toList.map fun
            | .graveyard => "graveyards"
            | .library => "libraries"
            | .hand => "hands"
            | z => z.englishName
          s!" from {String.intercalate " or " zs}"
        else
          match onlyOutsideZone? with
          | none => ""
          | some .hand => " from anywhere other than their hands"
          | some .exile => " from anywhere other than exile"
          | some z => s!" from anywhere other than {z.englishName}"
      fin s!"{wS} can't cast {spS}{zoneS}"
  | .activateAsThoughHaste _ sc =>
    if isStatic then
      let (subj, _) := renderScopeSubject ctx sc
      fin s!"you may activate abilities of {subj} as though those creatures had haste"
    else
      fin s!"activate abilities of {toOracleStr sc { ctx with capitalize := false }} as though they had haste"
  | .extraAbilityActivation tag sc n setMax =>
    if tag == .loyalty && setMax && isStatic then
      let (subj, _) := renderScopeSubject ctx sc
      let timesS := if n == 2 then "twice" else s!"{englishNumber n} times"
      fin s!"you may activate the loyalty abilities of {subj} {timesS} each turn rather than only once"
    else if tag == .loyalty && !setMax && !isStatic && n == 1 then
      let (subj, _) := renderScopeSubject ctx sc
      let subjSg := if subj == "planeswalkers you control" then "planeswalker you control" else subj
      fin s!"for each {subjSg}, you may activate one of its loyalty abilities once this turn as though none of its loyalty abilities have been activated this turn"
    else if isStatic then
      let (subj, _) := renderScopeSubject ctx sc
      match tag, n with
      | .powerUp, 1 => fin s!"each power-up ability of {subj} can be activated an additional time"
      | _, _ => fin s!"activated abilities of {subj} can be activated {englishNumber n} additional time(s)"
    else
      fin s!"activate {activationTagWord tag} abilities of {toOracleStr sc { ctx with capitalize := false }} {n} additional time(s)"
  | .lifeTotalCantChange w =>
    let whoS := pRef w
    let poss := if whoS == "you" then "your" else s!"{whoS}'s"
    fin s!"{poss} life total can't change"
  | .forbidAbilityActivation w tag =>
    if isStatic then
      match tag with
      | .powerUp => fin "power-up abilities can't be activated"
      | .loyalty => fin "players can't activate planeswalkers' loyalty abilities"
      | _ => fin "abilities can't be activated"
    else fin s!"{pRef w} can't activate {activationTagWord tag} abilities"
  | .gainDesignation w d =>
    if isStatic then
      fin s!"you get {printPlayerDesignation d} for the rest of the game"
    else
      match w, d with
      | .you, .citysBlessing => fin "you get the city's blessing"
      | .you, .enduringStory => fin "you get enduring story"
      | _, _ => fin s!"{pRef w} gets {printPlayerDesignation d}"
  | .controlPlayer w combatOnly extraTurnAfter =>
    let extraS := if extraTurnAfter then ". After that turn, that player takes an extra turn" else ""
    if combatOnly then fin s!"you control {pRef w} during their next combat phase{extraS}"
    else if isStatic then fin s!"you control {pRef w}{extraS}"
    else fin s!"you control {pRef w} during their next turn{extraS}"
  | .cantActivateAbilities w =>
    fin s!"{pRefPl w} can't activate abilities"
  | .playWithHandRevealed w =>
    if w == .you then fin "play with your hand revealed"
    else fin s!"{pRef w} plays with their hand revealed"
  | .maxSpellsPerTurn w lim p =>
    let whoS :=
      if w == .any then "each player"
      else if w == .opponent then "each opponent"
      else if w == .you then "you"
      else pRef w
    let spS :=
      if p == .anyObject || p == .isKind .spell then
        if lim == 1 then "one spell" else s!"{englishNumber lim} spells"
      else if p == .not (.hasType .creature) then
        if lim == 1 then "one noncreature spell" else s!"{englishNumber lim} noncreature spells"
      else
        let pS := toOracleStr (ObjectFilter.mk .stack p) { ctx with plural := lim != 1, capitalize := false }
        let pS := pS.replace " on the stack" ""
        s!"{englishNumber lim} {pS}"
    fin s!"{whoS} can't cast more than {spS} each turn"
  | .skipStep w st =>
    if w == .you then fin s!"skip your {st.englishName}"
    else fin s!"{pRef w} skips their {st.englishName}"
  | .cantPlayLands w =>
    let wS :=
      match w with
      | { relation := .opponent, pred } =>
        if pred == PlayerPred.any then pRefPl w
        else s!"each opponent who {toOracleStr pred { ctx with capitalize := false }}"
      | _ => if w == PlayerFilter.any then "players" else pRefPl w
    fin s!"{wS} can't play lands"
  | .cantPlayFromZone w z cardPred =>
    let wS := if w == PlayerFilter.any then "players" else pRefPl w
    let cardS :=
      if cardPred == .anyObject then "cards"
      else if cardPred == ObjectPred.hasType .land then "land cards"
      else
        let p := toOracleStr cardPred { ctx with plural := false, capitalize := false }
        if p.endsWith " card" then s!"{p}s" else s!"{p} cards"
    let zS := match z with
      | .hand => if w == PlayerFilter.you then "your hand" else "their hand"
      | .graveyard =>
        if w == PlayerFilter.you then "your graveyard"
        else if cardPred == ObjectPred.hasType .land then "graveyards"
        else "their graveyard"
      | .exile => "exile"
      | .library => if w == PlayerFilter.you then "your library" else "their library"
      | other => toString other
    fin s!"{wS} can't play {cardS} from {zS}"
  | .spendManaAsAnyColor w fromColor? forAbilitiesOfThisOnly spellPred? anyType abSrcPred? =>
    let whoS := if w == .you then "you" else pRef w
    let manaS := match fromColor? with
      | some c => s!"{c.englishName} mana"
      | none => "mana"
    let kindS := if anyType then "mana of any type" else "mana of any color"
    let forS :=
      if forAbilitiesOfThisOnly then s!" to pay the activation costs of {ctx.selfRef}'s abilities"
      else match abSrcPred? with
        | some ap => s!" to activate abilities of {toOracleStr ap { ctx with plural := true, capitalize := false }}"
        | none => match spellPred? with
          | some sp => s!" to cast {toOracleStr sp { ctx with plural := true, capitalize := false }} spells"
          | none => ""
    if anyType && fromColor?.isNone && !forAbilitiesOfThisOnly && abSrcPred?.isNone && spellPred?.isSome then
      fin s!"{whoS} can spend mana of any type{forS}"
    else
      fin s!"{whoS} may spend {manaS} as though it were {kindS}{forS}"
  | .controlWhileSearching w =>
    let whoS := if w == .opponent then "your opponents" else pRefPl w
    fin s!"you control {whoS} while they're searching their libraries"
  | .payLifeForColorlessAsManaAbility w =>
    if w == .you then fin "any time you could activate a mana ability, you may pay 1 life. If you do, add {C}"
    else fin s!"any time {pRef w} could activate a mana ability, they may pay 1 life. If they do, add \{C}"
  | .damageReducesLifeToAtLeastOne w =>
    if w == .you then fin "damage that would reduce your life total to less than 1 reduces it to 1 instead"
    else fin s!"damage that would reduce {pRef w}'s life total to less than 1 reduces it to 1 instead"
  | .damageDealtAsInfect w =>
    if w == .you then fin "all damage is dealt to you as though its source had infect"
    else fin s!"all damage is dealt to {pRef w} as though its source had infect"
  | .dontLoseUnspentMana w col? =>
    let colS := match col? with | some c => s!"{c.englishName} " | none => ""
    if isStatic || w == .you then fin s!"you don't lose unspent {colS}mana as steps and phases end"
    else fin s!"{pRef w} doesn't lose unspent {colS}mana as steps and phases end"
  | .mayPayLifeForColoredMana w col amt =>
    let whoS := if w == .you then "you" else pRef w
    fin s!"for each {ManaSymbol.colored col} in a cost, {whoS} may pay {amt} life rather than pay that mana"
  | .castSpellsOnlyAsSorcery w =>
    let (whoS, pron) :=
      if w == .opponent then ("each opponent", "they")
      else if w == .any then ("each player", "they")
      else if w == .you then ("you", "you")
      else (pRef w, "they")
    fin s!"{whoS} can cast spells only any time {pron} could cast a sorcery"
  | .mayActivateExhaustAsUnused w =>
    let whoS := if w == .you then "you" else pRef w
    fin s!"{whoS} may activate exhaust abilities as though they haven't been activated"
  | .maxDrawsPerTurn w lim =>
    let whoS :=
      if w == .any then "each player"
      else if w == .opponent then "each opponent"
      else if w == .you then "you"
      else pRef w
    let cardS := if lim == 1 then "one card" else s!"{englishNumber lim} cards"
    fin s!"{whoS} can't draw more than {cardS} each turn"
  | .maxLifeTotal w lim =>
    let poss := if w == .you then "your" else s!"{pRef w}'s"
    fin s!"{poss} life total can't be greater than {lim}"
  | .ignoreSorceryActivationTiming w =>
    let whoS := if w == .you then "you" else pRef w
    fin s!"{whoS} may activate abilities as though they didn't have \"Activate only as a sorcery\""
  | .loseAtEndOfTurn w =>
    let whoS := if w == .you then "you" else pRef w
    let loseV := if w == .you then "lose" else "loses"
    fin s!"at the beginning of this turn's end step, {whoS} {loseV} the game"
  | .gainLifeFromRadiation w =>
    if w == .you then fin "you gain life rather than lose life from radiation"
    else fin s!"{pRef w} gains life rather than loses life from radiation"
  | .drawFromBottom w =>
    if w == .you then fin "you draw cards from the bottom of your library rather than the top"
    else fin s!"{pRef w} draws cards from the bottom of their library rather than the top"
  | .extraVote w count optional =>
    let whoS := if w == .you then "you" else pRef w
    let mayW := if optional then "may vote" else "vote"
    let timesS := if count == 1 then "an additional time" else s!"{englishNumber count} additional times"
    fin s!"while voting, {whoS} {mayW} {timesS}"
  | .cantSacrificeOrExileFromOwnTriggers w pred =>
    let whoS := if w == .you then "you" else pRef w
    let what := toOracleStr pred { ctx with plural := true, capitalize := false }
    fin s!"triggered abilities {whoS} control can't cause {whoS} to sacrifice or exile {what}"

@[noinline] private def printMayPlayFromRule (ctx : PrintCtx) (targets : TargetSpec)
    (anaphor0 : Array Nat) (isStatic : Bool) (who : PlayerFilter) (z : ZoneKind) (p : ObjectPred)
    (lands linked anyC free once : Bool) (z2? : Option ZoneKind)
    (enterCtr? : Option CounterKind) (asBeam cantRetSrc : Bool)
    (zo? : Option PlayerFilter) (extraCost? : Option CostSpec)
    (altCost? : Option CostSpec) (thisCardOnly : Bool)
    (grantDieExileGainLife? : Option Nat)
    (asSneak : Bool := false) (enterCounterCreaturesOnly : Bool := false)
    (exiledThisTurnOnly : Bool := false) (perPermanentTypeEachTurn : Bool := false)
    (asFlash : Bool := false) (duringYourTurnOnly : Bool := false)
    (castAnyTypeMana : Bool := false) (payLifeInsteadOfMana : Bool := false)
    (asWarp : Bool := false) (asBlitz : Bool := false) (entersTapped : Bool := false)
    (grantHaste : Bool := false) (onlyLifeLossMana : Bool := false)
    (onceLandAndOnceSpellEachTurn : Bool := false) (asBestow : Bool := false)
    (enterAddSubtype? : Option CardSubtype := none)
    (notOwnedByCaster : Bool := false)
    (exileIfWouldLeaveBattlefield : Bool := false)
    (reflexiveCreateFood : Bool := false) : String :=
  let fin := finishRuleClause isStatic
  let pRef := ruleModPlayerRef ctx targets anaphor0
  if notOwnedByCaster && who == .any && z == .exile && !lands && linked && once && duringYourTurnOnly && p == .anyObject then
    let anyS := if castAnyTypeMana || anyC then ", and mana of any type can be spent to cast it" else ""
    fin s!"during each player's turn, that player may cast a spell from among the cards they don't own exiled with {ctx.selfRef}{anyS}"
  else if onceLandAndOnceSpellEachTurn && z == .graveyard && lands && duringYourTurnOnly &&
      zo? == some .any && p == .history .putIntoGraveyardFromLibraryThisTurn then
    fin "during each of your turns, you may play a land and cast a spell from among cards in graveyards that were put there from libraries this turn"
  else if once && z == .graveyard && !lands && p == .history .milledThisTurn && zo?.isNone && !free && z2?.isNone && enterCtr?.isNone then
    fin "once during each of your turns, you may cast a spell from among cards in your graveyard that were milled this turn"
  else if asBestow then
    let fromS := match z with
      | .graveyard => "your graveyard"
      | .exile => "exile"
      | .library => "the top of your library"
      | _ => z.englishName
    if thisCardOnly then
      fin s!"you may cast this card from {fromS} using its bestow ability"
    else
      let what :=
        if p == .anyObject then "cards"
        else s!"{toOracleStr p { ctx with plural := false, capitalize := false }} cards"
      fin s!"you may cast {what} from {fromS} using their bestow abilities"
  else if asBlitz then
    let fromS := match z with
      | .graveyard => "your graveyard"
      | .exile => "exile"
      | .library => "the top of your library"
      | _ => z.englishName
    if thisCardOnly then
      fin s!"you may cast this card from {fromS} using its blitz ability"
    else
      let what :=
        if p == .anyObject then "cards"
        else s!"{toOracleStr p { ctx with plural := false, capitalize := false }} cards"
      fin s!"you may cast {what} from {fromS} using their blitz abilities"
  else if asWarp then
    let fromS := match z with
      | .graveyard => "your graveyard"
      | .exile => "exile"
      | .library => "the top of your library"
      | _ => z.englishName
    if thisCardOnly then
      fin s!"you may cast this card from {fromS} using its warp ability"
    else
      let what :=
        if p == .anyObject then "cards"
        else s!"{toOracleStr p { ctx with plural := false, capitalize := false }} cards"
      fin s!"you may cast {what} from {fromS} using their warp abilities"
  else if perPermanentTypeEachTurn && z == .graveyard && lands then
    fin "during each of your turns, you may play a land and cast a permanent spell of each permanent type from your graveyard"
  else if payLifeInsteadOfMana && z == .library && lands && p == .anyObject && !linked && !once && z2?.isNone && zo?.isNone then
    fin "you may play cards from the top of your library. If you cast a spell this way, pay life equal to its mana value rather than pay its mana cost"
  else if payLifeInsteadOfMana && z == .graveyard && lands && p == .history .surveilledIntoGraveyardThisTurn && !linked && !once && z2?.isNone && zo?.isNone then
    fin "you may play lands and cast spells from among cards in your graveyard you've surveilled this turn. If you cast a spell this way, you pay life equal to its mana value rather than paying its mana cost"
  else
  let plainFlags := who == .you && !linked && !anyC && !free && !once && z2?.isNone && enterCtr?.isNone && !asBeam && !asSneak && zo?.isNone && extraCost?.isNone && altCost?.isNone && !thisCardOnly && grantDieExileGainLife?.isNone && !exiledThisTurnOnly && !perPermanentTypeEachTurn && !asFlash && !duringYourTurnOnly && !castAnyTypeMana && !payLifeInsteadOfMana && !asBlitz && !asBestow && !entersTapped && !grantHaste && !onlyLifeLossMana && !onceLandAndOnceSpellEachTurn && enterAddSubtype?.isNone && !notOwnedByCaster && !exileIfWouldLeaveBattlefield && !reflexiveCreateFood
  if plainFlags && z == .graveyard && p == .hasType .land && lands then
    fin "you may play lands from your graveyard"
  else if plainFlags && z == .graveyard && p == .isKind .permanentCard && lands then
    fin "you may play lands and cast permanent spells from your graveyard"
  else if plainFlags && z == .graveyard && lands && (match p with | .hasSubtype (.literal _) => true | _ => false) then
    match p with
    | .hasSubtype (.literal sub) => fin s!"you may play {sub.pluralName} from your graveyard"
    | _ => fin "you may play lands from your graveyard"
  else if plainFlags && z == .graveyard && p == .anyObject && !lands then
    fin "you may cast spells from your graveyard"
  else if plainFlags && z == .library && p == .hasType .creature && !lands then
    fin "you may cast creature spells from the top of your library"
  else if plainFlags && z == .library && p == .hasType .land && lands then
    fin "you may play lands from the top of your library"
  else if plainFlags && z == .library && p == ObjectPred.historic && lands then
    fin "you may play historic lands and cast historic spells from the top of your library"
  else if plainFlags && z == .library && p == .hasSupertype .snow && lands then
    fin "you may play snow lands and cast snow spells from the top of your library"
  else if plainFlags && z == .library && p == .anyObject && lands then
    fin "you may play lands and cast spells from the top of your library"
  else if z == .exile && lands && linked && p == .anyObject && !anyC && !free && !once && z2?.isNone && enterCtr?.isNone && !asBeam && zo?.isNone && extraCost?.isNone && !duringYourTurnOnly && !payLifeInsteadOfMana && !asFlash && !castAnyTypeMana && !asWarp && !asBlitz && !entersTapped && !grantHaste && !onlyLifeLossMana && !exiledThisTurnOnly && !perPermanentTypeEachTurn && !thisCardOnly && altCost?.isNone && grantDieExileGainLife?.isNone then
    if isStatic then fin "you may play cards exiled with this permanent"
    else fin "you may play cards exiled with this"
  else if z == .exile && !lands && linked && asFlash && duringYourTurnOnly && (castAnyTypeMana || anyC) && !free && !once && z2?.isNone && enterCtr?.isNone && !asBeam && zo?.isNone then
    fin "during your turn, you may cast cards exiled with this permanent and you may cast them as though they had flash. Mana of any type can be spent to cast those spells"
  else if z == .exile && !lands && linked && anyC && !free && !once && z2?.isNone && enterCtr?.isNone && !asBeam && zo?.isNone then
    if isStatic then fin "you may cast the exiled card, and mana of any type can be spent to cast that spell"
    else fin "you may cast any from exile exiled with this using mana of any type"
  else if asBeam then
    if isStatic then
      let what := if p == .anyObject then "each card" else s!"each {toOracleStr p { ctx with plural := false, capitalize := false }} card"
      let tail := if cantRetSrc then s!" {capitalizeAscii ctx.selfRef} can't be beamed up to cast a spell this way." else ""
      s!"{capitalizeAscii what} in your graveyard has beam me up. The beam me up cost is equal to that spell's mana cost.{tail}"
    else "each card in your graveyard has beam me up"
  else if asSneak then
    let what :=
      if p == .anyObject then "spells"
      else if p == .hasType .creature then "creature spells"
      else s!"{toOracleStr p { ctx with plural := false, capitalize := false }} spells"
    let fromS := match z with
      | .graveyard => "your graveyard"
      | .library => "the top of your library"
      | .exile => "exile"
      | _ => z.englishName
    fin s!"you may cast {what} from {fromS} using their sneak abilities"
  else if !isStatic && z == .graveyard && !lands && once && p == .hasType .creature && enterCtr?.isSome && enterAddSubtype?.isSome then
    let k := enterCtr?.getD .finality
    let sub := enterAddSubtype?.getD .vampire
    s!"you may cast a creature spell from your graveyard this turn. If you do, it enters with {k.countersPhrase 1} on it and is {indefinite sub.englishName} {sub.englishName} in addition to its other types"
  else if z == .exile && !lands && linked && zo? == some .you && enterCtr?.isSome && !once && !free && !anyC && z2?.isNone && extraCost?.isNone && altCost?.isNone then
    let k := enterCtr?.getD .finality
    let pS :=
      if p == .anyObject then "spells"
      else
        let base := toOracleStr p { ctx with plural := false, capitalize := false }
        if base.endsWith " spell" then s!"{base}s" else s!"{base} spells"
    fin s!"you may cast {pS} from among cards you own exiled with {ctx.selfRef}. If you cast a spell this way, that creature enters with {k.countersPhrase 1} on it"
  else if let some ownerPf := zo? then
    let ownerS := s!"{pRef ownerPf}'s"
    let zPhrase := match z with
      | .hand => s!"{ownerS} hand"
      | .graveyard => s!"{ownerS} graveyard"
      | .library => s!"the top of {ownerS} library"
      | _ => z.englishName
    let whatS :=
      if p == .anyObject && lands then "play lands and cast spells"
      else if p == .anyObject then "cast spells"
      else if lands then s!"play {toOracleStr p { ctx with plural := true, capitalize := false }}"
      else s!"cast {toOracleStr p { ctx with plural := true, capitalize := false }}"
    fin s!"you may {whatS} from {zPhrase}"
  else if isStatic then
    if z == .hand && !lands && !linked && !anyC && free && !once && z2?.isNone && enterCtr?.isNone && altCost?.isNone && !thisCardOnly && grantDieExileGainLife?.isNone &&
        p == .stat .manaValue .le (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))) false then
      "You may cast spells with mana value less than or equal to the number of creatures you control from your hand without paying their mana costs."
    else
      let zonePhrase (zk : ZoneKind) : String := match zk with
        | .library => "the top of your library"
        | .graveyard => "your graveyard"
        | .hand => "your hand"
        | .exile => "exile"
        | .outside => "outside the game"
        | _ => zk.englishName
      let fromS :=
        if linked && z == .exile then
          let thisTurnS := if exiledThisTurnOnly then " this turn" else ""
          s!"among cards exiled with {ctx.selfRef}{thisTurnS}"
        else match z2? with
        | some z2 => s!"{zonePhrase z} or from {zonePhrase z2}"
        | none => zonePhrase z
      let verb := if lands then "play" else "cast"
      let oncePfx :=
        if once then (if duringYourTurnOnly then "Once during each of your turns, you" else "Once each turn, you")
        else "You"
      let dieGainS := match grantDieExileGainLife? with
        | some n => s!" If you do, it gains \"When this permanent is put into a graveyard from the battlefield, exile it and you gain {n} life.\""
        | none => ""
      let leaveExileS :=
        if exileIfWouldLeaveBattlefield then
          " If you do, it gains \"If this permanent would leave the battlefield, exile it instead of putting it anywhere else.\""
        else ""
      let foodS := if reflexiveCreateFood then " When you do, create a Food token." else ""
      if thisCardOnly || p == .sameAs .this then
        let freeS := if free then " without paying its mana cost" else ""
        let altS := match altCost? with
          | some ac => s!" by paying {ac.toNotation} rather than paying its mana cost"
          | none => ""
        let anyS := if anyC then ", and mana of any type can be spent to cast it" else ""
        let ctrS := match enterCtr? with
          | some k => s!" If you do, it enters with {k.countersPhrase 1} on it."
          | none => ""
        let extraS := match extraCost? with
          | some ec => s!" by {lowerFirstAscii ec.toInlinePhrase} in addition to paying its other costs"
          | none => ""
        let tapS := if entersTapped then " If you cast a spell this way, it enters tapped." else ""
        let hasteS := if grantHaste then " If you cast a creature spell this way, it gains haste until end of turn." else ""
        s!"{oncePfx} may {verb} this card from {fromS}{freeS}{altS}{anyS}{extraS}.{ctrS}{tapS}{hasteS}{dieGainS}{leaveExileS}{foodS}"
      else if once && lands && z == .graveyard && grantDieExileGainLife?.isSome &&
          p == .any #[.hasType .land, .all #[.isKind .permanentCard, .stat .manaValue .le (.const 3) false]] then
        s!"Once during each of your turns, you may play a land from your graveyard or cast a permanent spell with mana value 3 or less from your graveyard.{dieGainS}"
      else if !once && lands && (z == .library || z == .graveyard) &&
          (match p with | .any ps => ps.size >= 2 && ps[0]? == some (.hasType .land) | _ => false) then
        let rest := match p with | .any ps => ps.extract 1 ps.size | _ => #[]
        let restNames := rest.toList.map fun rp =>
          match rp with
          | .hasSubtype (.literal s) => s.englishName
          | .hasType t => t.oracleWord
          | other => toOracleStr other { ctx with plural := false, capitalize := false }
        let restStr :=
          match restNames with
          | [a] => a
          | [a, b] => s!"{a} or {b}"
          | xs =>
            match xs.reverse with
            | last :: revInit => s!"{String.intercalate ", " revInit.reverse}, or {last}"
            | [] => ""
        let ctrS := match enterCtr? with
          | some k =>
            if enterCounterCreaturesOnly then
              s!" If you cast a creature spell this way, that creature enters with an additional {k.oracleName} counter on it."
            else
              s!" If you cast a spell this way, it enters with {k.countersPhrase 1} on it."
          | none => ""
        let fromZ := zonePhrase z
        match rest.toList with
        | [.stat .manaValue op v false] =>
          let pS := (toOracleStr (ObjectPred.stat .manaValue op v false) { ctx with plural := false, capitalize := false }).replace "permanent " ""
          s!"You may play lands and cast spells {pS} from {fromZ}.{ctrS}"
        | _ =>
          s!"You may play lands and cast {restStr} spells from {fromZ}.{ctrS}"
      else
        let (p, fromS) : ObjectPred × String :=
          if z == .graveyard then
            let gyOtherHist : ObjectPred := .history .putIntoGraveyardFromOtherThanBattlefieldThisTurn
            let hasOtherHist : Bool :=
              match p with
              | .all ps => ps.contains gyOtherHist
              | other => other == gyOtherHist
            if hasOtherHist then
              let pClean :=
                match p with
                | .all ps => ObjectPred.andAll (ps.filter (· != gyOtherHist))
                | _ => .anyObject
              (pClean, "among cards in your graveyard that were put there from anywhere other than the battlefield this turn")
            else (p, fromS)
          else (p, fromS)
        let what :=
          if once then
            if p == .anyObject then (if lands then "a card" else "a spell")
            else if p == .isKind .permanentCard then "a permanent card"
            else
              match p with
              | .stat .manaValue _ _ _ =>
                let pS := (toOracleStr p { ctx with plural := false, capitalize := false }).replace "permanent " ""
                if lands then s!"a card {pS}" else s!"a spell {pS}"
              | .all #[.isKind .permanentCard, .stat .manaValue op v false] =>
                let pS := (toOracleStr (ObjectPred.stat .manaValue op v false) { ctx with plural := false, capitalize := false }).replace "permanent " ""
                if lands then s!"a permanent card {pS}" else s!"a permanent spell {pS}"
              | _ =>
                if lands then
                  if p == ObjectPred.historic then "a historic land or cast a historic spell"
                  else
                    let pS := toOracleStr p { ctx with plural := false, capitalize := false }
                    let noun := if pS.contains "card" then pS else s!"{pS} card"
                    s!"{indefinite noun} {noun}"
                else
                  let pS := (toOracleStr (ObjectFilter.mk .stack p) { ctx with plural := false, capitalize := false }).replace " on the stack" ""
                  let noun := if pS.contains "spell" then pS else s!"{pS} spell"
                  s!"{indefinite noun} {noun}"
          else
            if p == .anyObject then (if lands then "cards" else "spells")
            else if !lands && p == .hasType .creature then "creature spells"
            else if !lands && (match p with | .hasSubtype (.literal _) => true | _ => false) then
              match p with
              | .hasSubtype (.literal sub) => s!"{sub.englishName} spells"
              | _ => toOracleStr p { ctx with plural := true, capitalize := false }
            else if !lands && p == .all #[.hasType .creature, .hasSubtype .chosenOnSource] then "creature spells of the chosen type"
            else if !lands && p == .any #[.hasType .artifact, .colorCount .eq 0] then "artifact spells and colorless spells"
            else if !lands && (match p with | .any #[.hasSubtype (.literal _), .not (.hasType .creature)] => true | _ => false) then
              match p with
              | .any #[.hasSubtype (.literal sub), .not (.hasType .creature)] => s!"{sub.englishName} spells and noncreature spells"
              | _ => toOracleStr p { ctx with plural := true, capitalize := false }
            else toOracleStr p { ctx with plural := true, capitalize := false }
        let freeS := if free then " without paying their mana costs" else ""
        let flashS := if asFlash then " as though they had flash" else ""
        let turnPfx := if duringYourTurnOnly && !once then "During your turn, you" else oncePfx
        let altS := match altCost? with
          | some ac => s!" by paying {ac.toNotation} rather than paying their mana costs"
          | none => ""
        let anyS := if anyC || castAnyTypeMana then ", and mana of any type can be spent to cast them" else ""
        let extraS := match extraCost? with
          | some ec => s!" by {lowerFirstAscii ec.toInlinePhrase} in addition to paying their other costs"
          | none => ""
        let ctrS := match enterCtr? with
          | some k =>
            if enterCounterCreaturesOnly then
              s!" If you cast a creature spell this way, that creature enters with an additional {k.oracleName} counter on it."
            else
              s!" If you cast a spell this way, it enters with {k.countersPhrase 1} on it."
          | none => ""
        let tapS := if entersTapped then " If you cast a spell this way, it enters tapped." else ""
        let hasteS := if grantHaste then " If you cast a creature spell this way, it gains haste until end of turn." else ""
        let lifeManaS := if onlyLifeLossMana then " Spend only mana produced by abilities that require you to lose life to cast spells this way." else ""
        let payLifeS := if payLifeInsteadOfMana then " If you cast a spell this way, pay life equal to its mana value rather than pay its mana cost." else ""
        s!"{turnPfx} may {verb} {what} from {fromS}{flashS}{freeS}{altS}{anyS}{extraS}.{ctrS}{tapS}{hasteS}{lifeManaS}{payLifeS}{dieGainS}{leaveExileS}{foodS}"
  else if extraCost?.isSome then
    let what :=
      if p == .anyObject then (if lands then "cards" else "spells")
      else if !lands && p == .hasType .creature then "creature spells"
      else toOracleStr p { ctx with plural := true, capitalize := false }
    let fromS :=
      match z with
      | .graveyard => "your graveyard"
      | .exile => "exile"
      | .library => "the top of your library"
      | _ => z.englishName
    let extraS := match extraCost? with
      | some ec => s!" by {lowerFirstAscii ec.toInlinePhrase} in addition to paying their other costs"
      | none => ""
    let ctrS := match enterCtr? with
      | some k => s!" If you cast a spell this way, it enters with {k.countersPhrase 1} on it."
      | none => ""
    s!"you may {if lands then "play" else "cast"} {what} from {fromS}{extraS}.{ctrS}"
  else
    let zS := match z2? with | some z2 => s!"{z.englishName} or {z2.englishName}" | none => z.englishName
    let onceS := if once then "once during each of your turns, " else if duringYourTurnOnly then "during your turn, " else ""
    let thisTurnS := if exiledThisTurnOnly then " this turn" else ""
    let flashS := if asFlash then " as though they had flash" else ""
    let ctrS := match enterCtr? with | some k => s!" (enters with {k.countersPhrase 1})" | none => ""
    let tapS := if entersTapped then " (enters tapped)" else ""
    let hasteS := if grantHaste then " (gains haste)" else ""
    let payLifeS := if payLifeInsteadOfMana then " (pay life instead of mana)" else ""
    s!"{onceS}you may {if lands then "play" else "cast"} {toOracleStr p { ctx with capitalize := false }} from {zS}{if linked then " exiled with this" else ""}{thisTurnS}{flashS}{if anyC || castAnyTypeMana then " using mana of any type" else ""}{if free then " without paying their mana costs" else ""}{ctrS}{tapS}{hasteS}{payLifeS}"

@[noinline] private def printRulebreakerRule (ctx : PrintCtx) (isStatic : Bool)
    (spec : RulebreakerSpec) : String :=
  let fin := finishRuleClause isStatic
  let body :=
    match spec with
    | .noMaxDeckSize =>
      "Rulebreaker — A deck with this commander has no maximum deck size"
    | .anyColorIdentity pred anyBasic =>
      if !anyBasic && pred == .hasType .land then
        "Rulebreaker — A deck with this commander can have any land cards"
      else
        let predS :=
          match pred with
          | .any ps =>
            if h : ps.size = 2 then
              match ps[0]'(by omega), ps[1]'(by omega) with
              | .all #[.hasType .artifact, .hasType .creature], .hasSubtype (.literal sub) =>
                if sub == CardSubtype.equipment then "artifact creature and Equipment cards"
                else s!"artifact creature and {sub.englishName} cards"
              | _, _ => s!"{toOracleStr pred { ctx with plural := false, capitalize := false }} cards"
            else s!"{toOracleStr pred { ctx with plural := false, capitalize := false }} cards"
          | .all #[.hasType .creature, .stat .manaValue .ge (.const n) false] =>
            s!"creature cards with mana value {n} or greater"
          | .hasSubtype (.literal sub) => s!"{sub.englishName} cards"
          | .hasType t => s!"{t.oracleWord} cards"
          | _ => s!"{toOracleStr pred { ctx with plural := false, capitalize := false }} cards"
        let basicS := if anyBasic then " and any basic land cards" else ""
        s!"Rulebreaker — A deck with this commander can have {predS} of any color identity{basicS}"
    | .extraColorFor pred anyBasic =>
      let predS :=
        if pred == .any #[.hasType .instant, .hasType .sorcery] then "instant and sorcery cards"
        else s!"{toOracleStr pred { ctx with plural := false, capitalize := false }} cards"
      let basicS := if anyBasic then ", and your deck can have any basic land cards" else ""
      s!"Rulebreaker — If this card is your commander, the color identity of {predS} in your deck can include one color of your choice not in your commander's color identity{basicS}"
    | .chooseCommanderColor =>
      s!"If {ctx.selfRef} is your commander, choose a color before the game begins. {capitalizeAscii ctx.selfRef} is the chosen color"
  fin body

@[noinline] private def printPlayRuleMod (ctx : PrintCtx) (targets : TargetSpec)
    (anaphor0 : Array Nat) (isStatic : Bool) (pr : StaticPlayRule) : String :=
  let fin := finishRuleClause isStatic
  match pr with
  | .lookAtTopOfLibrary _ true => fin "play with the top card of your library revealed"
  | .lookAtTopOfLibrary _ false => fin "you may look at the top card of your library any time"
  | .mayPlayFrom who z p lands linked anyC free once z2? enterCtr? asBeam cantRetSrc zo? extraCost? altCost? thisCardOnly grantDieExileGainLife? asSneak enterCtrCreaturesOnly exiledThisTurnOnly perPermType asFlash duringYourTurnOnly castAnyTypeMana payLifeInsteadOfMana asWarp asBlitz entersTapped grantHaste onlyLifeLossMana onceLandAndOnceSpellEachTurn asBestow enterAddSub? notOwned exileIfLeaveBf reflFood =>
    printMayPlayFromRule ctx targets anaphor0 isStatic who z p lands linked anyC free once z2? enterCtr? asBeam cantRetSrc zo? extraCost? altCost? thisCardOnly grantDieExileGainLife? asSneak enterCtrCreaturesOnly exiledThisTurnOnly perPermType asFlash duringYourTurnOnly castAnyTypeMana payLifeInsteadOfMana asWarp asBlitz entersTapped grantHaste onlyLifeLossMana onceLandAndOnceSpellEachTurn asBestow enterAddSub? notOwned exileIfLeaveBf reflFood
  | .castAsThoughFlash who p ts nth nextOnly extraCost? sacAtCleanup =>
    if ts && sacAtCleanup then
      fin "you may cast this spell as though it had flash. If you cast it any time a sorcery couldn't have been cast, the controller of the permanent it becomes sacrifices it at the beginning of the next cleanup step"
    else if ts then
      match extraCost? with
      | some ec => fin s!"you may cast this spell as though it had flash if you {ec.toInlinePhrase} as an additional cost to cast it"
      | none => fin "you may cast this spell as though it had flash"
    else if nextOnly then
      let pS := if p == .all #[] then "" else s!"{toOracleStr p { ctx with plural := false, capitalize := false }} "
      fin s!"you may cast the next {pS}spell you cast as though it had flash"
    else if isStatic then
      let actorS := if who == .any then "any player" else "you"
      if p == .hasType .creature && nth == some 1 then
        fin "the first creature spell you cast each turn can be cast as though it had flash"
      else if p == .all #[] && nth.isNone then
        fin s!"{actorS} may cast spells as though they had flash"
      else
        fin s!"{actorS} may cast {toOracleStr (ObjectPred.all #[p, .isKind .spell]) { ctx with plural := true, capitalize := false }} as though they had flash"
    else
      let nthS := match nth with | some n => s!" (nth={n})" | none => ""
      if p == .all #[] || p == .anyObject then
        s!"you may cast spells as though they had flash{nthS}"
      else
        s!"you may cast {toOracleStr (ObjectPred.all #[p, .isKind .spell]) { ctx with plural := true, capitalize := false }} as though they had flash{nthS}"
  | .spellCantBeCountered none false => fin "this spell can't be countered"
  | .spellCantBeCountered none true => fin "spells and abilities can't be countered"
  | .spellCantBeCountered (some .anyObject) false => fin "spells can't be countered"
  | .spellCantBeCountered (some .anyObject) true => fin "spells and abilities can't be countered"
  | .spellCantBeCountered (some p) incAb =>
    let abS := if incAb then " and abilities" else ""
    if p == .controlledBy .you then fin s!"spells{abS} you control can't be countered"
    else
      match p with
      | .all ps =>
        if ps.contains (.controlledBy .you) then
          let rest := ObjectPred.andAll (ps.filter (· != .controlledBy .you))
          if rest == .anyObject then fin s!"spells{abS} you control can't be countered"
          else match rest with
            | .stat .manaValue .ge (.const n) false =>
              fin s!"spells{abS} you control with mana value {n} or greater can't be countered"
            | _ =>
              fin s!"{toOracleStr rest { ctx with plural := false, capitalize := false }} spells{abS} you control can't be countered"
        else fin s!"{toOracleStr p { ctx with plural := isStatic, capitalize := false }} spells{abS} can't be countered"
      | _ => fin s!"{toOracleStr p { ctx with plural := isStatic, capitalize := false }} spells{abS} can't be countered"
  | .spellCantBeCopied none => fin "this spell can't be copied"
  | .spellCantBeCopied (some p) =>
    fin s!"{toOracleStr p { ctx with plural := isStatic, capitalize := false }} spells can't be copied"
  | .nextSpellCantBeCountered _ p =>
    if isStatic || p == .anyObject then fin "the next spell you cast can't be countered"
    else fin s!"the next {toOracleStr (ObjectPred.all #[p, .isKind .spell]) { ctx with plural := false, capitalize := false }} you cast can't be countered"
  | .grantKeywordToSpells who p kw nextOnly nth? duringYourTurn manaSpentPred? gainAsYouCast fromZone? notFromZone? costEqMana count =>
    let kwS0 :=
      if costEqMana then
        match kw with
        | .replicate _ => "replicate"
        | .flashback _ => "flashback"
        | .escape _ => "escape"
        | _ => KeywordAbility.toOracleStr { capitalize := false } kw
      else KeywordAbility.toOracleStr { capitalize := false } kw
    let kwS :=
      if count > 1 then
        s!"\"{String.intercalate ", " (capitalizeAscii kwS0 :: List.replicate (count - 1) kwS0)}.\""
      else kwS0
    let whoCastS :=
      if who == .you then "you cast"
      else if who == .any then "players cast"
      else
        let pS := ruleModPlayerRef ctx targets anaphor0 who
        s!"{pS} casts"
    let whoCastSp := if whoCastS.isEmpty then "" else s!" {whoCastS}"
    let eqCostS := if costEqMana then s!". The {kwS} cost is equal to its mana cost" else ""
    let hasOneOrMoreColors : Bool :=
      match p with
      | .colorCount .ge 1 => true
      | .all ps => ps.contains (.colorCount .ge 1)
      | _ => false
    if hasOneOrMoreColors && !nextOnly && nth?.isNone && manaSpentPred?.isNone && !gainAsYouCast && fromZone?.isNone && notFromZone?.isNone && !costEqMana then
      let stripped : ObjectPred :=
        match p with
        | .colorCount .ge 1 => .anyObject
        | .all ps => ObjectPred.andAll (ps.filter (· != ObjectPred.colorCount .ge 1))
        | other => other
      let pS :=
        match stripped with
        | .anyObject => ""
        | .hasSupertype s => s!"{s.oracleWord} "
        | .hasType t => s!"{t.oracleWord} "
        | .hasColor (.literal c) => s!"{c.englishName} "
        | .hasSubtype (.literal s) => s!"{s.englishName} "
        | .not (.hasType t) => s!"non{t.oracleWord} "
        | _ => s!"{toOracleStr stripped { ctx with plural := false, capitalize := false }} "
      fin s!"each {pS}spell{whoCastSp} that's one or more colors has {kwS}"
    else
      let (pCore0, fromHandS0) : ObjectPred × String :=
        match p with
        | .castFrom .hand => (.anyObject, " from your hand")
        | .all ps =>
          if ps.contains (.castFrom .hand) then
            (ObjectPred.andAll (ps.filter (· != .castFrom .hand)), " from your hand")
          else (p, "")
        | other => (other, "")
      let fromHandS : String :=
        match fromZone?, notFromZone? with
        | some .exile, _ => " from exile"
        | some .graveyard, _ => " from your graveyard"
        | some .hand, _ => " from your hand"
        | some .library, _ => " from the top of your library"
        | some z, _ => s!" from {z.englishName}"
        | none, some .hand =>
          if who == .you then " from anywhere other than your hand"
          else " from anywhere other than their hand"
        | none, some z => s!" from anywhere other than {z.englishName}"
        | none, none => fromHandS0
      let (pCore, permS) : ObjectPred × String :=
        match pCore0 with
        | .isKind .permanentCard => (.anyObject, "permanent ")
        | .all ps =>
          if ps.contains (.isKind .permanentCard) then
            (ObjectPred.andAll (ps.filter (· != .isKind .permanentCard)), "permanent ")
          else (pCore0, "")
        | other => (other, "")
      let (pCore, trailingWithS) : ObjectPred × String :=
        match pCore with
        | .all #[.colorCount .eq 0, .stat .manaValue .ge (.const n) false] =>
          (.colorCount .eq 0, s!" with mana value {n} or greater")
        | .stat .manaValue .ge (.const n) false =>
          (.anyObject, s!" with mana value {n} or greater")
        | other => (other, "")
      let pCoreS :=
        match pCore with
        | .anyObject => ""
        | .colorCount .eq 0 => "colorless "
        | .not (.hasType t) => s!"non{t.oracleWord} "
        | _ => s!"{toOracleStr pCore { ctx with plural := false, capitalize := false }} "
      let pS := pCoreS ++ permS
      let mspS :=
        match manaSpentPred? with
        | some .fromTreasure => " that mana from a Treasure was spent to cast"
        | some .fromSnow => " that {S} was spent to cast"
        | some .fromSource => " that mana produced by this permanent was spent to cast"
        | some (.ofColor c) => s!" that {c.englishName} mana was spent to cast"
        | some (.amount _ n) => s!" that {n} or more mana was spent to cast"
        | some (.colorCount _ n) => s!" that {n} or more colors of mana were spent to cast"
        | some (.withRider _) => " that rider mana was spent to cast"
        | some .byAnotherPlayer => " that another player spent mana to cast"
        | some (.manaTypes _) => " that specific mana was spent to cast"
        | none => ""
      if let some n := nth? then
        let ord := if n == 1 then "first" else if n == 2 then "second" else s!"{n}th"
        let turnS := if duringYourTurn then "during each of your turns" else "each turn"
        fin s!"the {ord} {pS}spell{whoCastSp}{fromHandS} {turnS}{trailingWithS}{mspS} has {kwS}{eqCostS}"
      else if nextOnly then fin s!"the next {pS}spell{whoCastSp}{fromHandS}{trailingWithS}{mspS} has {kwS}{eqCostS}"
      else if gainAsYouCast then fin s!"{pS}spells{whoCastSp}{fromHandS}{trailingWithS}{mspS} gain {kwS} as you cast them{eqCostS}"
      else fin s!"{pS}spells{whoCastSp}{fromHandS}{trailingWithS}{mspS} have {kwS}{eqCostS}"
  | .grantForetell _ p red =>
    let what :=
      if p == .anyObject then "each card in your hand"
      else if p == .not (.hasType .land) then "each nonland card in your hand"
      else if p == .all #[.not (.hasType .land), .not (.hasKeyword (.param .foretell))] then
        "each nonland card in your hand without foretell"
      else s!"each {toOracleStr p { ctx with plural := false, capitalize := false }} card in your hand"
    fin s!"{what} has foretell. Its foretell cost is equal to its mana cost reduced by \{{red}}"
  | .grantEscape _ p cs =>
    let what :=
      if p == .anyObject then "each card"
      else if p == .not (.hasType .land) then "each nonland card"
      else s!"each {toOracleStr p { ctx with plural := false, capitalize := false }} card"
    let extraS := cs.toInlinePhrase
    fin s!"{what} in your graveyard has escape. The escape cost is equal to the card's mana cost plus {extraS}"
  | .grantFlashback _ p cs? =>
    let what :=
      if p == .sameAs .this then "this card"
      else if p == .anyObject then "each card"
      else if p == .all #[.not (.hasSubtype (.literal .lesson)), .any #[.hasType .instant, .hasType .sorcery]] then
        "each non-Lesson instant and sorcery card"
      else s!"each {toOracleStr p { ctx with plural := false, capitalize := false }} card"
    match cs? with
    | none =>
      fin s!"{what} in your graveyard has flashback. The flashback cost is equal to that card's mana cost"
    | some cs =>
      let fbS :=
        if cs.isManaOnly && !cs.isEmpty then s!"flashback {cs.manaCost}"
        else s!"flashback—{cs.toNotation}"
      fin s!"{what} in your graveyard has {fbS}"
  | .grantMayhem _ p cs? =>
    let what :=
      if p == .anyObject then "each card"
      else if p == .not (.hasType .land) then "each nonland card"
      else s!"each {toOracleStr p { ctx with plural := false, capitalize := false }} card"
    match cs? with
    | none =>
      fin s!"{what} in your graveyard has mayhem. The mayhem cost is equal to its mana cost"
    | some cs =>
      let mS :=
        if cs.isManaOnly && !cs.isEmpty then s!"mayhem {cs.manaCost}"
        else s!"mayhem—{cs.toNotation}"
      fin s!"{what} in your graveyard has {mS}"
  | .grantMadness _ p cs? =>
    let what :=
      if p == .anyObject then "each card"
      else if p == .not (.hasType .land) then "each nonland card"
      else s!"each {toOracleStr p { ctx with plural := false, capitalize := false }} card"
    match cs? with
    | none =>
      fin s!"{what} you own that isn't on the battlefield has madness. The madness cost is equal to its mana cost"
    | some cs =>
      let mS :=
        if cs.isManaOnly && !cs.isEmpty then s!"madness {cs.manaCost}"
        else s!"madness—{cs.toNotation}"
      fin s!"{what} you own that isn't on the battlefield has {mS}"
  | .grantEmerge _ p q? cs? =>
    let what :=
      if p == .anyObject then "each spell"
      else if p == .not (.hasType .land) then "each nonland spell"
      else s!"each {toOracleStr p { ctx with plural := false, capitalize := false }} spell"
    let fromS :=
      match q? with
      | none => ""
      | some q => s!" from {KeywordAbility.emergeQualityPhrase ctx q}"
    match cs? with
    | none =>
      fin s!"{what} you cast has emerge{fromS}. The emerge cost is equal to its mana cost"
    | some cs =>
      let emS := KeywordAbility.toOracleStr { ctx with capitalize := false } (.emerge cs q?)
      fin s!"{what} you cast has {emS}"
  | .grantMiracle _ p _ (some red) =>
    let what :=
      if p == .anyObject then "each card"
      else s!"each {toOracleStr p { ctx with plural := false, capitalize := false }} card"
    fin s!"{what} in your hand has miracle. Its miracle cost is equal to its mana cost reduced by \{{red}}"
  | .grantMiracle _ p cs none =>
    let what :=
      if p == .anyObject then "each card"
      else s!"each {toOracleStr p { ctx with plural := false, capitalize := false }} card"
    let mirS :=
      if cs.isManaOnly && !cs.isEmpty then s!"miracle {cs.manaCost}"
      else s!"miracle—{cs.toNotation}"
    fin s!"{what} you draw has {mirS}"
  | .grantSneak _ p cs =>
    let what :=
      if p == .anyObject then "cards"
      else if p == .hasType .creature then "creature cards"
      else s!"{toOracleStr p { ctx with plural := false, capitalize := false }} cards"
    let snkS :=
      if cs.isManaOnly && !cs.isEmpty then s!"sneak {cs.manaCost}"
      else s!"sneak—{cs.toNotation}"
    fin s!"{what} in your graveyard have {snkS}"
  | .grantWarp _ p cs =>
    let what :=
      match p with
      | .anyObject => "cards"
      | .any ps =>
        String.intercalate " and " (ps.toList.map fun sub =>
          s!"{toOracleStr sub { ctx with plural := false, capitalize := false }} cards")
      | other => s!"{toOracleStr other { ctx with plural := false, capitalize := false }} cards"
    let warpS :=
      if cs.isManaOnly && !cs.isEmpty then s!"warp {cs.manaCost}"
      else s!"warp—{cs.toNotation}"
    fin s!"{what} in your hand have {warpS}"
  | .grantPlotTopOfLibrary w =>
    let poss := if w == PlayerFilter.you then "your" else s!"{ruleModPlayerRef ctx targets anaphor0 w}'s"
    fin s!"the top card of {poss} library has plot. The plot cost is equal to its mana cost"
  | .mayPlotFrom w fromZone cardPred =>
    let whoS := if w == PlayerFilter.you then "you" else ruleModPlayerRef ctx targets anaphor0 w
    let zoneS := match fromZone with
      | .library => if w == PlayerFilter.you then "the top of your library" else "the top of their library"
      | .graveyard => if w == PlayerFilter.you then "your graveyard" else "their graveyard"
      | .exile => "exile"
      | z => z.englishName
    let what :=
      if cardPred == .anyObject then "cards"
      else if cardPred == .not (.hasType .land) then "nonland cards"
      else s!"{toOracleStr cardPred { ctx with plural := false, capitalize := false }} cards"
    fin s!"{whoS} may plot {what} from {zoneS}"
  | .castRestriction .isYourTurn =>
    fin "cast this spell only during your turn"
  | .castRestriction (.beforeStep st) =>
    fin s!"cast this spell only before the {st.englishName}"
  | .castRestriction (.any #[.not .isYourTurn, .cmp .gt (.playerMetric .turnsTakenThisGame .you) (.const 3)])
  | .castRestriction (.cmp .gt (.playerMetric .turnsTakenThisGame .you) (.const 3)) =>
    fin "you can't cast this spell during your first, second, or third turns of the game"
  | .castRestriction c =>
    if isStatic then fin s!"you can't cast this spell unless {renderConditionClause ctx c}"
    else s!"cast this spell only if {toOracleStr c { ctx with capitalize := false }}"
  | .mayBeginOnBattlefield notStarting withCounter? exileHand =>
    let nsS := if notStarting then " and you're not the starting player" else ""
    let ctrS := match withCounter? with
      | some k => s!" with {k.countersPhrase 1} on it"
      | none => ""
    let exS := if exileHand then ". If you do, exile a card from your hand" else ""
    if isStatic then
      fin s!"if this card is in your opening hand{nsS}, you may begin the game with it on the battlefield{ctrS}{exS}"
    else s!"you may begin the game with this card on the battlefield{ctrS}{exS}"
  | .canBeCommander =>
    if isStatic then fin "this planeswalker can be your commander"
    else "this card can be your commander"
  | .rulebreaker spec =>
    printRulebreakerRule ctx isStatic spec
  | .activateLoyaltyAsInstant _ p =>
    if isStatic then fin "you may activate loyalty abilities of planeswalkers you control on any player's turn any time you could cast an instant"
    else s!"you may activate loyalty abilities of {toOracleStr p { ctx with capitalize := false }} any time you could cast an instant"
  | .maxXValue limit =>
    fin s!"X can't be greater than {toOracleStr limit { ctx with capitalize := false }}"
  | .cardsNotOnBattlefieldHaveFlash w cardPred =>
    let what :=
      if cardPred == .anyObject then "cards"
      else if cardPred == .hasType .creature then "creature cards"
      else s!"{toOracleStr cardPred { ctx with plural := false, capitalize := false }} cards"
    let ownS := if w == .you then "you own" else s!"{ruleModPlayerRef ctx targets anaphor0 w} owns"
    fin s!"{what} {ownS} that aren't on the battlefield have flash"
  | .cascadeMayPutLandTapped _ =>
    fin "as you cascade, you may put a land card from among the exiled cards onto the battlefield tapped"
  | .cantSpendManaToCast =>
    fin "you can't spend mana to cast this spell"
  | .mulliganAction .exileHandAndDraw =>
    fin "any time you could mulligan and this card is in your hand, you may exile all the cards from your hand, then draw that many cards"
  | .mulliganAction (.revealAndLookTop n) =>
    fin s!"any time you could mulligan and this card is in your hand, you may reveal this card and look at the top {englishNumber n} cards of your library"
  | .lookAtOpponentsFaceDown w =>
    if w == .you then fin "you may look at face-down creatures your opponents control any time"
    else fin s!"{ruleModPlayerRef ctx targets anaphor0 w} may look at face-down creatures their opponents control any time"
  | .activateEquipAsInstant w =>
    if w == .you then fin "you may activate equip abilities any time you could cast an instant"
    else fin s!"{ruleModPlayerRef ctx targets anaphor0 w} may activate equip abilities any time they could cast an instant"
  | .castOnlyFromZone z =>
    let zS := match z with | .graveyard => "your graveyard" | .exile => "exile" | .hand => "your hand" | _ => z.englishName
    fin s!"you may cast this card from {zS}, but not from anywhere else"
  | .mayRevealOpeningHandUpkeepLook lookCount keepTopCount =>
    let keepS := if keepTopCount == 1 then "one" else englishNumber keepTopCount
    fin s!"you may reveal this card from your opening hand. If you do, at the beginning of your first upkeep, look at the top {englishNumber lookCount} cards of your library. You may put {keepS} of those cards back on top of your library. Exile the rest"

@[noinline] private def printCombatRuleMod (ctx : PrintCtx) (targets : TargetSpec)
    (dur? : Option DurationExpr) (anaphor0 : Array Nat) (isStatic : Bool)
    (cr : StaticCombatRule) : String :=
  let fin := finishRuleClause isStatic
  let pRef := ruleModPlayerRef ctx targets anaphor0
  let subjPhrase := ruleModSubjPhrase ctx isStatic
  let condStr := ruleModCondStr ctx isStatic
  match cr with
  | .cantAttack s => fin s!"{(subjPhrase s).1} can't attack"
  | .cantAttackAlone s => fin s!"{(subjPhrase s).1} can't attack alone"
  | .canOnlyAttackAlone s => fin s!"{(subjPhrase s).1} can only attack alone"
  | .cantBlockAlone s => fin s!"{(subjPhrase s).1} can't block alone"
  | .cantAttackUnless s c => fin s!"{(subjPhrase s).1} can't attack unless {condStr c}"
  | .attackTax ap df cs inclPw perCtr dyn? =>
    if let some dynV := dyn? then
      let apS := toOracleStr ap { ctx with plural := true, capitalize := false }
      let tgtS :=
        if inclPw then
          if df == .you then "you or planeswalkers you control" else s!"{pRef df} or planeswalkers {pRef df} controls"
        else pRef df
      fin s!"{apS} can't attack {tgtS} unless their controller pays \{X} for each of those creatures, where X is {toOracleStr dynV { ctx with capitalize := false }}"
    else if perCtr && inclPw then
      let apS := toOracleStr ap { ctx with plural := false, capitalize := false }
      let tgtS := if df == .you then "you or planeswalkers you control" else s!"{pRef df} or planeswalkers {pRef df} controls"
      fin s!"each {apS} can't attack {tgtS} unless its controller pays \{X}, where X is the number of counters on that creature"
    else if inclPw then
      let apS := toOracleStr ap { ctx with plural := true, capitalize := false }
      let tgtS := if df == .you then "you or planeswalkers you control" else s!"{pRef df} or planeswalkers {pRef df} controls"
      fin s!"{apS} can't attack {tgtS} unless their controller pays {cs.toNotation} for each of those creatures"
    else if isStatic || ap == .hasType .creature then fin s!"creatures can't attack you unless their controller pays {cs.toNotation} for each of those creatures"
    else s!"{toOracleStr ap { ctx with capitalize := false }} creatures can't attack you unless their controller pays {cs.toNotation}"
  | .attackPlaneswalkerTax ap pp cs =>
    if isStatic then fin s!"creatures can't attack planeswalkers you control unless their controller pays {cs.toNotation} for each of those creatures"
    else s!"{toOracleStr ap { ctx with capitalize := false }} can't attack {toOracleStr pp { ctx with capitalize := false }} unless their controller pays {cs.toNotation}"
  | .blockTax bp cs =>
    if isStatic && bp == .hasType .creature then
      fin s!"creatures can't block unless their controller pays {cs.toNotation} for each of those creatures"
    else
      let bpS := toOracleStr bp { ctx with plural := true, capitalize := false }
      fin s!"{bpS} can't block unless their controller pays {cs.toNotation} for each of those creatures"
  | .cantAttackPlayer (.hasType .creature) _ (some (.sameAs .this)) false =>
    fin s!"{ctx.selfRef} can't be attacked"
  | .cantAttackPlayer (.hasType .creature) { relation := .anyPlayer, pred := .not .castOrPutNontokenDuringLastTurn } none true =>
    fin "creatures can't attack a player unless that player cast a spell or put a nontoken permanent onto the battlefield during their last turn"
  | .cantAttackPlayer ap df pp? incl =>
    let apS := if ap == .sameAs .this then ctx.selfRef else toOracleStr ap { ctx with plural := isStatic, capitalize := false }
    let dfS := pRef df
    let tgtS :=
      match incl, pp? with
      | true, some pp => s!"{dfS} or {toOracleStr pp { ctx with plural := true, capitalize := false }}"
      | true, none => dfS
      | false, some pp => toOracleStr pp { ctx with plural := true, capitalize := false }
      | false, none => dfS
    fin s!"{apS} can't attack {tgtS}"
  | .attacksEachCombatIfAble s tgt? unless? otherThan? tgtObj? playerOnly =>
    if let some toObj := tgtObj? then
      let (subj, pl) :=
        match s with
        | .matching { zones := { zones := #[.battlefield], .. }, pred } =>
          (toOracleStr pred { ctx with plural := true, capitalize := false }, true)
        | _ => subjPhrase s
      let toS := printObjRef ctx targets toObj anaphor0
      let durS :=
        match dur? with
        | some (.duringNextTurnOf _) => ""
        | some .untilEndOfTurn => " this turn"
        | some .untilEndOfCombat => " this combat"
        | _ => " each combat"
      fin s!"{subj} {if pl then "attack" else "attacks"} {toS}{durS} if able"
    else if !isStatic && dur? == some .untilEndOfTurn && tgt? == some (.ownerOf .candidate) && unless?.isNone && otherThan?.isNone && !playerOnly then
      fin "each of them attacks its owner this turn if able"
    else if !isStatic && dur? == some .untilEndOfCombat && s == .self && unless?.isNone && otherThan?.isNone && !playerOnly then
      match tgt? with
      | some who => fin s!"{ctx.selfRef} attacks {printPlayerRef ctx targets who anaphor0} this combat if able"
      | none => fin s!"{ctx.selfRef} attacks this combat if able"
    else if !isStatic && dur? == some .duringNextCombat && s == .self && tgt?.isNone && unless?.isNone && otherThan?.isNone && !playerOnly then
      fin s!"{ctx.selfRef} attacks that combat if able"
    else if !isStatic && dur? == some .untilEndOfTurn && tgt?.isNone && unless?.isNone && otherThan?.isNone && !playerOnly &&
        (match s with | .matching _ => true | _ => false) then
      let (subj, pl) := subjPhrase s
      fin s!"{subj} {if pl then "attack" else "attacks"} this turn if able"
    else
    let (subj, pl) :=
      if !isStatic && otherThan?.isSome && s == .matching { zones := .battlefield, pred := .hasType .creature } then
        ("each creature", false)
      else subjPhrase s
    let tgtS := match tgt? with
      | some who => s!" {printPlayerRef ctx targets who anaphor0}"
      | none => if playerOnly then " a player" else ""
    let otherS := match otherThan? with
      | some who =>
        let whoS := printPlayerRef ctx targets who anaphor0
        s!" and {if pl then "attack" else "attacks"} a player other than {whoS} if able"
      | none => ""
    let unlS := match unless? with
      | some c => s!" unless {condStr c}"
      | none => ""
    fin s!"{subj} {if pl then "attack" else "attacks"}{tgtS} each combat if able{otherS}{unlS}"
  | .goaded s =>
    let (subj, pl) := subjPhrase s
    fin s!"{subj} {if pl then "are" else "is"} goaded"
  | .mayExertAsItAttacks s onlyOnce =>
    let subj := (subjPhrase s).1
    if isStatic && onlyOnce then
      fin s!"if {subj.toLower} hasn't been exerted this turn, you may exert it as it attacks"
    else fin s!"you may exert {if isStatic then subj.toLower else subj} as it attacks"
  | .attackDespiteDefender s oppAttackedLastTurn =>
    let tgtS := if oppAttackedLastTurn then " players who attacked you during their last turn" else ""
    if isStatic then
      match s with
      | .self => fin s!"this creature can attack{tgtS} as though it didn't have defender"
      | .matching sc =>
        let (subj, _) := renderScopeSubject ctx sc
        fin s!"{subj} can attack{tgtS} as though they didn't have defender"
    else s!"{(subjPhrase s).1} can attack{tgtS} as though it didn't have defender"
  | .maxAttackersPerPermanent s n =>
    if isStatic then
      let word := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
      let tgtS := match s with
        | .self => "this planeswalker"
        | .matching sc => (renderScopeSubject ctx sc).1
      fin s!"no more than {word} can attack {tgtS} each combat"
    else s!"no more than {n} creature(s) can attack {(subjPhrase s).1} each combat"
  | .maxAttackersAtPlayer df n =>
    let word := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
    let dfS := if df == .you then "you" else pRef df
    fin s!"no more than {word} can attack {dfS} each combat"
  | .cantAttackPlayerAlreadyAttackedThisTurn s =>
    fin s!"{(subjPhrase s).1} can't attack a player it has already attacked this turn"
  | .cantAttackOwner s =>
    fin s!"{(subjPhrase s).1} can't attack its owner"
  | .cantBlock s none =>
    let turnS := if !isStatic && dur? == some .untilEndOfTurn then " this turn" else ""
    fin s!"{(subjPhrase s).1} can't block{turnS}"
  | .cantBlock s (some c) => fin s!"{(subjPhrase s).1} can't block unless {condStr c}"
  | .cantBlockMatching (.sameAs .this) (.not inner) =>
    fin s!"this creature can block only {toOracleStr (ObjectFilter.mk .battlefield (.all #[.hasType .creature, inner])) { ctx with plural := true, capitalize := false }}"
  | .cantBlockMatching (.sameAs .attachedHost) ap =>
    fin s!"enchanted creature can't block {toOracleStr ap { ctx with plural := isStatic, capitalize := false }}"
  | .cantBlockMatching bp ap =>
    fin s!"{toOracleStr bp { ctx with plural := isStatic, capitalize := false }} can't block {toOracleStr ap { ctx with plural := isStatic, capitalize := false }}"
  | .maxBlockersPerPlayer w n =>
    let whoS :=
      if w == .opponent then "each opponent"
      else if w == .any then "each player"
      else if w == .you then "you"
      else pRef w
    let word := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
    let combatS := if !isStatic && dur? == some .untilEndOfCombat then " this combat" else ""
    fin s!"{whoS} can't block with more than {word}{combatS}"
  | .maxAttackersEachCombat n =>
    let word := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
    fin s!"no more than {word} can attack each combat"
  | .maxBlockersEachCombat n =>
    let word := if n == 1 then "one creature" else s!"{englishNumber n} creatures"
    fin s!"no more than {word} can block each combat"
  | .cantBeBlocked s =>
    if isStatic then
      match s with
      | .self => fin "this creature can't be blocked"
      | .matching sc => fin s!"{(renderScopeSubject ctx sc).1} can't be blocked"
    else s!"{(subjPhrase s).1} can't be blocked"
  | .cantBeBlockedBy s (.not inner) =>
    if isStatic then
      fin s!"{(subjPhrase s).1} can't be blocked except by {toOracleStr inner { ctx with plural := true, capitalize := false }}"
    else
      let bpS := toOracleStr (ObjectPred.not inner) { ctx with plural := false, capitalize := false }
      fin s!"{(subjPhrase s).1} can't be blocked by {bpS}"
  | .cantBeBlockedBy s bp =>
    let bpS :=
      if isStatic && bp == .isToken true then "tokens"
      else toOracleStr bp { ctx with plural := isStatic, capitalize := false }
    fin s!"{(subjPhrase s).1} can't be blocked by {bpS}"
  | .minBlockers s n =>
    fin s!"{(subjPhrase s).1} can't be blocked except by {englishNumber n} or more creatures"
  | .maxBlockers s n =>
    fin s!"{(subjPhrase s).1} can't be blocked by more than {englishNumber n} creature(s)"
  | .mustBeBlockedIfAble s =>
    fin s!"{(subjPhrase s).1} must be blocked if able"
  | .mustBlockIfAble s =>
    let turnS := if !isStatic && dur? == some .untilEndOfTurn then " this turn" else ""
    fin s!"{(subjPhrase s).1} blocks{turnS} if able"
  | .mustAttackOrBlockIfAble s =>
    let turnS := if !isStatic && dur? == some .untilEndOfTurn then " this turn" else ""
    fin s!"{(subjPhrase s).1} attacks or blocks{turnS} if able"
  | .mustBlockObject s target =>
    let turnS :=
      if isStatic then ""
      else if dur? == some .untilEndOfCombat then " this combat"
      else if dur? == some .untilEndOfTurn then " this turn"
      else ""
    let subj :=
      match s with
      | .matching { pred := .sameAs (.target i), .. } =>
        if anaphor0.contains i then "it" else printSlotRef targets i "target creature"
      | _ => (subjPhrase s).1
    fin s!"{subj} blocks {printObjRef ctx targets target anaphor0}{turnS} if able"
  | .mustBeBlockedByAll s =>
    let turnS := if !isStatic && dur? == some .untilEndOfTurn then " this turn" else ""
    let subj :=
      match s with
      | .self => if isStatic then "this creature" else ctx.selfRef
      | .matching { pred := .sameAs (.target i), .. } =>
        if anaphor0.contains i then "it" else printSlotRef targets i "target creature"
      | .matching sc =>
        if sc == StaticAbility.scopeEnchantedCreature then "enchanted creature"
        else if sc == StaticAbility.scopeEquippedCreature then "equipped creature"
        else toOracleStr sc { ctx with plural := false, capitalize := false }
    fin s!"all creatures able to block {subj}{turnS} do so"
  | .assignCombatDamageByToughness sc onlyGt =>
    if isStatic then
      let (subj, _) := renderScopeSubject ctx sc
      if onlyGt then
        let head := if subj == "creatures you control" then "each creature you control" else subj
        fin s!"{head} with toughness greater than its power assigns combat damage equal to its toughness rather than its power"
      else fin s!"{subj} assign combat damage equal to their toughness rather than their power"
    else match sc.pred with
      | .sameAs (.target i) =>
        let subj := if anaphor0.contains i then "it" else printSlotRef targets i "target creature"
        if onlyGt then s!"{subj} assigns combat damage equal to toughness if greater"
        else s!"{subj} assigns combat damage equal to its toughness rather than its power"
      | _ => s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} assign combat damage equal to toughness{if onlyGt then " if greater" else ""}"
  | .assignNegativePowerAsPositive s =>
    if isStatic then fin "if this creature's power is negative, it assigns combat damage as though its power were positive"
    else s!"{(subjPhrase s).1} assigns negative power as positive"
  | .mayAssignDamageAsUnblocked sc =>
    if sc == StaticAbility.scopeSelf then
      fin "you may have this creature assign its combat damage as though it weren't blocked"
    else if sc == StaticAbility.scopeEnchantedCreature then
      fin "enchanted creature's controller may have it assign its combat damage as though it weren't blocked"
    else
      let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
      fin s!"for each {noun}, you may have that creature assign its combat damage as though it weren't blocked"
  | .cantAttackWithParity w par =>
    let whoS := if w == .you then "you" else pRef w
    let parS := match par with | .odd => "an odd" | .even => "an even" | _ => "the chosen parity"
    fin s!"{whoS} can't attack with {parS} number of creatures"
  | .canBlockAnyNumber s =>
    fin s!"{(subjPhrase s).1} can block any number of creatures"
  | .assignCombatDamageByManaValue sc =>
    let (subj, _) := renderScopeSubject ctx sc
    fin s!"{subj} assign combat damage equal to their mana value rather than their power"
  | .assignsNoCombatDamage s =>
    let durS := if dur? == some .untilEndOfCombat then " this combat" else ""
    fin s!"{(subjPhrase s).1} assigns no combat damage{durS}"
  | .mustBeBlockedByMatching s bp =>
    let bpS := toOracleStr bp { ctx with plural := false, capitalize := false }
    fin s!"{(subjPhrase s).1} must be blocked by {indefinite bpS} {bpS} if able"
  | .cantBeBlockedUnlessAttackingOwner s =>
    fin s!"{(subjPhrase s).1} can't be blocked unless it's attacking its owner or a permanent its owner controls"
  | .canBlockAdditional s n =>
    let cntS := if n == 1 then "an additional creature" else s!"{englishNumber n} additional creatures"
    fin s!"{(subjPhrase s).1} can block {cntS} each combat"
  | .cantBeBlockedUnlessAllBlock s =>
    fin s!"{(subjPhrase s).1} can't be blocked unless all creatures defending player controls block it"
  | .youChooseBlockers =>
    fin "you choose which creatures block this combat and how those creatures block"
  | .attackNearestOpponent _ =>
    fin "each player may attack only the nearest opponent in the last chosen direction and planeswalkers controlled by that opponent"
  | .mustAttackWithAtLeastOne who tgt includePw =>
    let whoS := if who == .opponent then "each opponent"
      else if who == .any then "each player"
      else toOracleStr who { ctx with capitalize := false }
    let tgtS := if tgt == .you then "you" else toOracleStr tgt { ctx with capitalize := false }
    let pwS := if includePw then
      if tgt == .you then " or a planeswalker you control" else s!" or a planeswalker {tgtS} controls"
      else ""
    fin s!"{whoS} must attack {tgtS}{pwS} with at least one creature each combat if able"

@[noinline] private def printTriggerRuleMod (ctx : PrintCtx) (targets : TargetSpec)
    (anaphor0 : Array Nat) (isStatic : Bool) (tr : StaticTriggerRule) : String :=
  let fin := finishRuleClause isStatic
  match tr with
  | .extraTrigger sc n ev? incEmb includeControlledSpellsPred? =>
    let embS := if incEmb then " or an emblem you own" else ""
    if isStatic then
      match includeControlledSpellsPred? with
      | some spPred =>
        let spS := toOracleStr (ObjectFilter.mk .stack spPred) { ctx with plural := false, capitalize := false }
        let spS := (spS.replace " on the stack" "").trimAscii.copy
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        let nounS := if noun.startsWith "another " then noun else s!"{indefinite noun} {noun}"
        fin s!"if a triggered ability of {indefinite spS} {spS} you control or {nounS} triggers, that ability triggers an additional time"
      | none =>
      match ev? with
      | some (.gainedLife _) =>
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        fin s!"if you gaining life causes a triggered ability of {indefinite noun} {noun}{embS} to trigger, that ability triggers an additional time"
      | some (.drewCard _) =>
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        fin s!"if a player drawing a card causes a triggered ability of {indefinite noun} {noun}{embS} to trigger, that ability triggers an additional time"
      | some (.permanentEntered pred _) =>
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        let entS := toOracleStr pred { ctx with plural := false, capitalize := false }
        fin s!"if {indefinite entS} {entS} entering causes a triggered ability of {indefinite noun} {noun}{embS} to trigger, that ability triggers an additional time"
      | some (.attackedWith pred _ _) =>
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        let atkS := toOracleStr pred { ctx with plural := false, capitalize := false }
        fin s!"if {indefinite atkS} {atkS} attacking causes a triggered ability of {indefinite noun} {noun}{embS} to trigger, that ability triggers an additional time"
      | some (.permanentDied pred _) =>
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        let diedS := toOracleStr pred { ctx with plural := false, capitalize := false }
        let subjStr :=
          if sc.pred == .sameAs .this then "this creature"
          else s!"{indefinite noun} {noun}"
        fin s!"if {indefinite diedS} {diedS} dying causes a triggered ability of {subjStr}{embS} to trigger, that ability triggers an additional time"
      | some (.castOrCopySpell pred) =>
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        let spS := toOracleStr (ObjectFilter.mk .stack pred) { ctx with plural := false, capitalize := false }
        let spS := (spS.replace " on the stack" "").trimAscii.copy
        fin s!"if you casting or copying {indefinite spS} {spS} causes a triggered ability of {indefinite noun} {noun} to trigger, that ability triggers an additional time"
      | some (.dealtDamage true false 1 (some srcPred) true) =>
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        let srcS := toOracleStr srcPred { ctx with plural := false, capitalize := false }
        fin s!"if {indefinite srcS} {srcS} dealing combat damage to a player causes a triggered ability of {indefinite noun} {noun}{embS} to trigger, that ability triggers an additional time"
      | some (.turnedFaceUp pred) =>
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        let tfuS :=
          if pred == .isFaceDown true then "a face-down permanent"
          else if pred == .anyObject then "a permanent"
          else
            let s := toOracleStr pred { ctx with plural := false, capitalize := false }
            s!"{indefinite s} {s}"
        fin s!"if turning {tfuS} face up causes a triggered ability of {indefinite noun} {noun}{embS} to trigger, that ability triggers an additional time"
      | some (.permanentDealtDamage pred) =>
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        let dS := toOracleStr pred { ctx with plural := false, capitalize := false }
        fin s!"if {indefinite dS} {dS} being dealt damage causes a triggered ability of {indefinite noun} {noun}{embS} to trigger, that ability triggers an additional time"
      | some (.permanentEnteredOrLeft pred) =>
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        let pPhrase :=
          match pred with
          | .any #[.hasSupertype .legendary, .hasType .artifact] => "a legendary permanent or an artifact"
          | _ =>
            let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
            s!"{indefinite pS} {pS}"
        fin s!"if {pPhrase} entering or leaving the battlefield causes a triggered ability of {indefinite noun} {noun}{embS} to trigger, that ability triggers an additional time"
      | some ev =>
        let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
        let evS := toOracleStr (Condition.turnHistory (.eventOccurredThisTurn .you ev)) { ctx with capitalize := false }
        fin s!"if {evS} causes a triggered ability of {indefinite noun} {noun} to trigger, that ability triggers an additional time"
      | none =>
        if sc == StaticAbility.scopeEquippedCreature then
          fin "if a triggered ability of equipped creature triggers, that ability triggers an additional time"
        else if sc == StaticAbility.scopeFortifiedLand then
          fin "if a triggered ability of fortified land triggers, that ability triggers an additional time"
        else if sc.pred == .any #[.sameAs .this, .all #[.hasSubtype (.literal .equipment), .attachedTo .this]] then
          fin s!"if a triggered ability of {ctx.selfRef} or an Equipment attached to it triggers, that ability triggers an additional time"
        else
          match sc.pred with
          | .all ps =>
            match ps.toList with
            | [.hasSubtype (.literal sub), .controlledBy .you] =>
              fin s!"if a triggered ability of {indefinite sub.englishName} {sub} you control triggers, that ability triggers an additional time"
            | [.otherThan .this, .any qs, .controlledBy .you] =>
              let parts := qs.toList.filterMap fun
                | .hasSubtype (.literal s) => some s.englishName
                | .hasType t => some t.oracleWord
                | _ => none
              let joined :=
                match parts with
                | [a] => a
                | [a, b] => s!"{a} or {b}"
                | xs => String.intercalate ", " xs
              fin s!"if a triggered ability of another {joined} you control triggers, that ability triggers an additional time"
            | _ =>
              let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
              fin s!"if a triggered ability of {noun} triggers, that ability triggers an additional time"
          | _ =>
            let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
            fin s!"if a triggered ability of {noun} triggers, that ability triggers an additional time"
    else
      match sc.pred with
      | .sameAs (.target i) =>
        s!"if a triggered ability of {printObjRef ctx targets (.target i) anaphor0} triggers, that ability triggers {if n == 1 then "an additional time" else s!"{englishNumber n} additional times"}"
      | _ =>
        s!"triggered abilities of {toOracleStr sc { ctx with plural := true, capitalize := false }} trigger {n} additional time(s)"
  | .suppressEnteringTriggers sc trigSc? =>
    let ofS := match trigSc? with
      | none => ""
      | some ts => s!" of {toOracleStr ts { ctx with plural := true, capitalize := false }}"
    if isStatic then
      let predStr :=
        if sc.pred == .any #[.hasType .artifact, .hasType .creature] then "artifacts and creatures"
        else if sc.pred == .anyObject then "permanents"
        else toOracleStr sc { ctx with plural := true, capitalize := false }
      fin s!"{predStr} entering the battlefield don't cause abilities{ofS} to trigger"
    else s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} entering don't cause abilities{ofS} to trigger"

@[noinline] private def printGameRuleMod (ctx : PrintCtx) (isStatic : Bool)
    (gr : StaticGameRule) : String :=
  let fin := finishRuleClause isStatic
  let subjPhrase := ruleModSubjPhrase ctx isStatic
  let condStr := ruleModCondStr ctx isStatic
  match gr with
  | .doesntUntapDuringUntapStep s none =>
    let isGenericPlural := isStatic && match s with
      | .matching f =>
        f != StaticAbility.scopeEnchantedCreature &&
        f != StaticAbility.scopeEquippedCreature &&
        f != StaticAbility.scopeFortifiedLand &&
        f != StaticAbility.scopeEnchantedPermanent
      | .self => false
    let (subj, pl) :=
      if isGenericPlural then renderSubjectPhrase ctx s true
      else subjPhrase s
    let verb := if pl then "don't" else "doesn't"
    let poss :=
      if isStatic && s == .self then "your"
      else if pl then "their controllers'"
      else "its controller's"
    let stepW := if pl then "untap steps" else "untap step"
    fin s!"{subj} {verb} untap during {poss} {stepW}"
  | .doesntUntapDuringUntapStep s (some c) =>
    let (subj, pl) := subjPhrase s
    let verb := if pl then "don't" else "doesn't"
    let duringS := if isStatic then " during your untap step" else ""
    fin s!"{subj} {verb} untap{duringS} unless {condStr c}"
  | .untapDuringOthersUntapStep sc =>
    if sc == StaticAbility.scopeSelf then
      fin s!"untap {ctx.selfRef} during each other player's untap step"
    else
      let scS := if isStatic then (renderScopeSubject ctx sc).1 else toOracleStr sc { ctx with plural := true, capitalize := false }
      fin s!"untap all {scS} during each other player's untap step"
  | .mayChooseNotToUntap s =>
    let subj := (subjPhrase s).1
    fin s!"you may choose not to untap {if isStatic then subj.toLower else subj} during your untap step"
  | .cantBecomeUntapped s => fin s!"{(subjPhrase s).1} can't become untapped"
  | .crewStationPowerMultiplier s factor =>
    let multS :=
      if isStatic then
        match factor with | 2 => "doubled" | 3 => "tripled" | n => s!"multiplied by {n}"
      else s!"multiplied by {factor}"
    fin s!"{(subjPhrase s).1} stations Spacecraft and crews Vehicles as though its power were {multS}"
  | .cantBeBeamedUp s => fin s!"{(subjPhrase s).1} can't be beamed up"
  | .cantPhaseIn sc =>
    if sc.pred == .anyObject then fin "permanents can't phase in"
    else
      let scS := if isStatic then (renderScopeSubject ctx sc).1 else toOracleStr sc { ctx with plural := true, capitalize := false }
      fin s!"{scS} can't phase in"
  | .cantBeTargetedBy s srcPred ctrl abOnly =>
    let kS := if abOnly then "abilities" else "spells or abilities"
    let ctrlS := match ctrl with
      | .opponent => " your opponents control"
      | .you => " you control"
      | .any => ""
      | pf => s!" {toOracleStr pf { ctx with capitalize := false }} control"
    match srcPred, abOnly with
    | .not (.hasColor (.literal c)), false =>
      fin s!"{(subjPhrase s).1} can't be the target of non{c.englishName} spells{ctrlS} or abilities from non{c.englishName} sources{ctrlS}"
    | _, _ =>
    let srcS := match srcPred with
      | .anyObject => ""
      | .hasType t => s!" from {t.oracleWord} sources"
      | .hasColor (.literal c) => s!" from {c.englishName} sources"
      | .not (.hasColor (.literal c)) => s!" from non{c.englishName} sources"
      | p => s!" from {toOracleStr p { ctx with plural := false, capitalize := false }} sources"
    match s with
    | .matching { zones := { zones := #[.battlefield, .graveyard], owner := .any }, pred := .hasType .land } =>
      fin s!"lands on the battlefield and land cards in graveyards can't be the targets of {kS}{srcS}{ctrlS}"
    | .matching { zones := { zones := #[.graveyard], owner := .any }, pred := .anyObject } =>
      fin s!"cards in graveyards can't be the targets of {kS}{srcS}{ctrlS}"
    | _ =>
      fin s!"{(subjPhrase s).1} can't be the target of {kS}{srcS}{ctrlS}"
  | .lockNonManaDuringPhase ph w =>
    if isStatic then fin s!"during {ph.englishName}, players can't cast spells or activate abilities that aren't mana abilities"
    else s!"during {ph.englishName}, {toOracleStr w { ctx with capitalize := false }} can't cast spells or activate non-mana abilities"
  | .planeswalkersSurviveZeroLoyalty sc =>
    if isStatic then fin s!"{(renderScopeSubject ctx sc).1} aren't put into their owners' graveyards for having 0 loyalty"
    else s!"{toOracleStr sc { ctx with plural := true, capitalize := false }} don't die for having 0 loyalty"
  | .cantHaveCountersPutOn sc k? =>
    let scS := if isStatic then (renderScopeSubject ctx sc).1 else toOracleStr sc { ctx with plural := true, capitalize := false }
    let kS := match k? with | some k => s!"{k.oracleName} " | none => ""
    fin s!"{scS} can't have {kS}counters put on them"
  | .maxCounters s k lim =>
    let (subj, pl) := subjPhrase s
    let numS := if lim == 1 then "one" else englishNumber lim
    let cntWord := if lim == 1 then "counter" else "counters"
    let pron := if pl then "them" else "it"
    fin s!"{subj} can't have more than {numS} {k.oracleName} {cntWord} on {pron}"
  | .cantRemoveCounters sc k? =>
    let scS := if isStatic then (renderScopeSubject ctx sc).1 else toOracleStr sc { ctx with plural := true, capitalize := false }
    let kS := match k? with | some k => s!"{k.oracleName} " | none => ""
    fin s!"{kS}counters can't be removed from {scS}"
  | .legendRuleDisabled who scope? =>
    let whatS := match scope? with
      | none => if who == PlayerFilter.any then "permanents" else "permanents you control"
      | some p =>
        if who == PlayerFilter.any then toOracleStr p { ctx with plural := true, capitalize := false }
        else s!"{toOracleStr p { ctx with plural := true, capitalize := false }} you control"
    if isStatic then fin s!"the \"legend rule\" doesn't apply to {whatS}"
    else s!"the legend rule doesn't apply to {whatS}"
  | .cantBeRegenerated s =>
    match s with
    | .matching { zones := .battlefield, pred := .sameAs (.target _) } =>
      if !isStatic then "it can't be regenerated"
      else fin s!"{(subjPhrase s).1} can't be regenerated"
    | _ => fin s!"{(subjPhrase s).1} can't be regenerated"
  | .cantActivateAbilitiesOf s unlessMana who =>
    let unlessS := if unlessMana then " unless they're mana abilities" else ""
    if who != .any then
      let whoS := if who == .opponent then "your opponents" else toOracleStr who { ctx with plural := true, capitalize := false }
      fin s!"{whoS} can't activate abilities of {(subjPhrase s).1}{unlessS}"
    else
      match s with
      | .matching { zones := { zones := #[.battlefield], owner := .any }, pred := .sameAs (.target _) } =>
        if !isStatic then s!"its activated abilities can't be activated{unlessS}"
        else fin s!"activated abilities of {(subjPhrase s).1} can't be activated{unlessS}"
      | .matching { zones, pred := .named .chosenOnSource } =>
        let subjS := if zones == ZoneSetSpec.allZones then "sources with the chosen name" else (subjPhrase s).1
        fin s!"activated abilities of {subjS} can't be activated{unlessS}"
      | _ => fin s!"activated abilities of {(subjPhrase s).1} can't be activated{unlessS}"
  | .damageCantBePrevented combatOnly sourcePred? =>
    let kindS := if combatOnly then "combat damage" else "damage"
    match sourcePred? with
    | none => fin s!"{kindS} can't be prevented"
    | some pred =>
      let scS := (renderScopeSubject ctx { zones := .battlefield, pred }).1
      fin s!"{kindS} that would be dealt by {scS} can't be prevented"
  | .stationByToughness sc onlyGt =>
    let scS := (renderScopeSubject ctx sc).1
    if onlyGt then
      fin s!"each creature you control with toughness greater than its power stations permanents using its toughness rather than its power"
    else
      fin s!"{scS} station permanents using their toughness rather than their power"
  | .allDamageDealtAsWither =>
    fin "all damage is dealt as though its source had wither"
  | .cantHaveKeywords sc kws =>
    let scS := if isStatic then (renderScopeSubject ctx sc).1 else toOracleStr sc { ctx with plural := true, capitalize := false }
    fin s!"{scS} can't have {orJoin (KeywordAbility.toOracleList kws)}"
  | .damageNotRemovedDuringCleanup s =>
    let subj := match s with
      | .self => ctx.selfRef
      | .matching sc => toOracleStr sc { ctx with plural := true, capitalize := false }
    fin s!"damage isn't removed from {subj} during cleanup steps"
  | .firstCoinFlipsComeUpHeads who =>
    let whoS := if who == .you then "you" else toOracleStr who { ctx with capitalize := false }
    fin s!"the first time {whoS} flip one or more coins each turn, those coins come up heads and you win those flips"
  | .saddleCrewPowerBonus s bonus crewOnly =>
    let act := if crewOnly then "crews Vehicles" else "saddles Mounts and crews Vehicles"
    fin s!"{(subjPhrase s).1} {act} as though its power were {bonus} greater"
  | .saddleCrewByToughness s crewOnly =>
    let act := if crewOnly then "crews Vehicles" else "saddles Mounts and crews Vehicles"
    fin s!"{(subjPhrase s).1} {act} using its toughness rather than its power"
  | .cantTransform s =>
    fin s!"{(subjPhrase s).1} can't transform"
  | .cantEnterFromZones pred zs =>
    if pred == .anyObject && zs == #[.exile] then
      fin "cards can't enter from exile"
    else
    let whatS :=
      if pred == .hasType .creature then "creature cards"
      else if pred == .anyObject then "cards"
      else s!"{toOracleStr pred { ctx with plural := false, capitalize := false }} cards"
    let zS := String.intercalate " or " (zs.toList.map fun
      | .graveyard => "graveyards"
      | .library => "libraries"
      | z => z.englishName)
    fin s!"{whatS} in {zS} can't enter the battlefield"
  | .maxUntapsDuringUntapStep w n =>
    let whoS := if w == .any then "players" else toOracleStr w { ctx with plural := true, capitalize := false }
    let permS := if n == 1 then "one permanent" else s!"{englishNumber n} permanents"
    fin s!"{whoS} can't untap more than {permS} during their untap steps"
  | .cantBeTurnedFaceUp s =>
    fin s!"{(subjPhrase s).1} can't be turned face up"
  | .cantBecomeSuspected s =>
    fin s!"{(subjPhrase s).1} can't become suspected"
  | .ignoreHexproofAndWard sc =>
    let scS := (renderScopeSubject ctx sc).1
    fin s!"{scS} can be the targets of spells and abilities as though they didn't have hexproof. Ward abilities of those creatures don't trigger"
  | .countersRemainAcrossZones s _ =>
    let subj := match s with | .self => ctx.selfRef | _ => (subjPhrase s).1
    fin s!"counters remain on {subj} as it moves to any zone other than a player's hand or library"
  | .cantBecomeTappedExceptAttacking s =>
    fin s!"{toOracleStr s { ctx with plural := true, capitalize := false }} can't become tapped unless they're being declared as attackers"
  | .lethalDamageByPower sc =>
    let (subj, _) := renderScopeSubject ctx sc
    fin s!"lethal damage dealt to {subj} is determined by their power rather than their toughness"
  | .blankPlanarDieIsChaos =>
    fin "each blank roll of the planar die is a {CHAOS} roll"

@[noinline] private def printCostRuleMod (ctx : PrintCtx) (dur? : Option DurationExpr)
    (isStatic : Bool) (appliesTo : CostTargetSpec) (mod : CostModification) (nextOnly : Bool) :
    String :=
  let fin := finishRuleClause isStatic
  let subjS :=
    match appliesTo with
    | .thisSpell => "this spell"
    | .spells who p nth notFrom _ fromZ? yourTurn once secondFromZ? exceptCtrlTurn =>
      let colorOrPair? : Option (Color × Color) :=
        match p with
        | .any #[.hasColor (.literal c1), .hasColor (.literal c2)] => some (c1, c2)
        | _ => none
      let pS :=
        match p with
        | .anyObject => ""
        | .isKind .ofChosenCardType => ""
        | .hasSupertype s => s.oracleWord
        | .hasType t => t.oracleWord
        | .hasColor (.literal c) => c.englishName
        | .hasSubtype (.literal s) => s.englishName
        | .not (.hasType t) => s!"non{t.oracleWord}"
        | .any #[.hasType .instant, .hasType .sorcery] => "instant or sorcery"
        | .any #[.hasColor (.literal _), .hasColor (.literal _)] => ""
        | .isFaceDown true => "face-down"
        | .colorCount .eq 0 => "colorless"
        | _ =>
          if p == ObjectPred.historic then "historic"
          else toOracleStr p { ctx with capitalize := false }
      let whoS :=
        match who with
        | .you => "you"
        | .opponent => "your opponents"
        | _ => toOracleStr who { ctx with capitalize := false }
      let pref := if nextOnly then "the next " else ""
      let nounW := if nextOnly then "spell" else "spells"
      let pSp := if pS.isEmpty then "" else s!"{pS} "
      let nthS := match nth with | some n => s!" (nth={n})" | none => ""
      let nfS := match notFrom with | some z => s!" not from {z.englishName}" | none => ""
      let fzS :=
        match fromZ?, secondFromZ? with
        | some .graveyard, some .exile =>
          if who == PlayerFilter.you then " from your graveyard or from exile"
          else " from graveyards or from exile"
        | some z1, some z2 => s!" from {z1.englishName} or from {z2.englishName}"
        | some z, none => s!" from {z.englishName}"
        | none, some z2 => s!" from {z2.englishName}"
        | none, none => ""
      let turnS :=
        if dur? == some DurationExpr.untilEndOfTurn then " this turn"
        else if yourTurn then " during each of your turns"
        else if exceptCtrlTurn then " except during its controller's turn"
        else ""
      let chosenTypeSfx := if p == ObjectPred.isKind .ofChosenCardType then " of the chosen type" else ""
      let colorThatSfx := match colorOrPair? with
        | some (c1, c2) => s!" that are {c1.englishName} and/or {c2.englishName}"
        | none => ""
      let onceS := if once then " (once)" else ""
      s!"{pref}{pSp}{nounW} {whoS} cast{fzS}{turnS}{colorThatSfx}{chosenTypeSfx}{nthS}{nfS}{onceS}"
    | .abilities _ tag? sc _ nth dyt exMana =>
      let tS := match tag? with | some t => activationTagWord t | none => "activated"
      let nthS := match nth with | some n => s!" (nth={n})" | none => ""
      let dytS := if dyt then " during your turn" else ""
      let exS := if exMana then " unless they're mana abilities" else ""
      s!"{tS} abilities of {toOracleStr sc { ctx with capitalize := false }}{nthS}{dytS}{exS}"
    | .unlockDoors who =>
      if who == PlayerFilter.you then "unlock costs you pay"
      else s!"unlock costs {toOracleStr who { ctx with capitalize := false }} pays"
    | .plotFromHand who =>
      if who == PlayerFilter.you then "plotting cards from your hand"
      else s!"plotting cards from {toOracleStr who { ctx with capitalize := false }}'s hand"
    | .thisDisguise => s!"{ctx.selfRef}'s disguise cost"
  let castSfx := match appliesTo with | .unlockDoors _ | .plotFromHand _ | .thisDisguise => "" | _ => " to cast"
  let costV := if nextOnly then "costs" else "cost"
  match mod with
  | .reduceGeneric (.const n) => fin s!"{subjS} {costV} \{{n.toNat}} less{castSfx}"
  | .reduceGeneric v =>
    if nextOnly then fin s!"{subjS} costs \{X} less{castSfx}, where X is {printVal ctx v}"
    else fin s!"{subjS} cost \{X} less{castSfx}, where X is {printVal ctx v}"
  | .reduceGenericMin (.const n) minMana =>
    let minWord := if minMana == 1 then "one mana" else s!"{englishNumber minMana} mana"
    fin s!"{subjS} cost \{{n.toNat}} less{castSfx}. This effect can't reduce the mana in that cost to less than {minWord}"
  | .reduceGenericMin v minMana =>
    let minWord := if minMana == 1 then "one mana" else s!"{englishNumber minMana} mana"
    fin s!"{subjS} cost \{{printVal ctx v}} less{castSfx}. This effect can't reduce the mana in that cost to less than {minWord}"
  | .reduceMana m false => fin s!"{subjS} cost {m} less{castSfx}"
  | .reduceMana m true => fin s!"{subjS} cost {m} less{castSfx}. This effect reduces only the amount of colored mana you pay"
  | .reduceColorOrGeneric c v =>
    let sym := toString (ManaSymbol.colored c)
    fin s!"{subjS} cost {sym} (or \{1}) less{castSfx} for each {printVal ctx v}"
  | .increaseGeneric (.const n) => fin s!"{subjS} cost \{{n.toNat}} more{castSfx}"
  | .increaseGeneric v => fin s!"{subjS} cost \{{printVal ctx v}} more{castSfx}"
  | .alternativeFree => fin s!"{subjS} can be cast without paying its mana cost"
  | .alternativeCost cs asFlash =>
    let isPayLifeMv := cs == CostSpec.ofItem (.payLife (.objectStat .manaValue .this))
    if isPayLifeMv && !asFlash then
      fin s!"rather than pay the mana cost of {subjS}, you may pay life equal to that spell's mana value"
    else
      let flashS := if asFlash then ". If you cast a spell this way, you may cast it as though it had flash" else ""
      fin s!"you may {lowerFirstAscii cs.toNotation} rather than pay {subjS}'s mana cost{flashS}"
  | .increaseManaPerExtraTarget mc => fin s!"{subjS} cost {mc} more{castSfx} for each target beyond the first"
  | .increaseLife v => fin s!"{subjS} cost an additional {printVal ctx v} life{castSfx}"

@[noinline] private def printPlaytestRuleMod (ctx : PrintCtx) (isStatic : Bool)
    (pr : PlaytestRuleMod) : String :=
  let fin := finishRuleClause isStatic
  match pr with
  | .mayFindWhileSearching =>
    fin "as you search your library for one or more cards, you may choose this card as one of them"
  | .eurogameProductionRule =>
    fin "during each player's production step, each land produces a resource token"
  | .allCreaturesAreTokens =>
    fin "all creatures are tokens"
  | .drawFromAnywhereInLibrary w =>
    let whoS := if w == .you then "you" else toOracleStr w { ctx with capitalize := false }
    fin s!"{whoS} may draw cards from anywhere in your library"
  | .toughnessIsLoyalty sc =>
    let (subj, _) := renderScopeSubject ctx sc
    fin s!"{subj}'s toughness becomes its loyalty"
  | .winnerWinsMatch =>
    fin "the player who wins this game also wins the match"
  | .castAsNamedCard w pred fromZ asCard =>
    let whoS := if w == .you then "you" else toOracleStr w { ctx with capitalize := false }
    let cardS :=
      if pred == .hasType .creature then "creature cards"
      else s!"{toOracleStr pred { ctx with plural := false, capitalize := false }} cards"
    let zS := if fromZ == .hand then "your hand" else fromZ.englishName
    fin s!"{whoS} may cast {cardS} from {zS} as though they were the card {asCard.name}"
  | .makeAllChoicesFor sc =>
    let (subj, _) := renderScopeSubject ctx sc
    fin s!"you make all choices for {subj}"
  | .cantBeChosen s =>
    let (subj, _) := ruleModSubjPhrase ctx isStatic s
    fin s!"{subj} can't be chosen"
  | .nameCantBeChosen =>
    fin "this card's name can't be chosen"
  | .monoAndContinuousArtifacts sc =>
    let (subj, _) := renderScopeSubject ctx sc
    fin s!"{subj} are mono artifacts and continuous artifacts"
  | .sequentialPhases =>
    fin "instead of taking turns as normal, players take their phases sequentially"

/-- Unified single-clause `RuleModification` renderer shared between one-shot
`Instruction.installEffect (.applyRule ...)` (`isStatic := false`, lowercase clause
without trailing period) and static `StaticAbility.ruleModifying` / emblem / granted
static abilities (`isStatic := true`, capitalized sentence ending with `.`). -/
def printRuleModOne (ctx : PrintCtx) (targets : TargetSpec := .none)
    (dur? : Option DurationExpr := none) (anaphor0 : Array Nat := #[])
    (isStatic : Bool := false) (r : RuleModification) : String :=
  match r with
  | .player pr => printPlayerRuleMod ctx targets anaphor0 isStatic pr
  | .play pr => printPlayRuleMod ctx targets anaphor0 isStatic pr
  | .combat cr => printCombatRuleMod ctx targets dur? anaphor0 isStatic cr
  | .trigger tr => printTriggerRuleMod ctx targets anaphor0 isStatic tr
  | .game gr => printGameRuleMod ctx isStatic gr
  | .costMod appliesTo mod nextOnly => printCostRuleMod ctx dur? isStatic appliesTo mod nextOnly
  | .playtest pr => printPlaytestRuleMod ctx isStatic pr
  | .all _ => ""

def printRuleMod (ctx : PrintCtx) (targets : TargetSpec)
    (dur? : Option DurationExpr := none) (r : RuleModification) (anaphor0 : Array Nat := #[]) : String :=
  let flat := r.flatten
  if flat == #[.player (.cantLoseLife .you), .player (.cantLoseGame .you), .player (.cantWinGame .opponent)] then
    "you can't lose life, you can't lose the game, and your opponents can't win the game"
  else
    String.intercalate ". " (flat.toList.map (printRuleModOne ctx targets dur? anaphor0 false))

def solvedCondition : Condition :=
  Condition.thisMatches (.hasDesignation .solved)

/-- Peel a top-level `Condition.thisMatches (.hasDesignation .solved)` conjunct
from `cond?` for canonical CR 702.169 `"Solved — ..."` rendering. -/
def peelSolvedCond : Option Condition → Bool × Option Condition
  | none => (false, none)
  | some c =>
    if c == solvedCondition then (true, none)
    else
      match c with
      | .all cs =>
        if cs.contains solvedCondition then
          let rest := cs.filter (· != solvedCondition)
          let rest? :=
            if h0 : rest.size = 0 then none
            else if h1 : rest.size = 1 then some (rest[0]'(by omega))
            else some (.all rest)
          (true, rest?)
        else (false, some c)
      | _ => (false, some c)

def forecastCondition : Condition :=
  .all #[.isYourTurn, .duringStep .upkeep]

private def isForecastTimingCond : Condition → Bool
  | .isYourTurn => true
  | .duringStep .upkeep => true
  | .all #[.isYourTurn, .duringStep .upkeep] => true
  | .all #[.duringStep .upkeep, .isYourTurn] => true
  | _ => false

/-- Peel top-level CR 702.57b Forecast timing conjuncts (`.isYourTurn`,
`.duringStep .upkeep`, or `.all #[.isYourTurn, .duringStep .upkeep]`) from
`cond?` for canonical `"Forecast — ..."` rendering. -/
def peelForecastCond : Option Condition → Option Condition
  | none => none
  | some c =>
    if isForecastTimingCond c then none
    else
      match c with
      | .all cs =>
        let rest := cs.filter fun x => !isForecastTimingCond x
        if h0 : rest.size = 0 then none
        else if h1 : rest.size = 1 then some (rest[0]'(by omega))
        else some (.all rest)
      | _ => some c

def renderRuleMod (ctx : PrintCtx) (cond? : Option Condition) (rule : RuleModification)
    (targets : TargetSpec := .none) (anaphor0 : Array Nat := #[]) : String :=
  let flat := rule.flatten
  -- Special compound rules
  let special? : Option String :=
    if flat == #[.player (.cantLoseGame .you), .player (.cantWinGame .opponent)] then
      some "You can't lose the game and your opponents can't win the game."
    else if flat == #[.player (.cantWinGame .you), .player (.cantLoseGame .opponent)] then
      some "You can't win the game and your opponents can't lose the game."
    else if flat == #[.player (.cantLoseLife .you), .player (.cantLoseGame .you), .player (.cantWinGame .opponent)] then
      some "You can't lose life, you can't lose the game, and your opponents can't win the game."
    else if flat == #[.combat (.attacksEachCombatIfAble (.matching ObjectFilter.enchantedCreature)),
        .combat (.cantAttackPlayer ObjectFilter.enchantedCreature.pred .you none true)] then
      some "Enchanted creature attacks each combat if able and can't attack you."
    else if flat == #[.play (.lookAtTopOfLibrary .you false),
        .play (.mayPlayFrom .you .library .anyObject true false false false false none none false false none none none false none)] then
      some "You may look at the top card of your library any time and you may play lands and cast spells from the top of your library."
    else
      match flat.toList with
      | [.combat (.cantAttackPlayer (.all #[.hasType .creature, .hasKeyword (.simple .flying)]) .you none true),
         .combat (.cantBlockMatching (.all #[.hasType .creature, .hasKeyword (.simple .flying)])
           (.all #[.hasType .creature, .controlledBy .you]))] =>
        some "Creatures with flying can't attack you or block creatures you control."
      | [.combat (.cantAttack s1), .combat (.cantBlock s2 none)] =>
        if s1 == s2 then
          let (subj, _) := renderSubjectPhrase ctx s1
          some s!"{subj} can't attack or block."
        else none
      | [.combat (.cantAttackAlone s1), .combat (.cantBlockAlone s2)] =>
        if s1 == s2 then
          let (subj, _) := renderSubjectPhrase ctx s1
          some s!"{subj} can't attack or block alone."
        else none
      | [.player (.cantCastSpells w1 .anyObject none #[]), .game (.cantActivateAbilitiesOf s2 unlessMana w2)] =>
        if w1 == w2 then
          let whoS := if w1 == .opponent then "Your opponents" else capitalizeAscii (toOracleStr w1 { ctx with plural := true, capitalize := false })
          let subjS := match s2 with
            | .self => ctx.selfRef
            | .matching sc => toOracleStr sc { ctx with plural := true, capitalize := false }
          let unlessS := if unlessMana then " unless they're mana abilities" else ""
          some s!"{whoS} can't cast spells or activate abilities of {subjS}{unlessS}."
        else none
      | [.combat (.cantAttack s1), .combat (.cantBlock s2 none), .game (.cantActivateAbilitiesOf s3 unlessMana .any)] =>
        if s1 == s2 && s2 == s3 then
          let (subj, _) := renderSubjectPhrase ctx s1
          let unlessS := if unlessMana then " unless they're mana abilities" else ""
          some s!"{subj} can't attack or block, and its activated abilities can't be activated{unlessS}."
        else none
      | [.combat (.cantAttack s1), .combat (.cantBlock s2 none), .game (.cantTransform s3), .game (.cantActivateAbilitiesOf s4 unlessMana .any)] =>
        if s1 == s2 && s2 == s3 && s3 == s4 then
          let (subj, _) := renderSubjectPhrase ctx s1
          let unlessS := if unlessMana then " unless they're mana abilities" else ""
          some s!"{subj} can't attack, block, or transform, and its activated abilities can't be activated{unlessS}."
        else none
      | [.combat (.cantAttack s1), .combat (.cantBlock s2 none), .game (.cantTransform s3)] =>
        if s1 == s2 && s2 == s3 then
          let (subj, _) := renderSubjectPhrase ctx s1
          some s!"{subj} can't attack, block, or transform."
        else none
      | [.combat (.cantAttackUnless s1 c1), .combat (.cantBlock s2 (some c2))] =>
        if s1 == s2 && c1 == c2 then
          let (subj, _) := renderSubjectPhrase ctx s1
          some s!"{subj} can't attack or block unless {renderConditionClause ctx c1}."
        else none
      | [.game (.doesntUntapDuringUntapStep s none), .game (.cantBeBeamedUp s')] =>
        if s == s' then
          let (subj, pl) := renderSubjectPhrase ctx s
          let verb := if pl then "don't" else "doesn't"
          let poss := if s == .self then "your" else "its controller's"
          some s!"{subj} {verb} untap during {poss} untap step and can't be beamed up."
        else none
      | _ => none
  let body :=
    match special? with
    | some s => s
    | none =>
      String.intercalate " " (flat.toList.map (printRuleModOne ctx targets none anaphor0 true))
  let (isSolved, restCond?) := peelSolvedCond cond?
  let rendered :=
    match restCond? with
    | none => body
    | some .isYourTurn =>
      if body == "Your opponents can't cast spells." then
        "Your opponents can't cast spells during your turn."
      else s!"During your turn, {lowerFirstAscii body}"
    | some (.duringPhase .combat) =>
      if body == "Your opponents can't cast spells." then
        "Your opponents can't cast spells during combat."
      else s!"During combat, {lowerFirstAscii body}"
    | some (.all #[c, .isYourTurn]) =>
      if body == "Your opponents can't cast spells." then
        s!"As long as {renderConditionClause ctx c}, your opponents can't cast spells during your turn."
      else s!"As long as {renderConditionClause ctx c} and it's your turn, {lowerFirstAscii body}"
    | some (.all #[.isYourTurn, .any #[.duringPhase .precombatMain, .duringPhase .postcombatMain]]) =>
      s!"During your main phase, {lowerFirstAscii body}"
    | some (.all #[.isYourTurn, .duringStep .end]) =>
      s!"During your end step, {lowerFirstAscii body}"
    | some (.all #[.not .isYourTurn, .duringStep .end]) =>
      s!"During each opponent's end step, {lowerFirstAscii body}"
    | some (.all #[.isYourTurn, c]) =>
      s!"During your turn, as long as {renderConditionClause ctx c}, {lowerFirstAscii body}"
    | some (.exists (.filter .this (.chosenAnchorIs anchor))) =>
      s!"{anchor} — {body}"
    | some c =>
      match rule with
      | .play (.castAsThoughFlash _ _ true _ _ _ _) =>
        s!"You may cast this spell as though it had flash if {renderConditionClause ctx c}."
      | .combat (.cantBeBlocked .self) =>
        match c with
        | .forAll .this (.stat .power .le (.const n) false) =>
          s!"This creature can't be blocked if its power is {n} or less."
        | _ => s!"As long as {renderConditionClause ctx c}, {lowerFirstAscii body}"
      | _ => s!"As long as {renderConditionClause ctx c}, {lowerFirstAscii body}"
  if isSolved then s!"Solved — {rendered}" else rendered

@[noinline] private def wrapCostModCond (ctx : PrintCtx) (cond? : Option Condition)
    (base : String) : String :=
  let (isSolved, restCond?) := peelSolvedCond cond?
  let rendered :=
    match restCond? with
    | none => base
    | some .isYourTurn => s!"During your turn, {lowerFirstAscii base}"
    | some c => s!"As long as {renderConditionClause ctx c}, {lowerFirstAscii base}"
  if isSolved then s!"Solved — {rendered}" else rendered

@[noinline] private def renderThisSpellCostMod (ctx : PrintCtx) (cond? : Option Condition)
    (mod : CostModification) : String :=
  match mod with
  | .alternativeFree =>
    match cond? with
    | some c => s!"If {renderConditionClause ctx c}, you may cast this spell without paying its mana cost."
    | none => "You may cast this spell without paying its mana cost."
  | .alternativeCost cs asFlash =>
    let costStr := lowerFirstAscii cs.toNotation
    let flashS := if asFlash then " If you cast a spell this way, you may cast it as though it had flash." else ""
    match cond? with
    | some c => s!"If {renderConditionClause ctx c}, you may {costStr} rather than pay this spell's mana cost.{flashS}"
    | none => s!"You may {costStr} rather than pay this spell's mana cost.{flashS}"
  | .reduceMana m coloredOnly =>
    let condClause :=
      match cond? with
      | none => ""
      | some .isYourTurn => " during your turn"
      | some c => s!" if {renderConditionClause ctx c}"
    let colSfx := if coloredOnly then " This effect reduces only the amount of colored mana you pay." else ""
    s!"This spell costs {m} less to cast{condClause}.{colSfx}"
  | .reduceColorOrGeneric c amt =>
    let sym := toString (ManaSymbol.colored c)
    let condClause :=
      match cond? with
      | none => ""
      | some .isYourTurn => " during your turn"
      | some cond => s!" if {renderConditionClause ctx cond}"
    s!"This spell costs {sym} (or \{1}) less to cast for each {toOracleStr amt { ctx with capitalize := false }}{condClause}."
  | .reduceGeneric amt =>
    let (amtSym, whereClause) :=
      match amt with
      | .const n => (s!"\{{n.toNat}}", "")
      | _ => ("{X}", s!", where X is {toOracleStr amt { ctx with capitalize := false }}")
    let condClause :=
      match cond? with
      | none => ""
      | some .isYourTurn => " during your turn"
      | some c => s!" if {renderConditionClause ctx c}"
    s!"This spell costs {amtSym} less to cast{condClause}{whereClause}."
  | .reduceGenericMin amt minMana =>
    let (amtSym, whereClause) :=
      match amt with
      | .const n => (s!"\{{n.toNat}}", "")
      | _ => ("{X}", s!", where X is {toOracleStr amt { ctx with capitalize := false }}")
    let condClause :=
      match cond? with
      | none => ""
      | some c => s!" if {renderConditionClause ctx c}"
    let minWord := if minMana == 1 then "one mana" else s!"{englishNumber minMana} mana"
    s!"This spell costs {amtSym} less to cast{condClause}{whereClause}. This effect can't reduce the mana in that cost to less than {minWord}."
  | .increaseGeneric (.binary .sub .targetCount (.const 1)) =>
    if cond?.isNone then
      "This spell costs {1} more to cast for each target beyond the first."
    else
      let condClause := match cond? with | some c => s!" if {renderConditionClause ctx c}" | none => ""
      s!"This spell costs \{1} more to cast for each target beyond the first{condClause}."
  | .increaseGeneric amt =>
    let (amtSym, whereClause) :=
      match amt with
      | .const n => (s!"\{{n.toNat}}", "")
      | _ => ("{X}", s!", where X is {toOracleStr amt { ctx with capitalize := false }}")
    let condClause :=
      match cond? with
      | none => ""
      | some c => s!" if {renderConditionClause ctx c}"
    s!"This spell costs {amtSym} more to cast{condClause}{whereClause}."
  | .increaseLife amt =>
    let amtS := toOracleStr amt { ctx with capitalize := false }
    let condClause :=
      match cond? with
      | none => ""
      | some c => s!" if {renderConditionClause ctx c}"
    s!"This spell costs an additional {amtS} life to cast{condClause}."
  | .increaseManaPerExtraTarget mc =>
    let condClause :=
      match cond? with
      | none => ""
      | some c => s!" if {renderConditionClause ctx c}"
    s!"This spell costs {mc} more to cast for each target beyond the first{condClause}."

@[noinline] private def renderSpellsCostMod (ctx : PrintCtx) (cond? : Option Condition)
    (caster : PlayerFilter) (pred : ObjectPred) (nth? : Option Nat)
    (notFrom? : Option ZoneKind) (az : Array ZoneKind) (fromZ? : Option ZoneKind)
    (yourTurn once : Bool) (secondFromZ? : Option ZoneKind)
    (exceptCtrlTurn : Bool) (mod : CostModification) : String :=
  if once && yourTurn && fromZ? == some .exile && mod == .alternativeFree &&
      pred == .anyObject && caster == .you && nth?.isNone && notFrom?.isNone &&
      az == #[.battlefield] then
    wrapCostModCond ctx cond? "Once during each of your turns, you may pay {0} rather than pay the mana cost for a spell you cast from exile."
  else if once && !yourTurn && fromZ? == some .exile && mod == .alternativeFree &&
      pred == .anyObject && caster == .you && nth?.isNone && notFrom?.isNone &&
      az == #[.battlefield] then
    wrapCostModCond ctx cond? "Once each turn, you may pay {0} rather than pay the mana cost for a spell you cast from exile."
  else if once && !yourTurn && fromZ? == some .hand && mod == .alternativeFree &&
      pred == .colorCount .eq 0 && caster == .you && nth?.isNone && notFrom?.isNone &&
      az == #[.battlefield] then
    wrapCostModCond ctx cond? "Once each turn, you may pay {0} rather than pay the mana cost for a colorless spell you cast from your hand."
  else if once && fromZ?.isNone && mod == .alternativeFree &&
      caster == .you && nth?.isNone && notFrom?.isNone && az == #[.battlefield] then
    let oncePfx := if yourTurn then "Once during each of your turns" else "Once each turn"
    let spS :=
      if pred == .all #[] || pred == .anyObject then "a spell you cast"
      else match pred with
        | .stat .manaValue .le rhs false =>
          s!"a spell you cast with mana value X or less, where X is {toOracleStr rhs { ctx with capitalize := false }}"
        | _ =>
          let pS := toOracleStr pred { ctx with plural := false, capitalize := false }
          s!"{indefinite pS} {pS} spell you cast"
    wrapCostModCond ctx cond? s!"{oncePfx}, you may pay \{0} rather than pay the mana cost for {spS}."
  else if nth? == some 1 && yourTurn && !once && mod == .alternativeFree &&
      pred == .anyObject && caster == .any && fromZ?.isNone && notFrom?.isNone &&
      az == #[.battlefield] then
    wrapCostModCond ctx cond? "The first spell each player casts during each of their turns may be cast without paying its mana cost."
  else if !once && !yourTurn && fromZ?.isNone && notFrom?.isNone && nth?.isNone &&
      mod == .alternativeFree && caster == .you && az == #[.battlefield] then
    let spS :=
      if pred == .all #[] || pred == .anyObject then "spells"
      else s!"{toOracleStr pred { ctx with plural := false, capitalize := false }} spells"
    wrapCostModCond ctx cond? s!"You may cast {spS} without paying their mana costs."
  else if once && caster == .you && az == #[.battlefield] && notFrom?.isNone && nth?.isNone &&
      mod == .alternativeCost (CostSpec.ofItem (.payLife (.objectStat .manaValue .this))) then
    let oncePfx := if yourTurn then "Once during each of your turns" else "Once each turn"
    let spS :=
      if pred == .all #[] || pred == .anyObject then "a spell"
      else if pred == .isKind .permanentCard then "a permanent spell"
      else
        let s := toOracleStr pred { ctx with plural := false, capitalize := false }
        s!"{indefinite s} {s} spell"
    let fromS := match fromZ? with
      | some .hand => " from your hand"
      | some .graveyard => " from your graveyard"
      | some z => s!" from {z.englishName}"
      | none => ""
    wrapCostModCond ctx cond? s!"{oncePfx}, you may cast {spS}{fromS} by paying life equal to its mana value rather than paying its mana cost."
  else if !once && !yourTurn && fromZ?.isNone && notFrom?.isNone && nth?.isNone &&
      caster == .you && az == #[.battlefield] && (match mod with | .alternativeCost _ _ => true | _ => false) then
    match mod with
    | .alternativeCost cs asFlash =>
      if asFlash then
        let spS :=
          match pred with
          | .all #[.hasType t, .stat .manaValue op rhs false] =>
            let rhsS := toOracleStr rhs { ctx with capitalize := false }
            let bS := match op with
              | .le => s!"{rhsS} or less" | .ge => s!"{rhsS} or greater"
              | .lt => s!"less than {rhsS}" | .gt => s!"greater than {rhsS}" | _ => rhsS
            s!"{t.oracleWord} spells with mana value {bS}"
          | .anyObject => "spells"
          | _ => s!"{toOracleStr pred { ctx with plural := false, capitalize := false }} spells"
        let cLow := lowerFirstAscii cs.toNotation
        let payS := if cLow.startsWith "pay " then s!"paying {(cLow.drop 4).copy}" else cLow
        wrapCostModCond ctx cond? s!"You may cast {spS} by {payS} rather than paying their mana costs. If you cast a spell this way, you may cast it as though it had flash."
      else
        let spS :=
          if pred == .all #[] || pred == .anyObject then "spells you cast"
          else if pred == .isKind .permanentCard then "permanent spells you cast"
          else s!"{toOracleStr pred { ctx with plural := false, capitalize := false }} spells you cast"
        wrapCostModCond ctx cond? s!"You may {lowerFirstAscii cs.toNotation} rather than pay the mana cost for {spS}."
    | _ => ""
  else if !once && !yourTurn && fromZ?.isNone && secondFromZ?.isNone && notFrom?.isNone &&
      nth?.isNone && caster == .any && (pred == .all #[] || pred == .anyObject) &&
      az == #[.battlefield] &&
      mod == .increaseGeneric (.playerMetric .spellsCastThisTurn (.controllerOf .candidate)) then
    wrapCostModCond ctx cond? "Each spell a player casts costs {1} more to cast for each other spell that player has cast this turn."
  else
  let dir := match mod with
    | .reduceGeneric _ | .reduceGenericMin _ _ | .reduceMana _ _ | .reduceColorOrGeneric _ _ => "less"
    | .increaseGeneric _ | .increaseLife _ | .increaseManaPerExtraTarget _ => "more"
    | .alternativeFree => "free"
    | .alternativeCost _ _ => "alternative"
  let (amtSym, whereClause) :=
    match mod with
    | .reduceGeneric (.const n) | .reduceGenericMin (.const n) _ | .increaseGeneric (.const n) => (s!"\{{n.toNat}}", "")
    | .increaseLife v => (s!"an additional {toOracleStr v { ctx with capitalize := false }} life", "")
    | .reduceMana m _ | .increaseManaPerExtraTarget m => (toString m, "")
    | .reduceColorOrGeneric c (.aggregate .count .one (.inZones zs pred)) =>
      let sym := toString (ManaSymbol.colored c)
      let fS := toOracleStr ({ zones := zs, pred } : ObjectFilter) { ctx with plural := false, capitalize := false }
      (s!"{sym} (or \{1})", s!" for each {fS}")
    | .reduceColorOrGeneric c v =>
      let sym := toString (ManaSymbol.colored c)
      (s!"{sym} (or \{1})", s!", where X is {toOracleStr v { ctx with capitalize := false }}")
    | .reduceGeneric (.objectStat .power .attachedHost)
    | .reduceGenericMin (.objectStat .power .attachedHost) _ =>
      ("{X}", ", where X is equipped creature's power")
    | .reduceGeneric (.objectStat .power .this)
    | .reduceGenericMin (.objectStat .power .this) _ =>
      ("{X}", ", where X is this creature's power")
    | .reduceGeneric (.chosenColorsMatchingCount .candidate) =>
      ("{1}", " for each of the chosen colors it is")
    | .reduceGeneric v | .reduceGenericMin v _ | .increaseGeneric v =>
      ("{X}", s!", where X is {toOracleStr v { ctx with capitalize := false }}")
    | .alternativeFree => ("{0}", "")
    | .alternativeCost cs _ => (cs.toNotation, "")
  let whoS :=
    match caster with
    | { relation := .you, pred := .any } => "you cast"
    | { relation := .opponent, pred := .any } => "your opponents cast"
    | pf => s!"{toOracleStr pf { ctx with capitalize := false }} casts"
  let isEminence := az.contains .command
  let fromZS :=
    let fmtZone (z : ZoneKind) : String :=
      match z with
      | .graveyard => if caster == PlayerFilter.you then "from your graveyard" else "from graveyards"
      | .exile => "from exile"
      | .hand => if caster == PlayerFilter.you then "from your hand" else "from their hand"
      | _ => s!"from {z.englishName}"
    match fromZ?, secondFromZ? with
    | some z1, some z2 => s!" {fmtZone z1} or {fmtZone z2}"
    | some .graveyard, none => if caster == PlayerFilter.you then " from your graveyard" else " from a graveyard"
    | some z, none => s!" from {z.englishName}"
    | none, _ => ""
  let turnS := if yourTurn then "during each of your turns" else "each turn"
  let (subj, isSing) :=
    match nth?, notFrom?, pred with
    | some 1, none, .hasType .creature => (s!"The first creature spell {whoS}{fromZS} {turnS}", true)
    | some 1, none, .isKind .hasXInManaCost =>
      (s!"The first spell {whoS}{fromZS} with \{X} in its mana cost {turnS}", true)
    | none, some .hand, .all #[] => (s!"Spells {whoS} from anywhere other than your hand", false)
    | none, none, .all #[] =>
      if exceptCtrlTurn && caster == PlayerFilter.any && fromZ?.isNone && secondFromZ?.isNone then ("Each spell", true)
      else if caster == PlayerFilter.any && fromZ?.isNone && secondFromZ?.isNone then ("Spells", false)
      else (s!"Spells {whoS}{fromZS}", false)
    | none, none, .not (.ownedBy .you) => (s!"Spells {whoS} but don't own{fromZS}", false)
    | none, none, .targets (.object obj) =>
      if obj == ObjectExpr.this then
        (s!"Spells {whoS}{fromZS} that target {ctx.selfRef}", false)
      else
        let oS := toOracleStr obj { ctx with plural := false, capitalize := false }
        (s!"Spells {whoS}{fromZS} that target {indefinite oS} {oS}", false)
    | none, none, .targets (.player p) =>
      let pS := toOracleStr p { ctx with capitalize := false }
      (s!"Spells {whoS}{fromZS} that target {pS}", false)
    | none, none, .isKind .ofChosenCardType =>
      if caster == PlayerFilter.any && fromZ?.isNone then ("Spells of the chosen type", false)
      else (s!"Spells {whoS}{fromZS} of the chosen type", false)
    | none, none, .hasSubtype .chosenOnSource =>
      if caster == PlayerFilter.any && fromZ?.isNone then ("Spells of the chosen type", false)
      else (s!"Spells of the chosen type {whoS}{fromZS}", false)
    | none, none, .named .chosenOnSource =>
      if caster == PlayerFilter.any && fromZ?.isNone then ("Spells with the chosen name", false)
      else (s!"Spells {whoS}{fromZS} with the chosen name", false)
    | none, none, .all #[.hasType .creature, .hasSubtype .chosenOnSource] =>
      if caster == PlayerFilter.any && fromZ?.isNone then ("Creature spells of the chosen type", false)
      else (s!"Creature spells {whoS}{fromZS} of the chosen type", false)
    | none, none, .all #[.otherThan .this, .hasSubtype (.literal s)] =>
      (s!"Other {s} spells {whoS}{fromZS}", false)
    | none, none, .hasSubtype (.literal s) => (s!"{s} spells {whoS}{fromZS}", false)
    | none, none, .hasType t =>
      if caster == PlayerFilter.any && fromZ?.isNone then (s!"{t} spells", false)
      else (s!"{t} spells {whoS}{fromZS}", false)
    | none, none, .hasSupertype s => (s!"{s} spells {whoS}{fromZS}", false)
    | none, none, .hasColor (.literal c) => (s!"{c.englishName} spells {whoS}{fromZS}", false)
    | none, none, .any #[.hasColor (.literal c1), .hasColor (.literal c2)] =>
      (s!"{capitalizeAscii c1.englishName} spells and {c2.englishName} spells {whoS}{fromZS}", false)
    | none, none, .colorCount .eq 0 => (s!"Colorless spells {whoS}{fromZS}", false)
    | none, none, .all #[.colorCount .eq 0, .stat sk .ge (.const n) false] =>
      (s!"Colorless spells {whoS}{fromZS} with {sk.oracleWord} {n} or greater", false)
    | none, none, .attachedTo .this false => ("Enchanted card", true)
    | none, none, .not (.hasType t) =>
      if caster == PlayerFilter.any && fromZ?.isNone then (s!"Non{t.oracleWord} spells", false)
      else (s!"Non{t.oracleWord} spells {whoS}{fromZS}", false)
    | none, none, .shares .cardType (.linkedExile .this) false =>
      (s!"Spells {whoS}{fromZS} that share a card type with the exiled card", false)
    | none, none, .any #[.hasType .instant, .hasType .sorcery] =>
      (s!"Instant and sorcery spells {whoS}{fromZS}", false)
    | none, none, .all #[.any #[.hasType .instant, .hasType .sorcery], .stat .manaValue .ge (.const n) false] =>
      (s!"Instant and sorcery spells {whoS}{fromZS} with mana value {n} or greater", false)
    | none, none, .stat .manaValue .ge (.const n) false =>
      (s!"Spells {whoS}{fromZS} with mana value {n} or greater", false)
    | none, none, .all #[.hasType t, .hasKeyword kw] =>
      (s!"{t} spells with {kw.oracleName} {whoS}{fromZS}", false)
    | none, none, .all #[.hasType .creature, .stat .toughness .gt (.objectStat .power .candidate) false] =>
      (s!"Each creature spell {whoS}{fromZS} with toughness greater than its power", true)
    | none, none, .all #[.hasType t, .stat sk .ge (.const n) false] =>
      (s!"{capitalizeAscii t.oracleWord} spells {whoS}{fromZS} with {sk.oracleWord} {n} or greater", false)
    | none, none, .all #[.isKind .permanentCard, .hasAdventure]
    | none, none, .all #[.hasAdventure, .isKind .permanentCard] =>
      (s!"Permanent spells {whoS}{fromZS} that have an Adventure", false)
    | _, _, _ =>
      let fromS := match notFrom? with
        | some z => s!" from anywhere other than your {z.englishName}"
        | none => fromZS
      let predEmpty := pred == ObjectPred.all #[] || pred == ObjectPred.anyObject
      match nth? with
      | some n =>
        let ord := match n with | 1 => "first" | 2 => "second" | 3 => "third" | _ => s!"{n}th"
        let pS := if predEmpty then "" else s!"{toOracleStr pred { ctx with plural := false, capitalize := false }} "
        (s!"The {ord} {pS}spell {whoS}{fromS} {turnS}", true)
      | none =>
        if predEmpty then (s!"Spells {whoS}{fromS}", false)
        else
          let pS := toOracleStr pred { ctx with plural := false, capitalize := true }
          (s!"{pS} spells {whoS}{fromS}", false)
  let verb := if isSing then "costs" else "cost"
  let eminPrefix := if isEminence then "Eminence — " else ""
  let eminSuffix :=
    if isEminence then " as long as this creature is in the command zone or on the battlefield"
    else ""
  let minSuffix := match mod with
    | .reduceGenericMin _ minMana =>
      let minWord := if minMana == 1 then "one mana" else s!"{englishNumber minMana} mana"
      s!" This effect can't reduce the mana in that cost to less than {minWord}."
    | .reduceMana _ true =>
      " This effect reduces only the amount of colored mana you pay."
    | _ => ""
  let exceptTurnSuffix :=
    if exceptCtrlTurn then " except during its controller's turn" else ""
  let core :=
    match mod with
    | .increaseLife _ => s!"{subj} {verb} {amtSym} to cast{exceptTurnSuffix}{whereClause}{eminSuffix}.{minSuffix}"
    | _ => s!"{subj} {verb} {amtSym} {dir} to cast{exceptTurnSuffix}{whereClause}{eminSuffix}.{minSuffix}"
  s!"{eminPrefix}{wrapCostModCond ctx cond? core}"

@[noinline] private def renderAbilitiesCostMod (ctx : PrintCtx) (cond? : Option Condition)
    (activator : PlayerFilter) (tag? : Option ActivationMechanicTag) (sc : ObjectFilter) (tgt? : Option ObjectPred)
    (nth? : Option Nat) (dyt : Bool) (excludeMana : Bool) (mod : CostModification) : String :=
  if tag?.isNone && tgt?.isNone && nth?.isNone && !dyt &&
      sc == { zones := .allZones, pred := .anyObject } &&
      (activator == .opponent || activator == .you || activator == .any) then
    let whoS := match activator with
      | .you => "you"
      | .opponent => "your opponents"
      | _ => "players"
    let exS := if excludeMana then " unless they're mana abilities" else ""
    let tail := match mod with
      | .increaseGeneric (.const n) => s!"cost \{{n.toNat}} more to activate{exS}."
      | .reduceGeneric (.const n) => s!"cost \{{n.toNat}} less to activate{exS}."
      | .reduceGenericMin (.const n) minMana =>
        let minWord := if minMana == 1 then "one mana" else s!"{englishNumber minMana} mana"
        s!"cost \{{n.toNat}} less to activate{exS}. This effect can't reduce the mana in that cost to less than {minWord}."
      | .reduceGenericMin v minMana =>
        let minWord := if minMana == 1 then "one mana" else s!"{englishNumber minMana} mana"
        s!"cost \{X} less to activate{exS}, where X is {toOracleStr v { ctx with capitalize := false }}. This effect can't reduce the mana in that cost to less than {minWord}."
      | .increaseGeneric v => s!"cost \{X} more to activate{exS}, where X is {toOracleStr v { ctx with capitalize := false }}."
      | .reduceGeneric v => s!"cost \{X} less to activate{exS}, where X is {toOracleStr v { ctx with capitalize := false }}."
      | .reduceMana m _ => s!"cost {m} less to activate{exS}."
      | .increaseLife v => s!"cost an additional {toOracleStr v { ctx with capitalize := false }} life to activate{exS}."
      | _ => s!"cost \{1} more to activate{exS}."
    wrapCostModCond ctx cond? s!"Abilities {whoS} activate {tail}"
  else
  match tag?, tgt?, nth?, dyt, mod with
  | none, some tgtP, none, false, _ =>
    if sc == { zones := .allZones, pred := .anyObject } && (activator == .opponent || activator == .you) then
      let whoS := if activator == .you then "you" else "your opponents"
      let tS := toOracleStr tgtP { ctx with plural := false, capitalize := false }
      let tPhrase := if tgtP == .sameAs .this then "this permanent" else s!"{indefinite tS} {tS}"
      let tail := match mod with
        | .increaseGeneric (.const n) => s!"cost \{{n.toNat}} more to activate."
        | .reduceGeneric (.const n) => s!"cost \{{n.toNat}} less to activate."
        | .increaseGeneric v => s!"cost \{X} more to activate, where X is {toOracleStr v { ctx with capitalize := false }}."
        | .reduceGeneric v => s!"cost \{X} less to activate, where X is {toOracleStr v { ctx with capitalize := false }}."
        | .reduceMana m _ => s!"cost {m} less to activate."
        | .increaseLife v => s!"cost an additional {toOracleStr v { ctx with capitalize := false }} life to activate."
        | _ => "cost {1} more to activate."
      wrapCostModCond ctx cond? s!"Abilities {whoS} activate that target {tPhrase} {tail}"
    else
      let (scS, _) := renderScopeSubject ctx sc
      let tgtS := match tgtP with
        | .sameAs .this => " that target this permanent"
        | p => s!" that target {toOracleStr p { ctx with capitalize := false }}"
      let tail := match mod with
        | .reduceGeneric (.const n) => s!"cost \{{n.toNat}} less to activate."
        | .increaseGeneric (.const n) => s!"cost \{{n.toNat}} more to activate."
        | _ => "cost {1} less to activate."
      wrapCostModCond ctx cond? s!"Activated abilities of {scS}{tgtS} {tail}"
  | some (.equip _), some (.sameAs .this), none, false, .reduceGeneric (.const n) =>
    wrapCostModCond ctx cond? s!"Equip abilities you activate that target this creature cost \{{n.toNat}} less to activate."
  | some (.equip _), some (.sameAs .attachedHost), none, false, .reduceGeneric (.const n) =>
    wrapCostModCond ctx cond? s!"Equip abilities you activate that target enchanted creature cost \{{n.toNat}} less to activate."
  | some (.equip _), none, none, false, .reduceGeneric (.const n) =>
    if StaticAbility.isScopeSelf sc then
      wrapCostModCond ctx cond? s!"This Equipment's equip abilities cost \{{n.toNat}} less to activate."
    else if sc == { zones := .battlefield, pred := .all #[.otherThan .this, .hasSubtype (.literal .equipment)] } then
      wrapCostModCond ctx cond? s!"Equip abilities you activate of other Equipment cost \{{n.toNat}} less to activate."
    else
      wrapCostModCond ctx cond? s!"Equip abilities you activate cost \{{n.toNat}} less to activate."
  | some (.equip _), none, some 1, false, .alternativeFree =>
    wrapCostModCond ctx cond? "You may pay {0} rather than pay the equip cost of the first equip ability you activate each turn."
  | some (.equip _), none, some 1, true, .alternativeFree =>
    wrapCostModCond ctx cond? "You may pay {0} rather than pay the equip cost of the first equip ability you activate during each of your turns."
  | some .powerUp, none, some 1, true, .alternativeFree =>
    wrapCostModCond ctx cond? "You may pay {0} rather than pay the power-up cost of the first power-up ability you activate during each of your turns."
  | some .powerUp, none, none, false, .reduceGeneric (.const n) =>
    let (scS, _) := renderScopeSubject ctx sc
    wrapCostModCond ctx cond? s!"Power-up abilities of {scS} cost \{{n.toNat}} less to activate."
  | none, some tgtP, some 1, true, .reduceGeneric (.const n) =>
    if sc == { zones := .battlefield, pred := .anyObject } then
      let tS := toOracleStr tgtP { ctx with plural := false, capitalize := false }
      wrapCostModCond ctx cond? s!"The first activated ability you activate during your turn that targets {indefinite tS} {tS} costs \{{n.toNat}} less to activate."
    else
      let (scS, _) := renderScopeSubject ctx sc
      let tS := toOracleStr tgtP { ctx with capitalize := false }
      wrapCostModCond ctx cond? s!"The first activated ability of {scS} that target {tS} during each of your turns costs \{{n.toNat}} less to activate."
  | none, none, some 1, false, .reduceGeneric (.const n) =>
    let noun := toOracleStr sc { ctx with plural := false, capitalize := false }
    wrapCostModCond ctx cond? s!"The first activated ability of {indefinite noun} {noun} you activate each turn costs \{{n.toNat}} less to activate."
  | _, _, _, _, _ =>
    let (scS, _) := renderScopeSubject ctx sc
    let kindPlural := match tag? with
      | some t => s!"{activationTagWord t} abilities"
      | none => "activated abilities"
    let kindSing := match tag? with
      | some t => s!"{activationTagWord t} ability"
      | none => "activated ability"
    let (head, isSing) := match nth? with
      | some 1 => (s!"The first {kindSing} of {scS}", true)
      | some n => (s!"The {n}th {kindSing} of {scS}", true)
      | none => (s!"{capitalizeAscii kindPlural} of {scS}", false)
    let tgtS := match tgt? with
      | some (.sameAs .this) => " that target this permanent"
      | some p => s!" that target {toOracleStr p { ctx with capitalize := false }}"
      | none => ""
    let turnS := if nth?.isSome then (if dyt then " during each of your turns" else " each turn") else ""
    let verb := if isSing then "costs" else "cost"
    let tail := match mod with
      | .reduceGeneric (.const n) => s!"{verb} \{{n.toNat}} less to activate."
      | .reduceGeneric v => s!"{verb} \{X} less to activate, where X is {toOracleStr v { ctx with capitalize := false }}."
      | .reduceGenericMin (.const n) minMana =>
        let minWord := if minMana == 1 then "one mana" else s!"{englishNumber minMana} mana"
        s!"{verb} \{{n.toNat}} less to activate. This effect can't reduce the mana in that cost to less than {minWord}."
      | .reduceGenericMin v minMana =>
        let minWord := if minMana == 1 then "one mana" else s!"{englishNumber minMana} mana"
        s!"{verb} \{X} less to activate, where X is {toOracleStr v { ctx with capitalize := false }}. This effect can't reduce the mana in that cost to less than {minWord}."
      | .reduceMana m _ => s!"{verb} {m} less to activate."
      | .reduceColorOrGeneric c v =>
        let sym := toString (ManaSymbol.colored c)
        s!"{verb} {sym} (or \{1}) less to activate, where X is {toOracleStr v { ctx with capitalize := false }}."
      | .increaseGeneric (.const n) => s!"{verb} \{{n.toNat}} more to activate."
      | .increaseGeneric v => s!"{verb} \{X} more to activate, where X is {toOracleStr v { ctx with capitalize := false }}."
      | .increaseLife v => s!"{verb} an additional {toOracleStr v { ctx with capitalize := false }} life to activate."
      | .alternativeFree =>
        if isSing then "may be activated without paying its activation cost."
        else "may be activated without paying their activation costs."
      | .alternativeCost cs _ =>
        s!"may be activated by paying {cs.toNotation}."
      | .increaseManaPerExtraTarget mc =>
        s!"{verb} {mc} more to activate for each target beyond the first."
    wrapCostModCond ctx cond? s!"{head}{tgtS}{turnS} {tail}"

def renderCostMod (ctx : PrintCtx) (cond? : Option Condition) (tgt : CostTargetSpec)
    (mod : CostModification) : String :=
  match tgt with
  | .thisSpell => renderThisSpellCostMod ctx cond? mod
  | .spells caster pred nth? notFrom? az fromZ? yourTurn once secondFromZ? exceptCtrlTurn =>
    renderSpellsCostMod ctx cond? caster pred nth? notFrom? az fromZ? yourTurn once secondFromZ? exceptCtrlTurn mod
  | .abilities activator tag? sc tgt? nth? dyt exMana =>
    renderAbilitiesCostMod ctx cond? activator tag? sc tgt? nth? dyt exMana mod
  | .unlockDoors who =>
    let whoS := if who == PlayerFilter.you then "you pay" else s!"{toOracleStr who { ctx with capitalize := false }} pays"
    let tail := match mod with
      | .reduceGeneric (.const n) => s!"cost \{{n.toNat}} less."
      | .reduceGeneric v => s!"cost \{X} less, where X is {toOracleStr v { ctx with capitalize := false }}."
      | .increaseGeneric (.const n) => s!"cost \{{n.toNat}} more."
      | .increaseGeneric v => s!"cost \{X} more, where X is {toOracleStr v { ctx with capitalize := false }}."
      | .reduceMana m _ => s!"cost {m} less."
      | .alternativeFree => "may be paid as {0}."
      | _ => "cost {1} less."
    wrapCostModCond ctx cond? s!"Unlock costs {whoS} {tail}"
  | .plotFromHand who =>
    let poss := if who == PlayerFilter.you then "your" else s!"{toOracleStr who { ctx with capitalize := false }}'s"
    let tail := match mod with
      | .reduceGeneric (.const n) => s!"costs \{{n.toNat}} less."
      | .reduceGeneric v => s!"costs \{X} less, where X is {toOracleStr v { ctx with capitalize := false }}."
      | .increaseGeneric (.const n) => s!"costs \{{n.toNat}} more."
      | .increaseGeneric v => s!"costs \{X} more, where X is {toOracleStr v { ctx with capitalize := false }}."
      | _ => "costs {1} less."
    wrapCostModCond ctx cond? s!"Plotting cards from {poss} hand {tail}"
  | .thisDisguise =>
    let tail := match mod with
      | .reduceGeneric (.const n) => s!"is reduced by \{{n.toNat}}."
      | .reduceGeneric (.aggregate .count .one (.inZones zs pred)) =>
        let fS := toOracleStr ({ zones := zs, pred } : ObjectFilter) { ctx with plural := false, capitalize := false }
        s!"is reduced by \{1} for each {fS}."
      | .reduceGeneric v => s!"is reduced by \{X}, where X is {toOracleStr v { ctx with capitalize := false }}."
      | .reduceMana m _ => s!"is reduced by {m}."
      | _ => "is reduced by {1}."
    wrapCostModCond ctx cond? s!"This permanent's disguise cost {tail}"

def renderEnchant (ctx : PrintCtx) (slot : TargetSlot) : String :=
  match slot.domain with
  | .object zs pred@(.any #[.hasType .artifact, .all #[.not (.hasSubtype (.literal s)), .hasType .enchantment]])
  | .object zs pred@(.any #[.hasType .artifact, .all #[.hasType .enchantment, .not (.hasSubtype (.literal s))]]) =>
    if s == .aura then "Enchant artifact or non-Aura enchantment"
    else s!"Enchant {toOracleStr ({ zones := zs, pred } : ObjectFilter) { ctx with plural := false, capitalize := false }}"
  | .object _ (.all #[.hasType .creature, .controlledBy { relation := .you, pred := .any }]) =>
    "Enchant creature you control"
  | .object _ (.all #[.hasType .creature, .sameAs .chosenObject]) =>
    "Enchant creature put onto the battlefield with this permanent"
  | .object zs pred =>
    s!"Enchant {toOracleStr ({ zones := zs, pred } : ObjectFilter) { ctx with plural := false, capitalize := false }}"
  | .player { relation := .anyPlayer, pred := .any } =>
    "Enchant player"
  | .player pf =>
    s!"Enchant {toOracleStr pf { ctx with plural := false, capitalize := false }}"
  | other => s!"Enchant {toOracleStr other { ctx with capitalize := false }}"

end PrintOracle

end Mtg.Engine
