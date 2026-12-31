import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer

/-!
# Stage-5 Discourse & Anaphora Binder (CR 608.2c, 603.12, 614.6)

Tracks cross-sentence discourse context (`DiscourseCtx`) across multi-sentence
one-shot `Instruction` sequences:
- Resolves object anaphora (`"it"`, `"them"`, `"that creature"`, `"those cards"`,
  `"the exiled card"`, etc.) to `.target slot`, `.stepObjects var`, `.attachedHost`,
  `.triggerSubject`, or `.this`.
- Resolves player anaphora (`"its controller"`, `"its owner"`, `"that player"`,
  `"they"`) to `.controllerOf ...`, `.ownerOf ...`, `.target slot`, or
  `.triggerPlayer ...`.
- Resolves post-replacement step references (`"<noun>s exiled/destroyed/milled/created/
  sacrificed/discarded/returned this way"`, `"that many"`, `"excess damage dealt this way"`)
  by wrapping the antecedent step in `Instruction.bind v step cont` (CR 614.6).
- Binds trailing `"where X is <ValueExpr>"` clauses by substituting `ValueExpr.chosenX`.
- Folds `"You may <action>. If you do, <consequence>.[ Otherwise, <alt>.]"` into
  `Instruction.optional` and `"You may <action>. When you do, <reflexive>."` into
  `Instruction.optional` + `Instruction.queueReflexiveTrigger` (CR 603.12).
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-- Recursive parsers for `"..."` quoted sub-abilities passed into Stage-4b
token/emblem/static/instruction grammars and tied by `AbilityGrammar`. -/
structure QuotedAbilityParsers where
  parseStatic : String → String → Option StaticAbility
  parseTriggered : String → String → Option TriggeredAbility
  parseTriggeredMany : String → String → Option (Array TriggeredAbility) :=
    fun raw cn => (parseTriggered raw cn).map (#[·])
  parseActivated : String → String → Option ActivatedAbility
  parseEffect : String → String → Option Effect

/-- Empty default callbacks (used in standalone unit checks before tying the knot). -/
def QuotedAbilityParsers.empty : QuotedAbilityParsers := {
  parseStatic := fun _ _ => none
  parseTriggered := fun _ _ => none
  parseTriggeredMany := fun _ _ => none
  parseActivated := fun _ _ => none
  parseEffect := fun _ _ => none
}

instance : Inhabited QuotedAbilityParsers := ⟨QuotedAbilityParsers.empty⟩

/-- Structured options for `parseCompositionalEffect`, replacing its former
positional parameter list. -/
structure EffectParseOpts where
  cardName : String := ""
  isTrigger : Bool := false
  isSelfTrigger : Bool := false
  initLastPlayer? : Option PlayerExpr := none
  initTriggerPlayerRole? : Option PlayerExpr := none
  attachedHostCtx : Bool := false
  initLastActionVar? : Option VarId := none
  initLastColorVar? : Option VarId := none
  isSpell : Bool := false
  initLastSubject? : Option ObjectExpr := none
  initNextVarIdx : Nat := 0
  diffThreshold? : Option Int := none
  initLastCmpDiff? : Option (ValueExpr × ValueExpr) := none
  isCreatureSource : Bool := false
deriving Inhabited

/-- Cross-sentence discourse state threaded through Stage-4/5 instruction parsing. -/
structure DiscourseCtx where
  cardName : String := ""
  slots : Array TargetSlot := #[]
  crossConstraints : Array CrossSlotConstraint := #[]
  lastTargetSlot? : Option Nat := none
  lastSubject? : Option ObjectExpr := none
  lastPlayer? : Option PlayerExpr := none
  lastActionVar? : Option VarId := none
  lastColorVar? : Option VarId := none
  nextVarIdx : Nat := 0
  boundX? : Option ValueExpr := none
  isTrigger : Bool := false
  isSelfTrigger : Bool := false
  isSpell : Bool := false
  attachedHostCtx : Bool := false
  triggerPlayerRole? : Option PlayerExpr := none
  lastRevealUntilPred? : Option ObjectPred := none
  lastActionWasLife : Bool := false
  lastActionWasCounters : Bool := false
  lastActionWasExile : Bool := false
  lastActionWasSacrifice : Bool := false
  lastActionWasControl : Bool := false
  lastActionIsPlural : Bool := false
  lastChoiceIsBasicLand : Bool := false
  lastCounterKind? : Option CounterKind := none
  diffThreshold? : Option Int := none
  condValueRef? : Option ValueExpr := none
  lastCmpDiff? : Option (ValueExpr × ValueExpr) := none
  isCreatureSource : Bool := false
deriving Inhabited

/-- Recursive callbacks passed from `InstructionGrammar` into the four parallel
`AtomicInstr/*` verb-dispatch modules so they compile independently. -/
structure AtomicInstrHooks where
  parseAtomic : DiscourseCtx → String → Option (Instruction × Bool × DiscourseCtx)
  parseSingleClause : DiscourseCtx → String → Option (Instruction × Bool × DiscourseCtx)
  parseEffect : String → EffectParseOpts → Option Effect

namespace DiscourseCtx

/-- Append a new `TargetSlot` and record it as the most recent discourse antecedent. -/
def pushTargetSlot (ctx : DiscourseCtx) (slot : TargetSlot) : Nat × DiscourseCtx :=
  let idx := ctx.slots.size
  let isPlayer :=
    match slot.domain with
    | .player _ => true
    | _ => false
  let objExpr : ObjectExpr :=
    if idx > 0 then .target idx
    else match slot.count with
      | .exact 1 | .upTo 1 => .target idx
      | _ => .allTargets
  let ctx' : DiscourseCtx := {
    ctx with
    slots := ctx.slots.push slot
    lastTargetSlot? := some idx
    lastSubject? := if isPlayer then ctx.lastSubject? else some objExpr
    lastPlayer? := if isPlayer then some (.target idx) else ctx.lastPlayer?
  }
  (idx, ctx')

/-- Allocate a fresh lexical `VarId` for an antecedent step that a later sentence
may reference via `"this way"` / `"that many"` / `"those cards"`. -/
def allocVar (ctx : DiscourseCtx) : VarId × DiscourseCtx :=
  let v : VarId := ⟨ctx.nextVarIdx⟩
  (v, { ctx with lastActionVar? := some v, lastRevealUntilPred? := none, lastActionWasLife := false, lastActionWasCounters := false, lastActionWasExile := false, lastActionWasControl := false, lastActionIsPlural := false, nextVarIdx := ctx.nextVarIdx + 1 })

/-- Allocate a fresh lexical `VarId` for a `forEach` loop variable without overwriting
`lastActionVar?` from an earlier antecedent step (e.g. *Worlds Within Worlds*). -/
def allocLoopVar (ctx : DiscourseCtx) : VarId × DiscourseCtx :=
  let v : VarId := ⟨ctx.nextVarIdx⟩
  (v, { ctx with nextVarIdx := ctx.nextVarIdx + 1 })

/-- Final `TargetSpec` collected from the discourse context. -/
def toTargetSpec (ctx : DiscourseCtx) : TargetSpec :=
  { slots := ctx.slots, crossSlotConstraints := ctx.crossConstraints }

private def cleanLow (s : String) : String :=
  let s := (collapseWs (normalizeTypography s)).trimAscii.copy
  let s := if s.endsWith "." || s.endsWith "," then (s.dropEnd 1).trimAscii.copy else s
  lowerAscii s

/-- True when `phrase` is a self-reference to the source object. -/
def isSelfPhrase (phrase : String) : Bool :=
  match cleanLow phrase with
  | "this" | "this object" | "this permanent" | "this creature" | "this artifact" | "this enchantment"
  | "this equipment" | "this fortification" | "this aura" | "this land" | "this planeswalker" | "this card"
  | "this spell" | "this saga" | "this case" | "this class" | "this room" | "this token" | "this tokens" | "this vehicle"
  | "this spacecraft" | "this emblem" | "this battle" | "this siege" | "this scheme" => true
  | _ => false

/-- Resolve an object anaphor (`"it"`, `"them"`, `"that creature"`, `"those cards"`,
`"this permanent"`, `"equipped creature"`, `"the cards exiled this way"`, etc.)
against the current `DiscourseCtx`. -/
def resolveObjectAnaphor? (ctx : DiscourseCtx) (phrase : String) : Option ObjectExpr :=
  let l := cleanLow phrase
  if isSelfPhrase l then
    some .this
  else if l == "enchanted creature" || l == "enchanted permanent" || l == "equipped creature" ||
      l == "enchanted planeswalker" ||
      l == "enchanted artifact" || l == "enchanted land" || l == "fortified land" ||
      l == "enchanted forest" || l == "enchanted island" || l == "enchanted swamp" ||
      l == "enchanted mountain" || l == "enchanted plains" ||
      l == "enchanted or equipped permanent" || l == "equipped or enchanted permanent" then
    some .attachedHost
  else if l.startsWith "the objects from step " then
    let nStr := (l.drop "the objects from step ".length).trimAscii.copy
    if !nStr.isEmpty && nStr.all Char.isDigit then
      nStr.toNat?.map fun n => .stepObjects ⟨n⟩
    else none
  else if l == "those exiled cards" then
    if ctx.lastActionWasExile then
      match ctx.lastActionVar? with
      | some v => some (.stepObjects v)
      | none => some .costPaidObjects
    else some .costPaidObjects
  else if l.endsWith " this way" && !l.contains " equal to " && !l.startsWith "up to " &&
      (l.startsWith "it " || l.startsWith "them " || l.startsWith "that " || l.startsWith "those " ||
       l.startsWith "the " || l.startsWith "cards " || l.startsWith "permanents " ||
       l.startsWith "creatures " || l.startsWith "tokens " || l.startsWith "lands " ||
       l.startsWith "artifacts " || l.startsWith "spells " || l.startsWith "objects ") then
    match ctx.lastActionVar? with
    | some v => some (.stepObjects v)
    | none =>
      if ctx.isTrigger then some .triggerSubject
      else ctx.lastSubject?
  else if l == "the spell you cast" && ctx.isTrigger then
    some .triggerSubject
  else if l == "he" || l == "she" || l == "him" || l == "her" then
    some .this
  else if l == "the chosen creature" || l == "the chosen permanent" || l == "the chosen creatures" then
    match ctx.lastSubject? with
    | some (subj@(.target _)) => some subj
    | some .allTargets => some .allTargets
    | _ =>
      match ctx.lastActionVar? with
      | some v => some (.stepObjects v)
      | none =>
        match ctx.lastSubject? with
        | some subj => some subj
        | none => if ctx.isTrigger then some .triggerSubject else none
  else if l == "the chosen cards" || l == "the chosen card" then
    match ctx.lastSubject? with
    | some subj@(.allTargets) | some subj@(.target _) => some subj
    | _ =>
      match ctx.lastActionVar? with
      | some v => some (.stepObjects v)
      | none =>
        match ctx.lastSubject? with
        | some subj => some subj
        | none => if ctx.isTrigger then some .triggerSubject else none
  else if l == "the exiled cards" || l == "the exiled card" || l == "the exiled creature" ||
      l == "the exiled permanent" then
    match ctx.lastActionVar? with
    | some v =>
      if ctx.lastActionWasExile then some (.stepObjects v)
      else some (.linkedExile .this)
    | none =>
      match ctx.lastSubject? with
      | some subj => some subj
      | none => if ctx.isTrigger then some .triggerSubject else none
  else if l == "those cards" || l == "those creatures" || l == "those permanents" ||
      l == "each of those creatures" || l == "each of those permanents" ||
      l == "those tokens" || l == "those objects" ||
      l == "the amassed army" || l == "that token" || l == "that card" || l == "those lands" then
    match ctx.lastActionVar? with
    | some v =>
      if l == "that card" then
        match ctx.lastRevealUntilPred? with
        | some pred => some (.filter (.stepObjects v) pred)
        | none => some (.stepObjects v)
      else some (.stepObjects v)
    | none =>
      match ctx.lastSubject? with
      | some subj => some subj
      | none => if ctx.isTrigger then some .triggerSubject else none
  else if ((l == "that permanent" || ((l == "that land" || l == "that spell" || l == "that object") && !ctx.isSelfTrigger)) &&
        ctx.isTrigger && ctx.lastSubject?.isNone) ||
      ((l == "that permanent" || l == "that creature" || l == "that artifact" ||
        l == "that enchantment" || l == "that land" || l == "that spell" || l == "that object") &&
        ctx.isTrigger && !ctx.isSelfTrigger && !ctx.attachedHostCtx && ctx.lastSubject? == some .this) ||
      ((l == "that permanent" || l == "that creature" || l == "that artifact" ||
        l == "that enchantment" || l == "that land" || l == "that planeswalker") &&
        ctx.isTrigger && !ctx.isSelfTrigger && !ctx.attachedHostCtx &&
        match ctx.lastSubject? with
        | some (.target slotIdx) =>
          match ctx.slots[slotIdx]? with
          | some slot =>
            match slot.domain with
            | .object z p =>
              !z.zones.contains .battlefield ||
                (l == "that creature" &&
                  match p with
                  | .hasType .land => true
                  | .all ps => ps.contains (.hasType .land) && !ps.contains (.hasType .creature)
                  | _ => false)
            | _ => false
          | none => false
        | _ => false) ||
      (l == "that object" &&
        ctx.isTrigger && !ctx.isSelfTrigger && !ctx.attachedHostCtx) ||
      ((l == "that mount or vehicle" || l == "that vehicle or mount") &&
        ctx.isTrigger && !ctx.isSelfTrigger && !ctx.attachedHostCtx &&
        (ctx.lastSubject?.isNone || ctx.lastSubject? == some .this)) ||
      (l == "the blocking creature" &&
        ctx.isTrigger && !ctx.isSelfTrigger && !ctx.attachedHostCtx) ||
      ((l == "that attacking creature" || l == "the attacking creature" || l == "the creature that attacked") &&
        ctx.isTrigger && !ctx.isSelfTrigger && !ctx.attachedHostCtx) ||
      (l == "that spell" &&
        ctx.isTrigger && !ctx.isSelfTrigger && !ctx.attachedHostCtx &&
        match ctx.lastSubject? with
        | some (.target slotIdx) =>
          match ctx.slots[slotIdx]? with
          | some slot =>
            match slot.domain with
            | .object z _ => !z.zones.contains .stack
            | _ => false
          | none => false
        | _ => false) then
    some .triggerSubject
  else if l == "it" || l == "them" || l == "they" || l == "each of them" ||
      l == "that object" || l == "that creature" || l == "that permanent" ||
      l == "that artifact" || l == "that enchantment" ||
      l == "that spell" || l == "that land" || l == "that planeswalker" ||
      l == "that target" || l == "those targets" || l == "that nonland permanent" ||
      (l.startsWith "that " && (CardSubtype.ofOracle? ((l.drop 5).trimAscii.copy)).isSome) then
    let subOpt? := if l.startsWith "that " then CardSubtype.ofOracle? ((l.drop 5).trimAscii.copy) else none
    let lastSubjMatchesSub : Bool :=
      match subOpt?, ctx.lastSubject? with
      | some sub, some (.target slotIdx) =>
        match ctx.slots[slotIdx]? with
        | some slot =>
          match slot.domain with
          | .object _ p =>
            let hasSub : ObjectPred → Bool := fun pr =>
              match pr with
              | .hasSubtype (.literal s) => s == sub
              | .all ps => ps.any fun | .hasSubtype (.literal s) => s == sub | _ => false
              | _ => false
            hasSub p
          | _ => false
        | none => false
      | _, _ => false
    if subOpt?.isSome &&
        ctx.isTrigger && !ctx.isSelfTrigger && !ctx.attachedHostCtx &&
        (ctx.lastSubject?.isNone || ctx.lastSubject? == some .this || !lastSubjMatchesSub) then
      some .triggerSubject
    else
      match ctx.lastSubject? with
      | some subj => some subj
      | none =>
        match ctx.lastActionVar? with
        | some v =>
          if l == "it" then
            if ctx.lastActionIsPlural && ctx.isSelfTrigger then some .this
            else
              match ctx.lastRevealUntilPred? with
              | some pred => some (.filter (.stepObjects v) pred)
              | none => some (.stepObjects v)
          else some (.stepObjects v)
        | none =>
          if ctx.attachedHostCtx then some .attachedHost
          else if ctx.isSelfTrigger then some .this
          else if ctx.isTrigger then some .triggerSubject
          else some .this
  else if l == "that nonland card" then
    match ctx.lastActionVar?, ctx.lastRevealUntilPred? with
    | some v, some pred => some (.filter (.stepObjects v) pred)
    | some v, none => some (.filter (.stepObjects v) (.not (.hasType .land)))
    | none, _ => ctx.lastSubject?
  else
    none

/-- Resolve a player anaphor (`"its controller"`, `"its owner"`, `"that player"`,
`"they"`, `"that creature's controller"`, etc.) against `DiscourseCtx`. -/
def resolvePlayerAnaphor? (ctx : DiscourseCtx) (phrase : String) : Option PlayerExpr :=
  let l := cleanLow phrase
  let lastObj :=
    ctx.lastSubject?.getD (if ctx.isTrigger then .triggerSubject else .this)
  if l.startsWith "the player from step " then
    let nStr := (l.drop "the player from step ".length).trimAscii.copy
    if !nStr.isEmpty && nStr.all Char.isDigit then
      nStr.toNat?.map fun n => .stepPlayers ⟨n⟩
    else none
  else if l == "the active player" || l == "active player" then
    some .activePlayer
  else if l == "defending player" || l == "the defending player" then
    some .defendingPlayer
  else if l == "its controller" || l == "their controller" || l == "that creature's controller" ||
      l == "the creature's controller" || l == "the permanent's controller" ||
      l == "that permanent's controller" || l == "that spell's controller" ||
      l == "that source's controller" ||
      l == "that artifact's controller" || l == "that object's controller" then
    some (.controllerOf lastObj)
  else if l == "its owner" || l == "their owner" || l == "that creature's owner" ||
      l == "the creature's owner" || l == "the permanent's owner" ||
      l == "that permanent's owner" || l == "that card's owner" ||
      l == "that spell's owner" then
    some (.ownerOf lastObj)
  else if l == "enchanted creature's controller" || l == "enchanted permanent's controller" ||
      l == "equipped creature's controller" || l == "fortified land's controller" then
    some (.controllerOf .attachedHost)
  else if l == "the chosen player" || l == "the chosen opponent" then
    match ctx.lastPlayer? with
    | some p@(.target _) | some p@(.stepPlayers _) => some p
    | _ => none
  else if l == "that player" || l == "that opponent" || l == "they" || l == "them" then
    match ctx.lastPlayer? with
    | some p => some p
    | none =>
      match ctx.triggerPlayerRole? with
      | some tp => some tp
      | none =>
        match ctx.lastSubject? with
        | some (obj@(.target _)) => some (.controllerOf obj)
        | _ =>
          if ctx.isTrigger then some (.triggerPlayer .actor)
          else some (.controllerOf lastObj)
  else
    none

/-- Resolve a `"this way"` / `"that many"` / `"excess damage"` metric phrase into
`ValueExpr.stepMetric` bound to the active antecedent `VarId`. -/
def resolveStepMetric? (ctx : DiscourseCtx) (phrase : String) : Option ValueExpr :=
  let l := cleanLow phrase
  match ctx.lastActionVar? with
  | none =>
    if l == "that many" || l == "that much" || l == "the number of nonland cards milled this way" then
      some .eventAmount
    else none
  | some v =>
    if l == "the number of cards that changed zones this way" then
      some (.stepMetric .movedCardsCount v)
    else if l == "the number of cards revealed this way" then
      some (.stepMetric .revealedCardsCount v)
    else if l == "the number of cards exiled from their hand this way" ||
        l == "card exiled from their hand this way" || l == "cards exiled from their hand this way" ||
        l == "for each card exiled from their hand this way" then
      some (.stepMetric .movedFromHandCount v)
    else if l == "the number of cards put into your graveyard this way" ||
        l == "card put into your graveyard this way" || l == "cards put into your graveyard this way" ||
        l == "for each card put into your graveyard this way" then
      some (.stepMetric .movedToGraveyardCount v)
    else if l == "the number of cards you put on top of your library this way" ||
        l == "card you put on top of your library this way" ||
        l == "cards you put on top of your library this way" then
      some (.stepMetric .putOnTopCount v)
    else if l == "the number of cards moved this way" then
      some (.stepMetric .movedCount v)
    else if l == "their total power" || (l.contains "total power" && l.contains "this way") then
      some (.stepMetric .sumPower v)
    else if l.contains "excess damage" && l.contains "this way" then
      some (.stepMetric .excessDamage v)
    else if l.contains "damage dealt this way" || l.contains "amount of damage dealt this way" then
      some (.stepMetric .damageDealt v)
    else if l.contains "life lost this way" || l.contains "life gained this way" then
      some (.stepMetric .lifeChanged v)
    else if l.contains "counters removed this way" || l.contains "counter removed this way" ||
        l.contains "counters put this way" || l.contains "counter put this way" ||
        l.contains "counters modified this way" || l.contains "counter modified this way" then
      some (.stepMetric .countersChanged v)
    else if l == "the number of players affected this way" then
      some (.stepMetric .distinctPlayersAffected v)
    else if l.contains "tokens created this way" then
      some (.stepMetric .createdCount v)
    else if l.contains "total power" && l.contains "this way" then
      some (.stepMetric .sumPower v)
    else if l.contains "coins that came up heads" || l.contains "coin that came up heads" then
      some (.stepMetric .headsCount v)
    else if l == "for each even result" || l == "the number of even results" then
      some (.stepMetric .evenCount v)
    else if l == "for each odd result" || l == "the number of odd results" then
      some (.stepMetric .oddCount v)
    else if l.startsWith "the greatest " || l.startsWith "the least " || l.startsWith "the total " ||
        l.startsWith "the mana value " || l.startsWith "the power " || l.startsWith "the toughness " ||
        l.startsWith "the loyalty " || l.startsWith "the defense " ||
        l.contains "'s mana value" || l.contains "'s power" || l.contains "'s toughness" ||
        l.startsWith "the number of colors" || l.startsWith "twice " || l.startsWith "half " ||
        l.contains " plus " || l.contains " minus " || l.contains " times " || l.contains " divided by " then
      none
    else if l == "that many" || l == "that much" then
      if ctx.lastActionWasControl then some .eventAmount
      else if let some cv := ctx.condValueRef? then some cv
      else some (.stepMetric .movedCount v)
    else if l.contains "this way" then
      -- Only treat unfiltered `"the number of cards/permanents/creatures/objects <verb> this way"`
      -- as a step metric (CR 713.8e: cards -> `.movedCardsCount`, permanents/objects/creatures/tokens/lands -> `.movedCount`);
      -- filtered phrases like `"the number of nonartifact creatures destroyed this way"` or
      -- `"creature card exiled this way"` are parsed as `.aggregate .count .one (.filter (.stepObjects v) pred)`.
      let isUnfilteredCardPhrase (p : String) : Bool :=
        (p.startsWith "card " || p.startsWith "cards ") &&
          !p.startsWith "card with " && !p.startsWith "cards with " &&
          !p.startsWith "card that " && !p.startsWith "cards that " &&
          !p.startsWith "card you " && !p.startsWith "cards you " &&
          !p.startsWith "card your " && !p.startsWith "cards your " &&
          !p.startsWith "card an " && !p.startsWith "cards an " &&
          !p.startsWith "card of " && !p.startsWith "cards of "
      if l.startsWith "the number of " then
        let afterNum := (l.drop 14).copy
        if isUnfilteredCardPhrase afterNum then
          some (.stepMetric .movedCardsCount v)
        else
          let isUnfilteredObj :=
            afterNum.startsWith "permanents " ||
            afterNum.startsWith "objects " || afterNum.startsWith "creatures " ||
            afterNum.startsWith "tokens " || afterNum.startsWith "lands "
          if isUnfilteredObj then some (.stepMetric .movedCount v) else none
      else
        let core :=
          if l.startsWith "for each " then (l.drop 9).copy
          else if l.startsWith "each " then (l.drop 5).copy
          else l
        if core == "card" || core == "cards" || isUnfilteredCardPhrase core then
          some (.stepMetric .movedCardsCount v)
        else if core.endsWith " card" || core.endsWith " cards" ||
            core.contains " card " || core.contains " cards " ||
            core.startsWith "card " || core.startsWith "cards " then
          -- Modified card nouns (e.g. `"creature card exiled this way"`, `"nonland card discarded this way"`,
          -- `"card with mana value 3 or less exiled this way"`) must fall through to filtered `.stepObjects`.
          none
        else
          some (.stepMetric .movedCount v)
    else
      none

end DiscourseCtx

/-- True when a count phrase explicitly counts physical cards, including modified card nouns
such as `"creature card"` or `"nonland card"` (CR 713.8e: a split melded permanent counts as
2 cards, whereas `"permanent"` / `"creature"` / `"object"` counts as 1). -/
def isCardZoneCountPhrase (s : String) : Bool :=
  let l := lower s
  l == "card" || l == "cards" ||
    l.startsWith "card " || l.startsWith "cards " ||
    l.endsWith " card" || l.endsWith " cards" ||
    l.contains " card " || l.contains " cards "

/-! ### Lexical `VarId` Occurrence Check & `Instruction.bind` Wrapping -/

private def mentionsVarFold (v : VarId) : AstFold Bool := {
  expr := {
    shortCircuit := id
    onVar := fun u acc => acc || u == v
  }
  skipBoundBody := (· == v)
}

/-- True when `instr` references `v` free (respecting lexical shadowing in `.bind`,
`.forEach`, and `.optional` cost-binders). -/
def instrMentionsVar (v : VarId) (instr : Instruction) : Bool :=
  (mentionsVarFold v).foldInstruction false instr

private def mentionsExcessFold (v : VarId) : AstFold Bool := {
  expr := {
    shortCircuit := id
    onValueExpr := fun val acc => acc || match val with | .stepMetric .excessDamage u => u == v | _ => false
  }
  skipBoundBody := (· == v)
}

/-- True when `Instruction` reads `.stepMetric .excessDamage v` (so the antecedent
`DamageOp.deal` must set `trackExcess := true`). -/
private def instrMentionsExcess (v : VarId) (instr : Instruction) : Bool :=
  (mentionsExcessFold v).foldInstruction false instr

private def enableTrackExcessIfNeeded (v : VarId) (step cont : Instruction) : Instruction :=
  match step with
  | .damage (.deal src to amt flags) =>
    if !flags.trackExcess && instrMentionsExcess v cont then
      .damage (.deal src to amt { flags with trackExcess := true })
    else step
  | _ => step

/-- Flatten nested `.seq` / `.noop` into a clean instruction sequence. -/
def flattenInstrSeq (xs : Array Instruction) : Instruction :=
  let rec collect (acc : Array Instruction) (i : Instruction) : Array Instruction :=
    match i with
    | .noop => acc
    | .seq sub => sub.attach.foldl (fun a ⟨s, _⟩ => collect a s) acc
    | other => acc.push other
  let flat := xs.foldl collect #[]
  match flat.toList with
  | [] => .noop
  | [x] => x
  | _ => .seq flat

private def varUsedInStepsFrom (v : VarId) (steps0 : Array (Option VarId × Instruction)) (j : Nat) : Bool :=
  if hj : j < steps0.size then
    if instrMentionsVar v steps0[j].2 then true
    else varUsedInStepsFrom v steps0 (j + 1)
  else false
termination_by steps0.size - j

/-- Combine a sequence of `(Option VarId × Instruction)` steps, automatically
inserting `Instruction.bind v step cont` whenever a later step references `v`
(CR 608.2c / 614.6), and flattening plain unreferenced steps into `.seq`. -/
def assembleBoundSteps (steps0 : Array (Option VarId × Instruction)) : Instruction :=
  let rec expandSteps (acc : Array (Option VarId × Instruction)) (s : Instruction) :
      Array (Option VarId × Instruction) :=
    match s with
    | .noop => acc
    | .seq sub => sub.attach.foldl (fun a ⟨x, _⟩ => expandSteps a x) acc
    | other => acc.push (none, other)
  let rec collectSteps (i : Nat) (acc : Array (Option VarId × Instruction)) :
      Array (Option VarId × Instruction) :=
    if hi : i < steps0.size then
      let (v?, s) := steps0[i]
      let acc' :=
        match v? with
        | none => expandSteps acc s
        | some v =>
          if varUsedInStepsFrom v steps0 (i + 1) then acc.push (some v, s)
          else expandSteps acc s
      collectSteps (i + 1) acc'
    else acc
  termination_by steps0.size - i
  let steps : Array (Option VarId × Instruction) := collectSteps 0 #[]
  let rec go (idx : Nat) : Instruction :=
    if hidx : idx < steps.size then
      let (v?, step) := steps[idx]
      if hnext : idx + 1 < steps.size then
        let cont := go (idx + 1)
        match v?, step with
        | some v, _ =>
          if instrMentionsVar v cont then
            if hnext2 : idx + 2 < steps.size then
              let (vNext?, nextStep) := steps[idx + 1]
              let rest := go (idx + 2)
              if !instrMentionsVar v rest && (vNext?.map (fun vn => !instrMentionsVar vn rest) |>.getD true) then
                let step' := enableTrackExcessIfNeeded v step nextStep
                flattenInstrSeq #[.bind v step' nextStep, rest]
              else
                let step' := enableTrackExcessIfNeeded v step cont
                .bind v step' cont
            else
              let step' := enableTrackExcessIfNeeded v step cont
              .bind v step' cont
          else flattenInstrSeq #[step, cont]
        | none, .bind v innerStep innerCont =>
          if instrMentionsVar v cont then
            let fullCont := flattenInstrSeq #[innerCont, cont]
            let innerStep' := enableTrackExcessIfNeeded v innerStep fullCont
            .bind v innerStep' fullCont
          else flattenInstrSeq #[step, cont]
        | none, _ => flattenInstrSeq #[step, cont]
      else step
    else .noop
  termination_by steps.size - idx
  go 0

/-! ### `where X is <ValueExpr>` Substitution -/

private def substXTransform (xVal : ValueExpr) : AstTransform := {
  expr := {
    onValueExpr := fun
      | .chosenX => xVal
      | other => other
  }
}

/-- Replace `ValueExpr.chosenX` with `xVal` inside a `ValueExpr`. -/
def substValueX (xVal : ValueExpr) (v : ValueExpr) : ValueExpr :=
  (substXTransform xVal).expr.mapValueExpr v

/-- Substitute `ValueExpr.chosenX` inside target slots (both `TargetDomain` predicates
like `mana value X or less` and `xBound?` on `.exactX`/`.upToX` counts). -/
def substSlotsX (xVal : ValueExpr) (slots : Array TargetSlot) : Array TargetSlot :=
  let tr := substXTransform xVal
  slots.map fun sl =>
    let sl' := tr.mapTargetSlot sl
    match sl'.count, sl'.xBound? with
    | .exactX, none | .upToX, none => { sl' with xBound? := some xVal }
    | _, _ => sl'

/-- Replace `ValueExpr.chosenX` with `xVal` inside a `ContinuousModification`. -/
def substXContinuousMod (xVal : ValueExpr) (cm : ContinuousModification) : ContinuousModification :=
  (substXTransform xVal).mapContinuousModification cm

/-- Replace `ValueExpr.chosenX` with `xVal` across an entire `Instruction` tree
(used when binding trailing `", where X is <ValueExpr>"` clauses). -/
def substInstrX (xVal : ValueExpr) (instr : Instruction) : Instruction :=
  (substXTransform xVal).mapInstruction instr

/-- Build a CR 603.12 reflexive trigger instruction `"When you do, <eff>"`. -/
def mkReflexiveWhenYouDo (eff : Effect) : Instruction :=
  .queueReflexiveTrigger {
    word := .when
    pattern := .thisEnters -- marker pattern; reflexive firing uses `Instruction.queueReflexiveTrigger`
    effect := eff
  }

/-! ### Canonical Bound `VarId` Normalization (α-renaming) -/

private def renameVar (env : List (VarId × VarId)) (v : VarId) : VarId :=
  match env.find? (fun p => p.1 == v) with
  | some (_, v') => v'
  | none => v

private def envAstTransform (env : List (VarId × VarId)) : AstTransform :=
  if env.isEmpty then {}
  else { expr := { onVar := renameVar env } }

/-- Total fueled α-renaming helper for `normalizeBoundVars`. Every recursive call
descends into a strict `Instruction` subterm (`sizeOf child < sizeOf parent`), so
initial fuel `sizeOf instr` strictly exceeds the maximum possible call depth. -/
private def normalizeBoundVarsAux (fuel depth : Nat) (env : List (VarId × VarId))
    (instr : Instruction) : Instruction :=
  match fuel with
  | 0 => (envAstTransform env).mapInstruction instr
  | fuel' + 1 =>
    let trEnv := envAstTransform env
    let tr : AstTransform := {
      expr := trEnv.expr
      onInstr? := fun
        | .bind v step cont =>
          let step' := normalizeBoundVarsAux fuel' depth env step
          let v' : VarId := ⟨depth⟩
          let cont' := normalizeBoundVarsAux fuel' (depth + 1) ((v, v') :: env) cont
          some (.bind v' step' cont')
        | .forEach iter v body =>
          let iter' := trEnv.mapForEachSpec iter
          let v' : VarId := ⟨depth⟩
          let body' := normalizeBoundVarsAux fuel' (depth + 1) ((v, v') :: env) body
          some (.forEach iter' v' body')
        | .repeatWhile cond v step optional =>
          let step' := normalizeBoundVarsAux fuel' depth env step
          let v' : VarId := ⟨depth⟩
          let cond' := (envAstTransform ((v, v') :: env)).expr.mapCondition cond
          some (.repeatWhile cond' v' step' optional)
        | .optional w cost? y n m =>
          let w' := trEnv.expr.mapPlayerExpr w
          match cost? with
          | some cs =>
            let cs' := trEnv.mapCostSpec cs
            match cs'.bindVar? with
            | some v =>
              let v' : VarId := ⟨depth⟩
              let env' := (v, v') :: env
              some (.optional w' (some { cs' with bindVar? := some v' })
                (normalizeBoundVarsAux fuel' (depth + 1) env' y)
                (normalizeBoundVarsAux fuel' depth env n) m)
            | none =>
              some (.optional w' (some cs')
                (normalizeBoundVarsAux fuel' depth env y)
                (normalizeBoundVarsAux fuel' depth env n) m)
          | none =>
            some (.optional w' none
              (normalizeBoundVarsAux fuel' depth env y)
              (normalizeBoundVarsAux fuel' depth env n) m)
        | .queueReflexiveTrigger ab =>
          some (.queueReflexiveTrigger { ab with
            pattern := trEnv.mapTriggerPattern ab.pattern
            interveningIf? := ab.interveningIf?.map trEnv.expr.mapCondition
            effect := {
              targets := trEnv.mapTargetSpec ab.effect.targets
              body := normalizeBoundVarsAux fuel' depth env ab.effect.body
            } })
        | _ => none
      onActivatedAbility? := fun ab =>
        some { ab with
          cost := trEnv.mapCostSpec ab.cost
          effect := {
            targets := trEnv.mapTargetSpec ab.effect.targets
            body := normalizeBoundVarsAux fuel' 0 [] ab.effect.body
          }
          condition? := ab.condition?.map trEnv.expr.mapCondition
          costReductions := ab.costReductions.map trEnv.mapActivationCostReduction
          tag? := ab.tag?.map trEnv.mapActivationMechanicTag }
      onTriggeredAbility? := fun ab =>
        let usesOuter := env.any fun (v, _) => instrMentionsVar v ab.effect.body
        some { ab with
          pattern := trEnv.mapTriggerPattern ab.pattern
          interveningIf? := ab.interveningIf?.map trEnv.expr.mapCondition
          effect := {
            targets := trEnv.mapTargetSpec ab.effect.targets
            body := if usesOuter then normalizeBoundVarsAux fuel' depth env ab.effect.body
                    else normalizeBoundVarsAux fuel' 0 [] ab.effect.body
          } }
    }
    tr.mapInstruction instr

private def instrNodeCountFold : AstFold Nat := {
  onInstruction := fun _ acc => acc + 1
}

/-- α-rename bound `VarId`s in `instr` canonically (`0, 1, ...` by nesting depth) so
speculative allocations dropped by `assembleBoundSteps` never leave non-zero gaps. -/
def normalizeBoundVars (instr : Instruction) : Instruction :=
  normalizeBoundVarsAux (instrNodeCountFold.foldInstruction 1 instr) 0 [] instr

end Mtg.Engine.Parser
