import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.SpellResolution
import Mtg.Engine.Card.Token

/-!
# Unified one-shot `Effect` & `Instruction` helpers (CR 605 / 608)

Smart constructors, CR 605.1a/b structural predicates (`couldAddMana`,
`movesToOrFromLibrary`), pure computed agent classifiers
(`Effect.classifyForAgent`, `Effect.classifyAbilityForAgent`), and canonical
`ToOracle` rendering for `Instruction` and `Effect`.
-/

namespace Mtg.Engine

namespace Instruction

/-! ### Canonical Smart Constructors -/

def ifThen (cond : Condition) (thenBranch : Instruction) : Instruction :=
  .ifCond cond thenBranch .noop

def may (who : PlayerExpr) (cost? : Option CostSpec) (onYes : Instruction) : Instruction :=
  .optional who cost? onYes .noop

def pump (who : ObjectExpr) (p t : ValueExpr) (dur : DurationExpr := .untilEndOfTurn) : Instruction :=
  .installEffect (.applyContinuous dur who (.modifyPT p t))

def pumpFixed (who : ObjectExpr) (p t : Int) (dur : DurationExpr := .untilEndOfTurn) : Instruction :=
  pump who (.const p) (.const t) dur

def grantKeywords (who : ObjectExpr) (ks : Array KeywordAbility)
    (dur : DurationExpr := .untilEndOfTurn) : Instruction :=
  .installEffect (.applyContinuous dur who (.grantKeywords ks))

def loseKeywords (who : ObjectExpr) (ks : Array KeywordAbility)
    (dur : DurationExpr := .untilEndOfTurn) : Instruction :=
  .installEffect (.applyContinuous dur who (.loseKeywords ks))

def loseAllAbilities (who : ObjectExpr) (dur : DurationExpr := .untilEndOfTurn) : Instruction :=
  .installEffect (.applyContinuous dur who .loseAllAbilities)

def setBasePT (who : ObjectExpr) (p t : ValueExpr)
    (dur : DurationExpr := .untilEndOfTurn) : Instruction :=
  .installEffect (.applyContinuous dur who (.setBasePT (some p) (some t)))

def cantBeBlocked (who : ObjectExpr) (dur : DurationExpr := .untilEndOfTurn) : Instruction :=
  .installEffect (.applyContinuous dur who (.applyRule (.combat (.cantBeBlocked .self))))

def destroy (who : ObjectExpr) (mods : MoveMods := {}) : Instruction :=
  .moveZone who .graveyard .destroy mods

def exile (who : ObjectExpr) (mods : MoveMods := {}) : Instruction :=
  .moveZone who .exile .exile mods

def bounce (who : ObjectExpr) (mods : MoveMods := {}) : Instruction :=
  .moveZone who (.hand .owner) .returnToHand mods

def sacrifice (who : ObjectExpr) (mods : MoveMods := {}) : Instruction :=
  .moveZone who .graveyard .sacrifice mods

def putCounters (who : ObjectExpr) (kind : CounterKind) (n : ValueExpr := .const 1) : Instruction :=
  .permanent (.modifyCounters (.put kind n) who)

def putPlusOne (who : ObjectExpr) (n : Nat := 1) : Instruction :=
  putCounters who .plusOnePlusOne (.const (Int.ofNat n))

def tap (who : ObjectExpr) : Instruction :=
  .permanent (.setTapped who true)

def untap (who : ObjectExpr) : Instruction :=
  .permanent (.setTapped who false)

def becomePrepared (who : ObjectExpr) : Instruction :=
  .permanent (.setDesignation who .prepared true)

def putOnLibrary (who : ObjectExpr) (pos : LibraryPosSpec) : Instruction :=
  .moveZone who (.library .owner pos) .put {}

def dealDamage (to : RecipientExpr) (amount : ValueExpr)
    (src : ObjectExpr := .this) (flags : DamageFlags := {}) : Instruction :=
  .damage (.deal src to amount flags)

def dealDamageFixed (to : RecipientExpr) (amount : Nat) (src : ObjectExpr := .this) : Instruction :=
  dealDamage to (.const (Int.ofNat amount)) src

def draw (n : ValueExpr := .const 1) (who : PlayerExpr := .you) : Instruction :=
  .player (.drawCards who n)

def drawFixed (n : Nat) (who : PlayerExpr := .you) : Instruction :=
  draw (.const (Int.ofNat n)) who

def discard (n : ValueExpr := .const 1) (who : PlayerExpr := .you)
    (atRandom : Bool := false) : Instruction :=
  .moveZone (.inZones (.handOf who) .anyObject) .graveyard .discard
    { choice? := some { chooser := .player who, count := .exact n, atRandom } }

def discardFixed (n : Nat) (who : PlayerExpr := .you) (atRandom : Bool := false) : Instruction :=
  discard (.const (Int.ofNat n)) who atRandom

def mill (n : ValueExpr := .const 1) (who : PlayerExpr := .you) : Instruction :=
  .moveZone (.topOfLibrary who n) .graveyard .mill {}

def scry (n : ValueExpr := .const 1) (who : PlayerExpr := .you) : Instruction :=
  .player (.scry who n)

def surveil (n : ValueExpr := .const 1) (who : PlayerExpr := .you) : Instruction :=
  .player (.surveil who n)

def gainLife (n : ValueExpr) (who : PlayerExpr := .you) : Instruction :=
  .life (.gain who n)

def gainLifeFixed (n : Nat) (who : PlayerExpr := .you) : Instruction :=
  gainLife (.const (Int.ofNat n)) who

def loseLife (n : ValueExpr) (who : PlayerExpr := .you) : Instruction :=
  .life (.lose who n)

def loseLifeFixed (n : Nat) (who : PlayerExpr := .you) : Instruction :=
  loseLife (.const (Int.ofNat n)) who

def createTokens (spec : TokenSpec) (n : ValueExpr := .const 1)
    (who : PlayerExpr := .you) (mods : EnterMods := {}) : Instruction :=
  .create (.tokens who n spec mods)

def createTokensFixed (spec : TokenSpec) (n : Nat)
    (who : PlayerExpr := .you) (tapped : Bool := false) : Instruction :=
  createTokens spec (.const (Int.ofNat n)) who { tapped }

def addMana (spec : ManaProductionSpec) (who : PlayerExpr := .you) : Instruction :=
  .player (.addMana who spec)

/-- Canonical compositional Recruit instruction: draw a card, then discard a card;
if the discarded card isn't a land card, create a 1/1 white Human Soldier creature token. -/
def recruit (who : PlayerExpr := .you) : Instruction :=
  .seq #[
    drawFixed 1 who,
    .bind ⟨0⟩ (discardFixed 1 who)
      (ifThen (.exists (.filter (.stepObjects ⟨0⟩) (.not (.hasType .land))))
        (createTokensFixed .humanSoldier 1 who))
  ]

/-- Play an additional land this turn (CR 305.2). -/
def extraLand (who : PlayerFilter := .you) (count : Nat := 1) : Instruction :=
  .installEffect (.applyRule .untilEndOfTurn (.player (.additionalLands who count)))

/-- Counter target spell (or stack objects `objs`). -/
def counter (objs : ObjectExpr := .target 0) (exileInstead : Bool := false)
    (ifPermanentMayCastFree : Bool := false) : Instruction :=
  .stack (.counterStack objs exileInstead ifPermanentMayCastFree)

/-- Empower planeswalker of `subtype` by `amount`. -/
def empower (subtype : CardSubtype := .jace) (amount : ValueExpr) : Instruction :=
  .player (.empowerPlaneswalker subtype amount)

/-- Empower Jace `n`. -/
def empowerJace (n : Nat) : Instruction :=
  empower .jace (.const (Int.ofNat n))

/-- Amass `subtype` `amount`. -/
def amass (amount : ValueExpr) (subtype : CardSubtype := .goblin)
    (who : PlayerExpr := .you) : Instruction :=
  .player (.amass who subtype amount)

/-! ### Structural Predicates (CR 605.1a / 605.1b / Modal / Mana Inspection) -/

/-- Top-level `ManaProductionSpec` when this instruction is a pure mana production. -/
def manaProduction? : Instruction → Option ManaProductionSpec
  | .player (.addMana _ mp) => some mp
  | _ => none

/-- Top-level `ModalSpec` when this instruction is a modal choice. -/
def modalSpec? : Instruction → Option ModalSpec
  | .chooseModes spec => some spec
  | _ => none

private def couldAddManaFold : AstFold Bool := {
  expr := { shortCircuit := id }
  onInstruction := fun instr acc =>
    acc || match instr with
      | .player (.addMana _ _) => true
      | _ => false
  skipInstructionChildren := fun
    | .create _ | .installEffect _ | .queueReflexiveTrigger _ => true
    | _ => false
}

/-- True when executing `i` could add mana to a player's mana pool (CR 605.1a / 605.1b). -/
def couldAddMana (i : Instruction) : Bool :=
  couldAddManaFold.foldInstruction false i

private def objReadsLibraryFold : ExprFold Bool := {
  shortCircuit := id
  skipObjectPred := fun _ => true
  skipZoneOwner := fun _ => true
  onObjectExpr := fun o acc =>
    acc || match o with
      | .topOfLibrary _ _ => true
      | .inZones zs _ => zs.zones.contains .library
      | _ => false
}

/-- True when `obj` references cards in a library. -/
private def objExprReadsLibrary (obj : ObjectExpr) : Bool :=
  objReadsLibraryFold.foldObjectExpr false obj

private def destIsLibrary : DestZoneSpec → Bool
  | .library .. => true
  | _ => false

/-- True when an `.inspectLibrary` instruction moves any card to or from a library
(CR 605.1a). Pure look/reveal/reorder operations (e.g. `.topCards` with `.none`
action and library-internal rest placement) return `false`. -/
private def inspectMovesLibrary (spec : InspectLibrarySpec) : Bool :=
  let fromOutside :=
    match spec.source with
    | .outsideTheGame _ _ => true
    | _ => false
  let actionMoves :=
    match spec.action with
    | .none => false
    | .takeMatching _ _ dest _ _ _
    | .moveAll dest _ _
    | .distributeEachOpponent dest _ =>
      if fromOutside then destIsLibrary dest else !destIsLibrary dest
    | .sequentialPicks picks =>
      picks.any fun (dest, _) => if fromOutside then destIsLibrary dest else !destIsLibrary dest
    | .splitIntoPiles _ _ _ d1 d2 =>
      if fromOutside then destIsLibrary d1 || destIsLibrary d2
      else !destIsLibrary d1 || !destIsLibrary d2
  let restMoves :=
    match spec.rest with
    | .hand | .graveyard | .exile => !fromOutside
    | .leaveInPlace | .topAnyOrder | .bottomRandom | .bottomAnyOrder | .shuffleIntoLibrary => false
  match spec.source with
  | .millCards _ _ => true
  | .revealUntil _ _ _ true => true
  | _ => actionMoves || restMoves

private def movesToOrFromLibraryFold : AstFold Bool := {
  expr := { shortCircuit := id }
  onInstruction := fun instr acc =>
    acc || match instr with
      | .moveZone objs dest _ _ => destIsLibrary dest || objExprReadsLibrary objs
      | .player (.drawCards _ (.const 0)) => false
      | .player (.drawCards _ _) => true
      | .player (.surveil _ _) => true
      | .player (.inspectLibrary spec) => inspectMovesLibrary spec
      | .player (.searchLibrary spec) =>
        spec.zones.zones.contains .library || destIsLibrary spec.dest ||
          spec.secondDest?.any (fun (d, _) => destIsLibrary d)
      | .player (.explore _) => true
      | .player (.connive _) => true
      | .player (.discover _ _) => true
      | .optional _ (some cost) _ _ _ => cost.movesToOrFromLibrary
      | .unlessPays _ cost _ => cost.movesToOrFromLibrary
      | _ => false
  skipInstructionChildren := fun
    | .create _ | .installEffect _ | .queueReflexiveTrigger _ => true
    | _ => false
}

/-- True when executing `i` includes instructions to move a card to or from a
library, which disqualifies an activated ability from being a mana ability under
the 25 September 2026 update to CR 605.1a. `.scry` and pure look/reveal library
inspections reorder cards within a library without moving cards to or from it
and return `false`. -/
def movesToOrFromLibrary (i : Instruction) : Bool :=
  movesToOrFromLibraryFold.foldInstruction false i

/-- True when `i` is a no-op (`.noop`, empty/all-noop combinators, or empty/all-noop modes). -/
partial def doesNothing : Instruction → Bool
  | .noop => true
  | .seq steps => steps.isEmpty || steps.all doesNothing
  | .bind _ step cont => doesNothing step && doesNothing cont
  | .ifCond _ t f => doesNothing t && doesNothing f
  | .optional _ cost? y n _ => cost?.isNone && doesNothing y && doesNothing n
  | .unlessPays _ _ u => doesNothing u
  | .forEach _ _ body => doesNothing body
  | .repeatWhile _ _ step => doesNothing step
  | .councilsDilemma _ _ _ onA onB => doesNothing onA && doesNothing onB
  | .chooseModes spec => spec.modes.isEmpty || spec.modes.all (fun m => doesNothing m.body)
  | _ => false

end Instruction

/-! ### Unified `Effect` Operations & Pure Agent Classification -/

namespace Effect

/-- Whom this effect may target (CR 115.1 / 601.2c). -/
def targetSpec (e : Effect) : TargetSpec :=
  e.targets

/-- Effective targeting specification (CR 115.1c / 601.2c). -/
def effectiveTargetSpec (e : Effect) : TargetSpec :=
  e.targets

/-- How many targets must be announced (CR 601.2c). -/
def targetCount (e : Effect) : Nat :=
  e.targets.targetCount

/-- True when announcing this effect requires choosing a target. -/
def requiresTarget (e : Effect) : Bool :=
  !e.targets.isEmpty

mutual

/-- True when `e` declares its own target slots (directly or via any nested modal branch),
so target-slot indices inside `e` belong to `e` rather than an enclosing ability. -/
partial def hasOwnTargets (e : Effect) : Bool :=
  !e.targets.slots.isEmpty || instrHasModalTargets e.body

private partial def instrHasModalTargets : Instruction → Bool
  | .chooseModes spec => spec.modes.any hasOwnTargets
  | .seq steps => steps.any instrHasModalTargets
  | .bind _ step cont => instrHasModalTargets step || instrHasModalTargets cont
  | .ifCond _ t f => instrHasModalTargets t || instrHasModalTargets f
  | .optional _ _ y n _ => instrHasModalTargets y || instrHasModalTargets n
  | .unlessPays _ _ u => instrHasModalTargets u
  | .forEach _ _ body => instrHasModalTargets body
  | .repeatWhile _ _ step => instrHasModalTargets step
  | .councilsDilemma _ _ _ onA onB => instrHasModalTargets onA || instrHasModalTargets onB
  | _ => false

end

/-- True when every target slot allows choosing zero targets (CR 115.1c). -/
def allowsZeroTargets (e : Effect) : Bool :=
  e.targets.allowsZero

/-- Upper bound on announced targets across all slots. -/
def maxTargetCount (e : Effect) : Nat :=
  e.targets.maxTargetCount

/-- Divided-damage `(amount, maxTargets)` carried on `e.targets`, if any (CR 601.2d). -/
def dividedDamage? (e : Effect) : Option (Nat × Nat) :=
  e.targets.dividedDamage?

/-- Top-level `ManaProductionSpec` carried in `e.body`, if any. -/
def manaProduction? (e : Effect) : Option ManaProductionSpec :=
  e.body.manaProduction?

/-- Top-level `ModalSpec` carried in `e.body`, if any. -/
def modalSpec? (e : Effect) : Option ModalSpec :=
  e.body.modalSpec?

/-- True when resolving `e` could add mana to a player's mana pool (CR 605.1a/b). -/
def couldAddMana (e : Effect) : Bool :=
  e.body.couldAddMana

/-- True when resolving `e` moves a card to or from a library (CR 605.1a, 6 Nov 2026). -/
def movesToOrFromLibrary (e : Effect) : Bool :=
  e.body.movesToOrFromLibrary

/-- True when resolving `e` as a spell would do nothing. -/
def doesNothingAsSpell (e : Effect) : Bool :=
  e.body.doesNothing

/-- True when resolving `e` as an activated ability would do nothing. -/
def doesNothingAsActivated (e : Effect) : Bool :=
  e.body.doesNothing

/-- True when resolving `e` as a triggered ability would do nothing. -/
def doesNothingAsTrigger (e : Effect) : Bool :=
  e.body.doesNothing

private partial def isNonNegValue : ValueExpr → Bool
  | .const n => n >= 0
  | .binary .sub _ _ => false
  | .binary _ a b => isNonNegValue a && isNonNegValue b
  | _ => true

private partial def isPosOrDynamicValue : ValueExpr → Bool
  | .const n => n > 0
  | .binary .sub _ _ => false
  | .binary .add a b | .binary .max a b =>
    (isPosOrDynamicValue a && isNonNegValue b) || (isNonNegValue a && isPosOrDynamicValue b)
  | .binary _ a b => isPosOrDynamicValue a && isPosOrDynamicValue b
  | _ => true

private def isBeneficialCounterKind : CounterKind → Bool
  | .plusOnePlusOne | .loyalty | .shield | .charge | .hope | .hone
  | .trample | .indestructible | .lifelink | .haste | .vigilance
  | .flying | .menace | .reach | .deathtouch | .firstStrike
  | .doubleStrike | .exalted | .hexproof | .promotion => true
  | _ => false

private partial def modIsHarmful : ContinuousModification → Bool
  | .modifyPT p t => !isNonNegValue p || !isNonNegValue t
  | .loseKeywords _ | .loseAllAbilities | .gainControl _ | .exchangeControl _ | .setBasePT _ _ => true
  | .applyRule r =>
    r.flatten.any fun
      | .combat (.cantBeBlocked _) | .combat (.attackDespiteDefender _) => false
      | _ => true
  | .all mods => mods.any modIsHarmful
  | _ => false

private partial def modIsBeneficial : ContinuousModification → Bool
  | .modifyPT p t => isNonNegValue p && isNonNegValue t && (isPosOrDynamicValue p || isPosOrDynamicValue t)
  | .grantKeywords _ | .grantActivated _ | .grantTriggered _ => true
  | .applyRule r =>
    !r.flatten.isEmpty && r.flatten.all fun
      | .combat (.cantBeBlocked _) | .combat (.attackDespiteDefender _) => true
      | _ => false
  | .all mods => mods.any modIsBeneficial && !mods.any modIsHarmful
  | _ => false

private def mentionsTarget0Fold : AstFold Bool := {
  expr := {
    shortCircuit := id
    onObjectExpr := fun o acc => acc || o == .target 0
    onPlayerExpr := fun p acc => acc || p == .target 0
    onObjectRef := fun r acc => acc || r == .target 0
  }
  onRecipientExpr := fun r acc => acc || r == .targetSlot 0
  skipActivated := fun _ => true
  skipTriggered := fun _ => true
  skipDelayed := fun _ => true
}

private def instrMentionsTarget0 (i : Instruction) : Bool :=
  mentionsTarget0Fold.foldInstruction false i

private partial def beneficialHint : Instruction → Option TargetPreference
  | .installEffect (.applyContinuous _ (.target 0) mod) =>
    if modIsBeneficial mod then some .own else none
  | .permanent (.setTapped (.target 0) false _) => some .own
  | .permanent (.modifyCounters (.put k _) (.target 0) _)
  | .permanent (.modifyCounters (.distribute k _) (.target 0) _) =>
    if isBeneficialCounterKind k then some .own else none
  | .player (.drawCards (.target 0) _) => some .selfPlayer
  | .life (.gain (.target 0) _) => some .selfPlayer
  | .bind _ step cont =>
    match beneficialHint step with
    | some p => some p
    | none => if instrMentionsTarget0 step then none else beneficialHint cont
  | .seq steps =>
    Id.run do
      for s in steps do
        match beneficialHint s with
        | some p => return some p
        | none =>
          if instrMentionsTarget0 s then return none
      return none
  | _ => none

/-- Pure structural targeting preference computed from `(e.targets, e.body)` for the
demonstration agent. -/
def targetPreference (e : Effect) : TargetPreference :=
  let spec := e.targets
  if spec.isEmpty then .own
  else (beneficialHint e.body).getD spec.defaultPreference

/-- Helper: true when `spec` is a single slot targeting a creature with power ≥ N. -/
private def isCreaturePowerAtLeastSpec (spec : TargetSpec) : Bool :=
  match spec.slots.toList with
  | [{ domain := .object zs (.all #[.hasType .creature, .stat .power .ge _]), count := .exact 1, .. }] =>
    zs == .battlefield
  | _ => false

/-- Pure structural default-mode hint for modal spells. Prefers targeted removal modes
such as destroy-flying, destroy-big-creature, destroy-and-lose-life, or
negative-P/T-and-exile. -/
def isPreferredDefaultMode (e : Effect) : Bool :=
  match e.body with
  | .moveZone (.target 0) .graveyard .destroy _ =>
    e.targets == .creatureWithFlying || isCreaturePowerAtLeastSpec e.targets
  | .seq #[.moveZone (.target 0) .graveyard .destroy _, .life (.lose (.controllerOf (.target 0)) _)] =>
    true
  | .seq #[.installEffect (.applyContinuous _ (.target 0) (.modifyPT (.const p) (.const t))),
           .installEffect (.applyReplacement _ (.exileInsteadOfDying _ _))] =>
    p < 0 || t < 0
  | _ => false

/-- Helper: true when `TargetSpec`'s primary target requires flying. -/
private def targetsFlyingCreature (spec : TargetSpec) : Bool :=
  spec == .creatureWithFlying ||
    match spec.slots.toList with
    | slot :: _ =>
      match slot.domain with
      | .object _ (.all ps) => ps.contains (.hasKeyword (.simple .flying))
      | _ => false
    | [] => false

/-- Helper: true when `TargetSpec` primarily targets artifacts, enchantments, or lands
(not creatures). -/
private def targetsArtifactOrLand (spec : TargetSpec) : Bool :=
  spec == .artifact || spec == .artifactOrLand || spec == .artifactOrEnchantment ||
    spec == .artifactToken || spec == .noncreatureArtifact ||
    spec == .noncreatureArtifactOrEnchantment || spec == .colorlessNonland ||
    spec == .nonland ||
    match spec.slots.toList with
    | slot :: _ =>
      match slot.domain with
      | .object _ (.hasType .artifact) => true
      | .object _ (.hasType .land) => true
      | .object _ (.hasType .enchantment) => true
      | .object _ (.all ps) =>
        (ps.contains (.hasType .artifact) || ps.contains (.hasType .enchantment) ||
         ps.contains (.hasType .land)) && !ps.contains (.hasType .creature)
      | _ => false
    | [] => false

/-- Helper: true when `TargetSpec` targets a player or any target (including players). -/
private def targetsPlayerOrAny (spec : TargetSpec) : Bool :=
  spec == .anyTarget || spec == .opponent || spec == .player ||
    match spec.slots.toList with
    | slot :: _ =>
      match slot.domain with
      | .anyTarget _ | .player _ => true
      | _ => false
    | [] => false

/-- Pure structural classification of a spell `Effect` for the demonstration agent. -/
partial def classifyForAgent (e : Effect) : SpellCastKind :=
  classifyInstr e.targets e.body
where
  classifyInstr (spec : TargetSpec) : Instruction → SpellCastKind
    | .chooseModes m =>
      match m.modes[0]? with
      | some first => classifyForAgent first
      | none => .extraLand
    | .seq steps =>
      -- Inspect flat steps in priority order so counter/fight/destroy/damage/pump/draw
      -- classify accurately even when followed by scry/surveil/gainLife/exile-if-dies.
      let flat := steps.foldl (fun acc s => acc ++ s.flatten) #[]
      if flat.any (fun | .stack (.counterStack ..) | .unlessPays _ _ (.stack (.counterStack ..)) => true | _ => false) then
        .counter
      else if flat.any (fun | .damage (.fight ..) => true | _ => false) then
        .fight
      else if flat.any (fun | .damage (.deal (.target 0) (.targetSlot 1) ..) => true | _ => false) then
        .fight
      else
        match flat[0]? with
        | some s0 =>
          let k0 := classifyInstr spec s0
          if k0 != .extraLand then k0
          else
            match flat[1]? with
            | some s1 => classifyInstr spec s1
            | none => .extraLand
        | none => .extraLand
    | .bind _ step cont =>
      let ks := classifyInstr spec step
      if ks != .extraLand then ks else classifyInstr spec cont
    | .ifCond _ t f =>
      let kt := classifyInstr spec t
      if kt != .extraLand then kt else classifyInstr spec f
    | .optional _ _ y n _ =>
      let ky := classifyInstr spec y
      if ky != .extraLand then ky else classifyInstr spec n
    | .unlessPays _ _ u => classifyInstr spec u
    | .stack (.counterStack ..) => .counter
    | .stack (.copyStackObject ..) => .creatureDamage
    | .damage (.fight ..) => .fight
    | .damage (.deal (.target 0) (.targetSlot 1) ..) => .fight
    | .damage (.deal _ to _ _) =>
      match to with
      | .targetSlot _ =>
        if targetsFlyingCreature spec then .destroyFlying
        else if targetsPlayerOrAny spec then .burn
        else .creatureDamage
      | .players _ => .burn
      | .objects _ | .both _ _ | .allTargets => .creatureDamage
    | .life (.lose (.matching .opponent _) _) => .burn
    | .moveZone objs dest verb _ =>
      match verb, dest with
      | .destroy, .graveyard =>
        if targetsFlyingCreature spec then .destroyFlying
        else if targetsArtifactOrLand spec then .destroyArtifactOrLand
        else .destroyCreature
      | .exile, .exile =>
        match objs with
        | .topOfLibrary _ _ | .inZones { zones := #[.hand], .. } _
        | .inZones { zones := #[.graveyard], .. } _ => .draw
        | _ =>
          if targetsArtifactOrLand spec then .destroyArtifactOrLand
          else .destroyCreature
      | .returnToHand, .hand .owner =>
        match objs with
        | .target _ | .allTargets =>
          let targetsCreature :=
            spec == .creature || spec == .oppCreature ||
              (match spec.slots.toList with
               | slot :: _ =>
                 match slot.domain with
                 | .object .battlefield (.all ps) => ps.contains (.hasType .creature)
                 | _ => false
               | [] => false)
          if targetsCreature then .destroyCreature else .counter
        | _ => .counter
      | .returnToHand, .hand .controller => .draw
      | .put, .battlefield _ => .draw
      | .put, .library _ _ _ => .counter
      | .sacrifice, .graveyard => .destroyCreature
      | .mill, .graveyard => .draw
      | _, _ => .extraLand
    | .installEffect (.applyContinuous _ aff mod) =>
      match mod with
      | .modifyPT _ _ =>
        match aff with
        | .inZones _ _ => .massPump
        | _ => .pump
      | .setBasePT _ _ =>
        if spec == .creature then .creatureDamage else .pump
      | .grantKeywords _ | .loseKeywords _ | .all _ => .pump
      | .gainControl _ => if spec == .creature then .pump else .counter
      | .exchangeControl _ => .counter
      | .applyRule (.combat (.cantBeBlocked _)) => .pump
      | _ => .extraLand
    | .installEffect (.applyRule _ (.player (.additionalLands _ _))) => .extraLand
    | .installEffect (.applyReplacement _ (.exileInsteadOfDying _ _)) => .creatureDamage
    | .permanent (.modifyCounters (.put .plusOnePlusOne _) _ _) => .pump
    | .permanent (.setTapped _ true _) => .pump
    | .permanent (.phaseOut _ _) => .counter
    | .player (.drawCards _ _) | .player (.scry _ _) | .player (.surveil _ _)
    | .player (.inspectLibrary _) | .player (.searchLibrary _)
    | .player (.addMana _ _) => .draw
    | .player (.amass _ _ _) => .pump
    | .player (.choose _ .creatureType) => .destroyCreature
    | _ => .extraLand

/-- Pure structural classification of an activated-ability mode for the demonstration
agent (`SpellTargets.defaultAbilityMode`). -/
partial def classifyAbilityForAgent (e : Effect) : AbilityCastKind :=
  classifyInstr e.targets e.body
where
  classifyInstr (spec : TargetSpec) : Instruction → AbilityCastKind
    | .damage (.deal _ _ _ _) => .creatureDamage
    | .moveZone (.target 0) .graveyard .destroy _ =>
      if spec == .colorlessNonland || spec == .artifactOrEnchantment ||
          spec == .permanent || spec == .noncreatureArtifactOrEnchantment then
        .destroyColorless
      else .other
    | .seq steps =>
      match steps[0]? with
      | some s0 => classifyInstr spec s0
      | none => .other
    | _ => .other

/-- Demonstration-agent category for a spell mode (computed purely). -/
def castKind (e : Effect) : SpellCastKind :=
  e.classifyForAgent

/-- Demonstration-agent category for an activated-ability mode (computed purely). -/
def abilityKind (e : Effect) : AbilityCastKind :=
  e.classifyAbilityForAgent


instance : HasTargeting Effect where
  targetSpec e := e.targets

/-! ### Core Generic Effect Constructors (Card / Game / Catalog) -/

/-- Build a spell-shaped `Effect` from targeting and unified `Instruction` body. -/
def mkSpell (targets : TargetSpec) (body : Instruction) : Effect :=
  { targets, body }

/-- Build an activated-ability `Effect` from targeting and unified `Instruction` body. -/
def mkAbility (targets : TargetSpec) (body : Instruction) : Effect :=
  { targets, body }

private def costPaidObjectsFold : AstFold Bool := {
  expr := {
    shortCircuit := id
    onObjectExpr := fun o acc => acc || match o with | .costPaidObjects => true | _ => false
  }
}

/-- True when `i` references `.costPaidObjects` anywhere inside its expressions. -/
def usesCostPaidObjects (i : Instruction) : Bool :=
  costPaidObjectsFold.foldInstruction false i

def dealDamage (amount : Nat) : Effect :=
  mkSpell .anyTarget (Instruction.dealDamageFixed (.targetSlot 0) amount)

def pump (power toughness : Int) : Effect :=
  mkSpell .creature (Instruction.pumpFixed (.target 0) power toughness)

def draw (n : Nat) : Effect :=
  mkSpell .none (Instruction.drawFixed n)

def gainLife (n : Nat) : Effect :=
  mkAbility .none (Instruction.gainLifeFixed n)

def abilityDraw (n : Nat) : Effect :=
  mkAbility .none (Instruction.drawFixed n)

def searchBasicLandTapped : Effect :=
  mkAbility .none
    (.player (.searchLibrary {
      zones := .libraryOf .you
      filter := .all #[.hasSupertype .basic, .hasType .land]
      count := .upTo (.const 1)
      dest := .battlefield .controller
      mods := { tapped := true }
      reveal := false
      shuffle := true
    }))

def searchLandTypeFilter (landType : String) : ObjectPred :=
  if landType == "Basic land" || landType == "basic land" then
    .all #[.hasSupertype .basic, .hasType .land]
  else
    match Supertype.ofOracle? landType with
    | some sup => .hasSupertype sup
    | none =>
      match CardType.ofOracle? landType with
      | some ty => .hasType ty
      | none => .hasSubtype (.literal (CardSubtype.ofOracleD landType))

def searchLandTypeToHand (landType : String) : Effect :=
  mkAbility .none
    (.player (.searchLibrary {
      zones := .libraryOf .you
      filter := searchLandTypeFilter landType
      count := .upTo (.const 1)
      dest := .hand .controller
      reveal := true
      shuffle := true
    }))

def attachToTargetCreatureYouControl : Effect :=
  mkAbility .creatureYouControl (.permanent (.attach .this (.target 0)))

def equipEffect (subtype : Option CardSubtype := none) (worthy : Bool := false) : Effect :=
  let spec : TargetSpec :=
    if worthy then .worthyCreatureYouControl
    else match subtype with
      | some s => .creatureYouControlSubtype s
      | none => .creatureYouControl
  mkAbility spec (.permanent (.attach .this (.target 0)))

def targetCantBeBlockedThisTurn : Effect :=
  mkAbility .creature (Instruction.cantBeBlocked (.target 0))

def plusOneX : Effect :=
  mkAbility .none (Instruction.putCounters .this .plusOnePlusOne .chosenX)

def triggerCreateTokens (kind : TokenSpec) (n : Nat) (tapped : Bool := false) : Effect :=
  { body := Instruction.createTokensFixed kind n .you tapped }

def triggerGainLife (n : Nat) : Effect :=
  { body := Instruction.gainLifeFixed n }

def triggerCascade : Effect :=
  let cheaperNonland : ObjectPred :=
    .all #[.not (.hasType .land), .stat .manaValue .lt (.objectStat .manaValue .this)]
  { body := .bind ⟨0⟩ (.player (.inspectLibrary {
        source := .revealUntil .you cheaperNonland (.const 1) (exileWhileRevealing := true)
        action := .none
        rest := .leaveInPlace
      }))
      (.seq #[
        .stack (.mayCastOrPlay (.filter (.stepObjects ⟨0⟩) cheaperNonland) {
          freeCast := true, landsAllowed := false, castNow := true
          maxTotalManaValue? := some (.binary .sub (.objectStat .manaValue .this) (.const 1))
        }),
        .moveZone (.stepObjects ⟨0⟩) (.library .owner .bottomRandom) .put
      ]) }

end Effect

end Mtg.Engine
