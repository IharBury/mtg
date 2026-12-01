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

/-- True when executing `i` could add mana to a player's mana pool (CR 605.1a / 605.1b). -/
partial def couldAddMana : Instruction → Bool
  | .player (.addMana _ _) => true
  | .seq steps => steps.any couldAddMana
  | .bind _ s c => couldAddMana s || couldAddMana c
  | .ifCond _ t e => couldAddMana t || couldAddMana e
  | .optional _ _ y n _ => couldAddMana y || couldAddMana n
  | .unlessPays _ _ u => couldAddMana u
  | .chooseModes spec => spec.modes.any fun m => couldAddMana m.body
  | .forEach _ _ b => couldAddMana b
  | .queueReflexiveTrigger ab => couldAddMana ab.effect.body
  | _ => false

/-- True when `obj` references cards in a library. -/
private partial def objExprReadsLibrary : ObjectExpr → Bool
  | .topOfLibrary _ _ => true
  | .inZones zs _ => zs.zones.contains .library
  | .extremum _ _ a | .filter a _ => objExprReadsLibrary a
  | .union xs => xs.any objExprReadsLibrary
  | .diff a b => objExprReadsLibrary a || objExprReadsLibrary b
  | _ => false

/-- True when executing `i` includes instructions to move a card to or from a
library, which disqualifies an activated ability from being a mana ability under
the 25 September 2026 update to CR 605.1a. `.scry` reorders cards within a library
without moving cards to or from it and returns `false`. -/
partial def movesToOrFromLibrary : Instruction → Bool
  | .moveZone objs dest _ _ =>
    let toLib := match dest with | .library .. => true | _ => false
    toLib || objExprReadsLibrary objs
  | .player (.drawCards _ (.const 0)) => false
  | .player (.drawCards _ _) => true
  | .player (.surveil _ _) => true
  | .player (.inspectLibrary spec) =>
    match spec.source with
    | .outsideTheGame _ _ => false
    | _ => true
  | .player (.searchLibrary spec) => spec.zones.zones.contains .library
  | .player (.explore _) => true
  | .player (.connive _) => true
  | .player (.discover _ _) => true
  | .seq steps => steps.any movesToOrFromLibrary
  | .bind _ s c => movesToOrFromLibrary s || movesToOrFromLibrary c
  | .ifCond _ t e => movesToOrFromLibrary t || movesToOrFromLibrary e
  | .optional _ _ y n _ => movesToOrFromLibrary y || movesToOrFromLibrary n
  | .unlessPays _ _ u => movesToOrFromLibrary u
  | .chooseModes spec => spec.modes.any fun m => movesToOrFromLibrary m.body
  | .forEach _ _ b => movesToOrFromLibrary b
  | .queueReflexiveTrigger ab => movesToOrFromLibrary ab.effect.body
  | _ => false

/-- True when `i` is a bare no-op (`.noop`, empty `.seq`, or empty `.chooseModes`). -/
partial def doesNothing : Instruction → Bool
  | .noop => true
  | .seq steps => steps.isEmpty || steps.all doesNothing
  | .chooseModes spec => spec.modes.isEmpty
  | _ => false

private def objMentionsTarget (o : ObjectExpr) : Bool :=
  (ValueExpr.count o).mentionsTarget

private def playerMentionsTarget (p : PlayerExpr) : Bool :=
  (ValueExpr.playerMetric .one p).mentionsTarget

/-- True when any branch of `i` directly references a target slot. -/
partial def mentionsTarget : Instruction → Bool
  | .moveZone objs dest _ _ =>
    objMentionsTarget objs ||
      (match dest with
       | .battlefield (.player p) | .hand (.player p) | .library (.player p) _ _ => playerMentionsTarget p
       | _ => false)
  | .damage (.deal _ (.targetSlot _) _ _) | .damage (.deal _ .allTargets _ _) => true
  | .damage (.deal src (.objects o) _ _) => objMentionsTarget src || objMentionsTarget o
  | .damage (.deal src (.players p) _ _) => objMentionsTarget src || playerMentionsTarget p
  | .damage (.deal src (.both o p) _ _) =>
    objMentionsTarget src || objMentionsTarget o || playerMentionsTarget p
  | .damage (.fight a b _) => objMentionsTarget a || objMentionsTarget b
  | .permanent (.setTapped o _ _) | .permanent (.modifyCounters _ o _)
  | .permanent (.transform o) | .permanent (.turnFaceUp o)
  | .permanent (.phaseOut o _) | .permanent (.setDesignation o _ _)
  | .permanent (.assimilate o _ _) | .permanent (.reselectAttackTarget o _)
  | .permanent (.shareKeywords _ o _ _) => objMentionsTarget o
  | .permanent (.attach a b _) => objMentionsTarget a || objMentionsTarget b
  | .life (.gain w _) | .life (.lose w _) | .life (.set w _) => playerMentionsTarget w
  | .stack (.counterStack o _ _) | .stack (.copyStackObject o _ _)
  | .stack (.chooseNewTargets o _) | .stack (.mayCastOrPlay o _) =>
    objMentionsTarget o
  | .installEffect (.applyContinuous _ aff _) => objMentionsTarget aff
  | .seq steps => steps.any mentionsTarget
  | .bind _ s c => mentionsTarget s || mentionsTarget c
  | .ifCond c t e => c.mentionsTarget || mentionsTarget t || mentionsTarget e
  | .optional w _ y n _ => playerMentionsTarget w || mentionsTarget y || mentionsTarget n
  | .unlessPays p _ u => playerMentionsTarget p || mentionsTarget u
  | .chooseModes spec => spec.modes.any fun m => !m.targets.isEmpty || mentionsTarget m.body
  | .forEach _ _ b => mentionsTarget b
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

private partial def beneficialHint : Instruction → Option TargetPreference
  | .installEffect (.applyContinuous _ (.target 0) mod) =>
    match mod with
    | .modifyPT (.const p) (.const t) =>
      if p >= 0 && t >= 0 && (p > 0 || t > 0) then some .own else none
    | .grantKeywords _ => some .own
    | .applyRule (.combat (.cantBeBlocked _)) => some .own
    | _ => none
  | .permanent (.modifyCounters (.put .plusOnePlusOne _) (.target 0) _) => some .own
  | .player (.drawCards (.target 0) _) => some .selfPlayer
  | .life (.gain (.target 0) _) => some .selfPlayer
  | .seq steps =>
    match steps[0]? with
    | some s0 => beneficialHint s0
    | none => none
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
      | .object _ (.all ps) => ps.contains (.hasKeyword .flying)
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

/-- True when `i` references `.costPaidObjects` anywhere inside its expressions. -/
def usesCostPaidObjects (i : Instruction) : Bool :=
  instrHasCostPaid i
where
  objHasCostPaid : ObjectExpr → Bool
    | .costPaidObjects => true
    | .filter o _ | .targetsOf o | .linkedExile o | .linkedObjects o | .extremum _ _ o => objHasCostPaid o
    | .union xs => xs.attach.any fun ⟨x, _⟩ => objHasCostPaid x
    | .diff a b => objHasCostPaid a || objHasCostPaid b
    | _ => false
  valHasCostPaid : ValueExpr → Bool
    | .objectStat _ o | .counterCount _ o | .manaSpent o _ | .castCount _ o | .colorCountAmong o | .aggregate _ _ o =>
      objHasCostPaid o
    | .binary _ a b => valHasCostPaid a || valHasCostPaid b
    | _ => false
  instrHasCostPaid : Instruction → Bool
    | .player (.drawCards _ v) | .player (.scry _ v) | .player (.surveil _ v) => valHasCostPaid v
    | .life (.gain _ v) | .life (.lose _ v) | .life (.set _ v) => valHasCostPaid v
    | .damage (.deal s _ v _) => objHasCostPaid s || valHasCostPaid v
    | .moveZone o _ _ _ => objHasCostPaid o
    | .seq xs => xs.attach.any fun ⟨x, _⟩ => instrHasCostPaid x
    | .bind _ a b => instrHasCostPaid a || instrHasCostPaid b
    | .ifCond _ a b | .optional _ _ a b _ => instrHasCostPaid a || instrHasCostPaid b
    | .forEach _ _ b => instrHasCostPaid b
    | _ => false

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
