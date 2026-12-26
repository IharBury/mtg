import Mtg.Engine.Rng
import Mtg.Engine.Rules
import Mtg.Engine.Game.Status
import Mtg.Engine.Game.Object
import Mtg.Engine.Game.Stack
import Mtg.Engine.Game.Pending
import Mtg.Engine.Game.Player
import Mtg.Engine.Game.State
import Mtg.Engine.Game.Layers.Base
import Mtg.Engine.Game.Layers.EvalExpr
import Mtg.Engine.Game.Layers.Full
import Mtg.Engine.Game.EtbReplacements
import Mtg.Engine.Game.TriggerMatch
import Mtg.Engine.Game.Core
import Mtg.Engine.Game.Expiry.Core
import Mtg.Engine.Game.Attachments
import Mtg.Engine.Game.Allocation
import Mtg.Engine.Game.EvalExpr
import Mtg.Engine.Game.Movement
import Mtg.Engine.Game.Expiry
import Mtg.Engine.Game.Designations
import Mtg.Engine.Game.Phasing
import Mtg.Engine.Game.Tokens
import Mtg.Engine.Game.CombatAssignment
import Mtg.Engine.Game.Library
import Mtg.Engine.Game.ProposalReversal
import Mtg.Engine.Game.Timing
import Mtg.Engine.Game.Targeting
import Mtg.Engine.Game.Triggers
import Mtg.Engine.Game.Entering
import Mtg.Engine.Game.ActivationCosts.Reservations
import Mtg.Engine.Game.ManaAbilities.PlainTap
import Mtg.Engine.Game.LandsAndMana
import Mtg.Engine.Game.SpellTargets
import Mtg.Engine.Game.Costs
import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.Casting.Completion
import Mtg.Engine.Game.ManaSolver
import Mtg.Engine.Game.Choices
import Mtg.Engine.Game.SacrificeDiscard
import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.Pumps
import Mtg.Engine.Game.LibrarySearch
import Mtg.Engine.Game.ResolutionHelpers
import Mtg.Engine.Game.ResolutionEffects
import Mtg.Engine.Game.ModeledTriggers
import Mtg.Engine.Game.CastExtras
import Mtg.Engine.Game.Interpreter
import Mtg.Engine.Game.TriggeredAbilities
import Mtg.Engine.Game.SpellResolution
import Mtg.Engine.Game.Combat
import Mtg.Engine.Game.Turns
import Mtg.Engine.Game.Mulligans
import Mtg.Engine.Game.ProposalResume
import Mtg.Engine.Game.Leaving
import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.Concede
import Mtg.Engine.Game.Continuations
import Mtg.Engine.Game.Trampoline
import Mtg.Engine.Game.Decisions
import Mtg.Engine.Game.CastSpell
import Mtg.Engine.Game.Activation
import Mtg.Engine.Game.PriorityActions
import Mtg.Engine.Game.ResolutionChoices
import Mtg.Engine.Game.Actions
import Mtg.Engine.Game.Start

/-!
# Game state and rules engine

Encodes starting a game (CR 103), including the London mulligan (CR 103.5,
including the free first mulligan in multiplayer and Brawl, CR 103.5c),
ending a game (CR 104), a player leaving a multiplayer game (CR 800.4),
priority (CR 117), playing lands (CR 116.2a / 305),
including additional land plays this turn (CR 305.2b),
casting the spells we model (CR 601), including choosing modes of modal spells
and abilities (CR 601.2b / 700.2), announcing a value for `{X}`
(CR 107.3a / 601.2b), announcing additional or alternative costs
(CR 601.2b) before targets (CR 601.2c), dividing
damage among those targets (CR 601.2d), then determining and paying costs
including sacrificing an artifact or creature (CR 601.2f / 601.2h) or paying life (CR 118.3b / 119.4),
drawing cards and losing life (CR 121 / 119.3),
and activating mana abilities while
paying (CR 601.2g), activating non-mana abilities of permanents, cards in hand
(typecycling, CR 702.29), and graveyard cards (CR 602),
including destroying permanents (CR 701.8), equip (CR 702.6), and lasting
type-changing animations (CR 205.1a / 611.2a), static abilities that grant
trample, pump other creatures of listed types, pump an enchanted or equipped
creature, set power and toughness
equal to lands you control in all zones (CR 604.3 / 208.2a), restrict blocking unless you control certain
creature types (CR 604 / 208.2a / 613.3 / 509.1b), or prevent blocking except by
two or more (menace, CR 702.111) or N or more creatures, until-end-of-turn
effects that prevent creatures without flying from blocking, can't-be-blocked
if power is N or less, and can't-be-blocked
(CR 509.1b / 611.2a), until-end-of-turn
layer-7b base P/T setting (CR 613.4b), Aura spells (CR 303.4),
Equipment (CR 301.5), flash (CR 702.8), hexproof (CR 702.11),
indestructible (CR 702.12), deathtouch (CR 702.2 / 704.5h), lifelink (CR 702.15),
menace (CR 702.111), scry (CR 701.22),
discard (CR 701.9), destroy (CR 701.8), including a target artifact or land or
creature (and its controller losing life), mass until-end-of-turn P/T changes,
drawing and losing life, +1/+1 counters (CR 122), until-end-of-turn
keyword grants and losses, replacement effects that exile a creature instead of
dying this turn (CR 614.1 / 614.6 / 700.4), attack triggers (CR 508.3a / 603), including scrying, copying this
creature's P/T onto another creature you control, giving another creature
+2/+0 and trample, or gaining life while you control a creature with power 4
or greater (Ferocious), becomes-blocked triggers
(CR 509.3c / 603), enters triggers (CR 603.6a), including searching the library
for a Forest card (CR 701.23 / 305.7), drawing, scrying, optional
discard-to-draw, damage divided as you choose when a creature enters or
attacks (CR 601.2d), returning an Elf card from your graveyard to gain
life equal to its power (CR 119.3), each player sacrificing a creature,
a target opponent sacrificing a creature of their choice, each opponent discarding a card,
and exiling a card from an opponent's graveyard while opponents lose life,
another-Elf-enters pumps
(CR 603.6a), landfall triggers that put +1/+1 counters or pump the source
until end of turn (CR 603.6a / 603.3d / 601.2c),
triggered abilities waiting until a player would receive priority and
going on the stack in APNAP order (CR 603.3 / 603.3b),
dies triggers that deal damage equal to last-known power (CR 700.4 / 113.7a)
or give an opposing creature -1 / -1, and “whenever one or more other creatures die”
scry triggers,
cast triggers that deal damage to each opponent when you cast an instant or
sorcery (CR 601.2i / 603.3), attack-with-Elves scry triggers and scry pumps
for each card looked at (CR 508.3c / 701.22 / 603),
vigilance (CR 702.20), `{T}: Add` mana equal to power of any color with an
Elf-only spending restriction (CR 106.6 / 605),
activated pumps that last until end of turn (including paying life),
activated abilities that
put +1/+1 counters on the source, making a target creature unblockable
until end of turn (CR 602 / 611.2a / 122 / 509.1b / 118.3b), and graveyard
activations that return the card to the battlefield tapped or to hand
(CR 404 / 602), including only if you control a legendary creature,
adventurer cards including casting an Adventure and later the permanent
(CR 716), playing exiled creature cards with mana of any type
(CR 118.14 / 400.7), cost reductions if a creature died this turn or if the
target was dealt damage this turn (CR 118.7 / 601.2f), additional costs that
sacrifice an artifact or creature, discard a card, or pay extra generic mana (announced at
CR 601.2b, determined and paid at 601.2f–h),
typecycling from hand (CR 702.29: discard this card, search for a land type,
put it into your hand, then shuffle),
combat (CR 506–510, including combat damage assignment under
CR 510.1c–d, deathtouch as lethal for trample, CR 702.2c / 702.19b, and lifelink,
CR 702.15b), Saga lore counters and chapter abilities (CR 715), cleanup
(CR 514.1–3), and the state-based actions we implement
(CR 704.5, including deathtouch, CR 704.5h, the legend rule, CR 704.5j,
and sacrificing a Saga after its final chapter, CR 715.4),
and a player leaving a multiplayer game (CR 800.4 and 800.4a–p).

This module re-exports the `Mtg.Engine.Game.*` files, one per abstraction:

- `Status`: Permanent status (CR 110.5)
- `Object`: Game objects (CR 109)
- `Stack`: Stack entries and proposed casts (CR 405 / 601)
- `Pending`: Pending decisions
- `Player`: Players, actions, and setup (CR 102 / 103)
- `Event`: Game state changes recorded for the whole game (CR 603.2 / 614.1; decomposed across `Event.{Specs, Rules, InterpFrames, Tasks, Constructors, TurnQueries, CastQueries, Queries}`)
- `State`: Core game state (`State.Core`), `StateIndex` (`State.Index`), per-entity change helpers (`State.Changes`), parallel event reducers (`PermanentReducers`, `PlayerReducers`, `ZoneReducers`), and timestamps (`State.Queries`)
- `Layers.Base`: CR 613 Layers 1–4, active-effect queries (`Layers.EffectQueries`), LKI helpers, and event-log history queries
- `Layers.EvalExpr`: Unified `CharacteristicOps`-parameterized pure expression evaluator
- `Layers.Full`: CR 613 Layers 5–7d, combat queries, and single-pass `Game.snapshot`
- `EtbReplacements`: Enters-the-battlefield replacement loop (CR 614.1c / 616.1a–g)
- `TriggerMatch`: Two-pass trigger matching, batch lifecycle, event recording, and replay
- `Core`: Re-export barrel for decomposed core modules
- `Designations`: Player designations
- `Phasing`: Attachments in play and phasing (CR 702.26)
- `Allocation`: Object allocation
- `Tokens`: Tokens (CR 111)
- `Attachments`: Attach and unattach (CR 701.3)
- `Movement`: Zone changes (CR 400)
- `Expiry.Core` / `Expiry`: Transactional continuous-effect expiry (CR 611 / 613 / 800.4c) and counter placement
- `Library`: Draws, shuffles, and library order (CR 121)
- `ProposalReversal`: CR 734.1–734.2 proposal checkpoint reversal and post-replay departure reconciliation
- `Leaving`: Game end and leaving the game (CR 104 / 800.4)
- `CombatAssignment`: Combat damage assignment (CR 510.1)
- `StateBasedActions`: State-based actions (CR 704)
- `Timing`: Priority and play timing (CR 117 / 116.2a)
- `Targeting`: Legal targets (CR 115)
- `Triggers`: Triggered abilities onto the stack (CR 603.3)
- `Entering`: Cast and enters triggers (CR 601.2i / 603.6a)
- `LandsAndMana`: Playing lands and mana abilities (CR 305 / 605)
- `SpellTargets`: Announcing targets and modes (CR 601.2b–d)
- `Casting` / `Casting.Completion`: Pure casting legality, face/cost/mode/target helpers (`Casting`) and trampoline-draining proposal/activation/face-up completion (`Casting.Completion`) (CR 601)
- `Choices`: Resolution choices
- `Costs`: Total costs (CR 601.2f–h)
- `CastSpell`: The casting process (CR 601.2)
- `Activation`: Activating abilities (CR 602; with pure cost search in `ActivationCosts.Search` and payment in `ActivationCosts`)
- `SacrificeDiscard`: Sacrifice and discard prompts (CR 701.21 / 701.9)
- `Damage`: Damage, destruction, and life (CR 120 / 119)
- `Pumps`: Pumps, grants, and counters (CR 613.4c / 122)
- `LibrarySearch`: Searching the library (CR 701.23)
- `ResolutionHelpers`: Resolution target helpers (CR 608.2b)
- `ResolutionEffects`: Named resolution effects
- `ModeledTriggers`: Modeled trigger resolution
- `CastExtras`: Optional costs, cascade, and the Ring
- `Interpreter`: Unified `Instruction` & `stepEnv` interpreter (CR 608 / 614.6 / 715.2; with shared `MoveZoneHelpers` below parallel `MoveZone`, `Player`, and `Stack`)
- `TriggeredAbilities`: Triggered-ability resolution (CR 603)
- `SpellResolution`: Spell resolution (CR 608)
- `Combat`: Combat (CR 506–510)
- `Turns`: Turn structure (CR 500 / 514)
- `PriorityActions`: Passing, paying, and conceding
- `Mulligans`: Opening hands and mulligans (CR 103.5)
- `Decisions`: Decision handlers
- `Actions`: Applying player actions
- `Start`: Starting a game (CR 103)
-/

namespace Mtg.Engine

/-- Apply one legal action, or panic with the rules error. -/
def mustApply (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' =>
    match a with
    | .supplyOrder _ | .supplyIndex _ => g'
    | _ => g'.resolveRandom
  | .error e => panic! e

/-- Apply the idle action for whoever must act: empty combat declarations or pass. -/
@[noinline] def applyIdle (g : Game) : Game :=
  let p := g.rawActor.getD ⟨0⟩
  match g.pending, g.actor with
  | .resolveRandom _, _ =>
    g.resolveRandom
  | .declareAttackers, some actor =>
    mustApply g actor (.declareAttackers #[])
  | .declareBlockers, some actor =>
    mustApply g actor (.declareBlockers #[])
  | .declareMulligan _, some actor =>
    mustApply g actor .keep
  | .putOnBottom _ n, some actor =>
    mustApply g actor (.putOnBottom ((g.discardableHandIds p).extract 0 n))
  | .scry _ n _, some actor =>
    mustApply g actor (.scry (g.scryLookedIds p n) #[])
  | .surveil _ n _, some actor =>
    mustApply g actor (.surveil (g.scryLookedIds p n) #[])
  | .fateseal _ opp n _, some actor =>
    mustApply g actor (.fateseal (g.scryLookedIds opp n) #[])
  | .chooseTeamwork _, some actor =>
    mustApply g actor (.announceTeamwork false)
  | .chooseAdditionalCost _, some actor =>
    match g.proposedSpell with
    | none => panic! "expected a proposed spell while choosing an additional cost"
    | some prop =>
      mustApply g actor (.chooseAdditionalCost (g.additionalCostChoosesGeneric p prop))
  | .chooseMode _, some actor =>
    match g.proposedSpell with
    | none => panic! "expected a proposed spell or ability while choosing a mode"
    | some prop =>
      match prop.kind with
      | .activatedAbility =>
        match g.defaultAbilityMode p prop.abilityModes prop.sourceId with
        | none => panic! "no legal mode (CR 601.2b)"
        | some idx => mustApply g actor (.chooseMode idx)
      | .spell =>
        match g.findObject? prop.spellId with
        | none => panic! "expected a proposed spell while choosing a mode"
        | some spell =>
          let chosen := g.chosenModesOf spell
          let minModes := g.minModesFor p (g.baseCard spell)
          if !chosen.isEmpty && chosen.size ≥ minModes then mustApply g actor .decline else
          match g.defaultMode p spell with
          | none =>
            if minModes == 0 then mustApply g actor .decline
            else panic! "no legal mode (CR 601.2b)"
          | some i => mustApply g actor (.chooseMode i)
      | .turnFaceUp | .unlockDoor _ => panic! "unexpected mode choice for special action"
  | .chooseX _, some actor =>
    mustApply g actor (.chooseX 0)
  | .assignCombatDamage _ _, some actor =>
    mustApply g actor (.assignCombatDamage #[])
  | .chooseLegend q name ids, some actor =>
    let liveIds := g.validLegendChoiceIds q name ids
    let pool := if liveIds.isEmpty then ids else liveIds
    if h : 0 < pool.size then mustApply g actor (.keepLegend (g.defaultLegendToKeep pool h))
    else panic! "empty legend choice list"
  | .chooseTriggerToStack seat, some actor =>
    mustApply g actor (.stackTriggers (g.defaultTriggerSourceIds seat))
  | .payWard _ _ cost chosen, some actor =>
    if !chosen.isEmpty then
      match cost.items.toList with
      | [.sacrifice _ (.filter pred)] =>
        let env : EvalEnv := { controller := p }
        match ((g.permanentsOf p).filter (fun o =>
            !chosen.contains o.id && EvalExpr.evalObjectPred g env (.live o) pred))[0]? with
        | some o => mustApply g actor (.sacrifice o.id)
        | none => mustApply g actor .decline
      | _ => mustApply g actor .decline
    else mustApply g actor .decline
  | .chooseProliferate _ _, some actor =>
    mustApply g actor (.targets #[])
  | .chooseTimeTravel _ _, some actor =>
    mustApply g actor (.timeTravel #[] #[])
  | .resolutionChoice _ choice, some actor =>
    mustApply g actor (g.defaultChoiceAction p choice)
  | .chooseReplacement seat choices, some actor =>
    match (g.defaultReplacementId seat choices).orElse (fun _ => choices[0]?) with
    | some chosen => mustApply g actor (.chooseReplacement chosen)
    | none => panic! "empty replacement choice list"
  | .chooseTargets _, some actor =>
    match g.objectAwaitingTargets with
    | none => panic! "expected a proposed spell or trigger while choosing targets"
    | some spell =>
      match g.defaultTarget p spell with
      | some t => mustApply g actor (.target t)
      | none =>
        if g.canSkipCurrentOptionalSlot spell then mustApply g actor .decline
        else if g.canFinishOptionalTargets spell then mustApply g actor .decline
        else
          match spell.triggeredAbility with
          | some ab =>
            if ab.allowsZeroTargets || ab.targetSpec.allowsZero ||
                spell.abilityEffect.any (fun e => e.allowsZeroTargets || e.effectiveTargetSpec.allowsZero) then
              mustApply g actor .decline
            else panic! "no legal target (CR 601.2c)"
          | none => panic! "no legal target (CR 601.2c)"
  | _, some actor =>
    mustApply g actor .pass
  | _, none => panic! s!"no actor at {g.step}"

/-- Advance by idle actions until `g` is in `st` with no pending choice. -/
@[noinline] def skipTo (g : Game) (st : Step) : Nat → Game
  | 0 => panic! s!"skipTo fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then panic! "game over while skipping"
    else if g.step == st && g.pending == .none then g
    else skipTo (applyIdle g) st n

/-- Advance by idle actions until `g.pending` is `pend`. -/
def skipToPending (g : Game) (pend : Pending) : Nat → Game
  | 0 => panic! s!"skipToPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then panic! "game over while skipping"
    else if g.pending == pend then g
    else skipToPending (applyIdle g) pend n

/-- Pass priority twice. -/
def passBoth (g : Game) : Game :=
  applyIdle (applyIdle g)

end Mtg.Engine
