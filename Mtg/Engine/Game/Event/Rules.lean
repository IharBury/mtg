import Mtg.Engine.Game.Player
import Mtg.Engine.Game.Event.Specs

/-!
# Comprehensive Rules Event Families (`Game.Event.Rules`)

`RulesEvent` and its CR event-family payloads (`ContinuousEffectEvent`,
`PermanentEvent`, `DamageEvent`, `LifeEvent`, `ZoneEvent`, `PlayerEvent`,
`TurnEvent`, `CastEvent`, `TriggerQueueEvent`, `StackObjectEvent`, `CombatEvent`,
`DelayedTriggerEvent`), compiling in parallel with `Event.InterpFrames`.
-/

namespace Mtg.Engine

/-- Continuous-effect creation and expiration events (CR 611). -/
inductive ContinuousEffectEvent where
  | created (id : EffectId) (spec : ContinuousEffectSpec)
  | expired (id : EffectId) (spec? : Option ContinuousEffectSpec := none)
deriving Inhabited, BEq

/-- Permanent status, counter, attachment, control, and designation events
(CR 110.5, 122, 701.3, 701.26, 702.26, 708, 712). -/
inductive PermanentEvent where
  | tapped (object : EventObject) (duringControllersTurn : Bool := false)
      (actor : Option PlayerId := none)                                      -- 701.26a
  | untapped (object : EventObject)                                          -- 701.26b
  | phasedOut (object : EventObject) (indirectly : Bool := false)            -- 702.26b / 702.26g
  | phasedIn (object : EventObject) (indirectly : Bool := false)             -- 702.26c / 702.26g
  | transformed (object : EventObject) (nowBackFace : Bool)                  -- 701.27a / 712.15
  | turnedFaceUp (object : EventObject) (chosenX : Nat := 0)                 -- 116.2b / 708.8
  | turnedFaceDown (object : EventObject)                                    -- 708.2
  | doorChanged (object : EventObject) (rightDoor : Bool) (unlocked : Bool)
      (fullyUnlocked : Bool := false) (actor : Option PlayerId := none)      -- 116.2m / 709.5e–i
  | counters
      (target : CounterTarget)
      (kind : CounterKind)
      (delta : CounterDelta)
      (actor : Option PlayerId := none)                                      -- 122.1
  | attached (attachment : EventObject) (host : ObjectId)
      (previous : Option ObjectId := none)                                   -- 701.3a / 303.4 / 301.5
  | unattached (attachment : EventObject) (fromHost : ObjectId)              -- 701.3d / 704.5n / 704.5p
  | attachedToPlayer (attachment : EventObject) (player : PlayerId)
      (previousObj : Option ObjectId := none)
      (previousPlayer : Option PlayerId := none)                             -- 303.4d / 701.3a
  | unattachedFromPlayer (attachment : EventObject) (fromPlayer : PlayerId)  -- 303.4d / 701.3d
  | notedManaType (object : EventObject) (mana : ManaType)                   -- Jeweled Amulet
  | designation (object : EventObject) (d : PermanentDesignation) (gained : Bool)
  | exerted (object : EventObject) (actor : PlayerId)                        -- 701.43a
  | exertCleared (object : EventObject) (player : PlayerId)                  -- 701.43a
  | connived (object : EventObject) (controller : PlayerId)                  -- 701.50a
  | evolved (object : EventObject) (controller : PlayerId)                   -- 702.100b
  | trained (object : EventObject) (controller : PlayerId)                   -- 702.149c
  | mentored (mentor : EventObject) (mentored : EventObject) (controller : PlayerId) -- 702.134a (Aegis of the Legion)
  | chosenCopyName (object : EventObject) (card : NamedCopyCard)             -- 707.13 (Garth One-Eye)
  | regenerationShieldAdded (object : EventObject)                           -- 701.19a
  | regenerationShieldConsumed (object : EventObject)                        -- 701.19a
  | regenerationShieldsCleared (objects : Array ObjectId)                    -- 514.2 / 701.19a
  | paired (a b : ObjectId) (controller : PlayerId)                          -- 702.95a (Soulbond)
  | unpaired (a b : ObjectId)                                                -- 702.95e (Soulbond)
  | exploited (exploiter : EventObject) (sacrificed : EventObject) (controller : PlayerId) -- 702.110a–b (Exploit)
  | protectorChanged (battle : EventObject) (protector : Option PlayerId)    -- 310.9 / 310.12a (Battle)
  /-- CR 702.170a / 702.170e: `object` became plotted in exile. -/
  | becamePlotted (object : EventObject) (actor : Option PlayerId := none)
  /-- CR 702.140d: `object` mutated (a mutating creature spell merged over or under it). -/
  | mutated (object : EventObject) (controller : PlayerId)
  /-- CR 701.44a: `explorer` explored under `controller`'s control, revealing `revealed?` (none if library was empty). -/
  | explored (explorer : EventObject) (controller : PlayerId) (revealed? : Option EventObject := none)
  /-- CR 702.167a (Market Gnome): `object` was exiled from `fromZone` while `actor` was activating
  an ability carrying `costKind` (including via mana abilities activated while paying that cost). -/
  | exiledWhileActivating (object : EventObject) (fromZone : Zone) (costKind : CostKind) (actor : PlayerId)
deriving Inhabited, BEq

/-- Who or what receives damage (CR 120.1 / 120.2). -/
inductive DamageRecipient where
  | permanent (object : EventObject)
  | player (player : PlayerId)
  | battle (object : EventObject)
deriving Inhabited, BEq

/-- One packet of damage dealt by a source to a recipient (CR 120.3 / 120.4b).
Keywords such as deathtouch and lifelink are read from `source`. -/
structure DamagePacket where
  source : EventObject
  recipient : DamageRecipient
  amount : Nat
  combat : Bool := false
  /-- Excess damage dealt to `recipient` in this damage event (CR 120.10). -/
  excess : Nat := 0
deriving Inhabited, BEq

/-- Damage facts and damage results (CR 120.3 / 120.4b). -/
inductive DamageEvent where
  /-- The fact that damage was dealt (CR 120.2 / 120.4b). Marked damage, life
  loss, loyalty removal, and poison are recorded in the accompanying result
  events. -/
  | dealt (packets : Array DamagePacket)
  /-- Result of damage to a creature (CR 120.3e): damage marked on `object`. -/
  | marked (object : ObjectId) (amount : Nat)
  /-- Result of cleanup (CR 514.2 / 703.4p), regeneration (CR 701.19a), healing
  (CR 701.69a), or umbra armor (CR 702.89a): clears all marked damage on `objects`. -/
  | markedCleared (objects : Array ObjectId)
  /-- Result of healing a specific amount of damage already dealt to a permanent
  (CR 701.69a): removes up to `amount` marked damage from `object` (clamping at `0`). -/
  | markedRemoved (object : ObjectId) (amount : Nat)
  /-- Damage that was prevented (CR 615.1 / 615.6). -/
  | prevented (source : EventObject) (recipient : DamageRecipient) (amount : Nat)
deriving Inhabited, BEq

/-- Life gain and life loss events (CR 119.2 / 119.3). -/
inductive LifeEvent where
  /-- Result of lifelink (CR 120.3f) or a "gain N life" instruction (CR 119.3):
  increases `Player.life`. -/
  | gained (player : PlayerId) (amount : Nat)
  /-- Result of damage to a player (CR 119.2 / 120.3a), "lose N life" (CR 119.3), or
  "pay N life" (CR 119.4): decreases `Player.life`. -/
  | lost (player : PlayerId) (amount : Nat)
      (fromDamage : Bool := false) (combat : Bool := false)
deriving DecidableEq, Inhabited, BEq

/-- Zone-change, token/copy creation, and cease-to-exist events (CR 400.6, 400.7, 111.10, 704.5d–e). -/
inductive ZoneEvent where
  | moved
      (before : EventObject)
      (after : EventObject)
      (fromZone toZone : Zone)
      (verb : ZoneVerb := .put)
      (actor : Option PlayerId := none)
      (entersWith : CounterBag := #[])
      (libraryPosition : Option LibraryPosition := none)
      -- CR 713.8: True for the second front-face card emitted when a melded
      -- permanent splits on leaving the battlefield. Leaves-the-battlefield / dies /
      -- sacrifice look-back triggers skip this secondary record (one permanent left),
      -- while arrival-zone triggers ("put into a graveyard from anywhere"), CR 713.8c
      -- new-object tracking, and CR 713.8e card counts see both cards.
      (meldSplitSecondary : Bool := false)
  | created
      (object : EventObject)
      (controller : PlayerId)
  | ceasedToExist
      (object : EventObject)
deriving Inhabited, BEq

/-- Why a player lost the game (CR 104.3 / 704.5a–c). -/
inductive LossReason where
  | lifeZeroOrLess
  | decked
  | poison
  | conceded
  | effect
deriving DecidableEq, Inhabited, BEq

/-- Player-level actions that don't mutate a single object's zone, status, life,
or damage (CR 104, 106.4, 500.5, 701.4, 701.20–25, 701.32–34, 701.54, 702.131, 726, 800.4a). -/
inductive PlayerEvent where
  /-- `player` added `units` of mana to their mana pool (CR 106.4). -/
  | manaAdded (player : PlayerId) (units : Array ManaUnit)
  /-- `player` spent `units` of mana for `forObject` (CR 118.3 / 601.2h). -/
  | manaSpent (player : PlayerId) (units : Array ManaUnit) (forObject : Option ObjectId)
  /-- `player`'s mana pool emptied (CR 500.5 / 703.4q). `units` is the mana
  that was in the pool; `keptColorless` is true when unspent mana became
  colorless instead of emptying; `keptColor?` converts unspent mana to that
  color instead of emptying (Ozai, the Phoenix King). -/
  | manaEmptied (player : PlayerId) (units : Array ManaUnit := #[]) (keptColorless : Bool := false)
      (keptColor? : Option Color := none)
  /-- `player` scried `asked` cards (CR 701.22). `lookedAt` cards were looked at,
  putting `top` on top and `bottom` on the bottom. -/
  | scried (player : PlayerId) (top : Array ObjectId := #[])
      (bottom : Array ObjectId := #[])
      (lookedAt : Nat := 0)
      (asked : Nat := 0)
  /-- `player` surveilled `asked` cards (CR 701.25). `lookedAt` cards were looked
  at; cards put into the graveyard also emit `ZoneEvent.moved` events. -/
  | surveilled (player : PlayerId) (top : Array ObjectId := #[])
      (graveyard : Array ObjectId := #[])
      (lookedAt : Nat := 0)
      (asked : Nat := 0)
  /-- `player` fatesealed `asked` cards of `opponent`'s library (CR 701.29a).
  `lookedAt` cards were looked at, putting `top` on top and `bottom` on the
  bottom of `opponent`'s library. -/
  | fatesealed (player : PlayerId) (opponent : PlayerId)
      (top : Array ObjectId := #[])
      (bottom : Array ObjectId := #[])
      (lookedAt : Nat := 0)
      (asked : Nat := 0)
  /-- `player` looked at `cards` (for "look at", not scry/surveil). -/
  | lookedAt (player : PlayerId) (cards : Array ObjectId)
  /-- `player` revealed `cards` (CR 701.20). -/
  | revealed (player : PlayerId) (cards : Array ObjectId)
  /-- `player` searched `libraryOwner`'s library, finding `found` (CR 701.23). -/
  | searched (player : PlayerId) (libraryOwner : PlayerId) (found : Array ObjectId)
  /-- `libraryOwner`'s library was shuffled into `newOrder` (CR 701.24). -/
  | shuffled (libraryOwner : PlayerId) (newOrder : Array ObjectId)
  /-- `player` proliferated (CR 701.34). Each counter added also emits its own
  `PermanentEvent.counters` event. -/
  | proliferated (player : PlayerId) (permanents : Array ObjectId := #[])
      (players : Array PlayerId := #[])
  /-- `player` time traveled (CR 701.56a). Each time counter added or removed also
  emits its own `PermanentEvent.counters` event. -/
  | timeTraveled (player : PlayerId) (added : Array ObjectId := #[])
      (removed : Array ObjectId := #[])
  /-- The Ring tempted `player` at `stage` with `bearer` (CR 701.54). -/
  | ringTempted (player : PlayerId) (bearer : Option ObjectId) (stage : Nat)
  /-- `player` beheld `quality` (CR 701.4). Later zone changes do not undo it. -/
  | beheld (player : PlayerId) (quality : CardSubtype)
  /-- `player` chose to have The Sensational She-Hulk deal damage. Once each turn. -/
  | sheHulkDealtDamage (player : PlayerId)
  /-- `player` chose the optional once-each-turn action of `source` (MSH 69). -/
  | optionalOnceActed (player : PlayerId) (source : ObjectId)
  /-- `player` used `muldrothaId`'s per-permanent-type graveyard play/cast permission for `cardType` this turn (`Muldrotha, the Gravetide`). -/
  | muldrothaTypeUsed (player : PlayerId) (muldrothaId : ObjectId) (cardType : CardType)
  /-- `player` attempted to draw a card from an empty library (CR 121.4 / 704.5b). -/
  | drawFromEmptyAttempted (player : PlayerId)
  /-- `player` became the monarch (CR 726). -/
  | becameMonarch (player : PlayerId) (previous : Option PlayerId := none)
  /-- `player` gained lasting designation `d` (CR 702.131). -/
  | gainedDesignation (player : PlayerId) (d : PlayerDesignation)
  /-- `player` faced a dilemma by choosing modes for a modal spell or ability (CR 700.17). -/
  | facedDilemma (player : PlayerId)
  /-- `player`'s speed changed to `speed` (CR 702.179 / Start your engines!). -/
  | speedSet (player : PlayerId) (speed : Nat)
  /-- `player` performed a random action (coin flip, die roll, random discard/target/mode; Chira). -/
  | randomAction (player : PlayerId)
  /-- `player` flipped a coin with result `heads` (CR 705). `won?` is `some true`/`some false`
  for win/lose flips (CR 705.1) and `none` for heads/tails flips with no winner (CR 705.2,
  e.g. Rakdos, the Showstopper). -/
  | coinFlipped (player : PlayerId) (heads : Bool) (won? : Option Bool := some heads)
  /-- `player` rolled a `sides`-sided die with result `result` (CR 706, e.g. Mr. House). -/
  | dieRolled (player : PlayerId) (sides : Nat) (result : Nat)
  /-- `player` performed a bending action (CR 701.65–67 / 702.189). -/
  | bent (player : PlayerId) (kind : BendingKind)
  /-- `player` committed a crime (CR 700.13). -/
  | committedCrime (player : PlayerId)
  /-- `player` manifested dread (CR 701.62). Fires even if 0 or 1 cards were in library. -/
  | manifestedDread (player : PlayerId) (manifestedId : Option ObjectId := none)
      (graveyardId : Option ObjectId := none)
  /-- `player` set command-zone scheme `schemeId` in motion (CR 701.32a / 314.2 / 904.6).
  Turns `schemeId` face up in `.command` and assigns `player` as its controller. -/
  | schemeSetInMotion (player : PlayerId) (schemeId : ObjectId) (ongoing : Bool := false)
  /-- `player` abandoned face-up command-zone scheme `schemeId` (CR 701.33a / 314.5).
  Turns `schemeId` face down in `.command`. -/
  | schemeAbandoned (player : PlayerId) (schemeId : ObjectId)
  /-- `player` spent mana to cast a spell this turn, moving their cumulative turn total
  from `prevSpent` to `newSpent` (CR 700.14 Expend). -/
  | expended (player : PlayerId) (prevSpent newSpent : Nat)
  /-- `player` foraged (exiled three cards from their graveyard or sacrificed a Food; CR 701.61). -/
  | foraged (player : PlayerId)
  /-- `player` collected evidence (exiled cards with total mana value N or greater from graveyard; CR 701.59). -/
  | collectedEvidence (player : PlayerId)
  /-- `player` gave a promised gift to `recipient` (CR 702.174c). -/
  | gaveGift (player : PlayerId) (recipient : PlayerId)
  /-- `player` investigated (CR 701.16a), even if a replacement effect modified or replaced the Clue token. -/
  | investigated (player : PlayerId)
  /-- `player` won a clash (CR 701.30d). -/
  | wonClash (player : PlayerId)
  /-- `player` discovered `value` (CR 701.57a; fires even if library was empty). -/
  | discovered (player : PlayerId) (value : Nat)
  /-- Players finished voting (CR 701.38; e.g. Erestor of the Council, Model of Unity). -/
  | finishedVoting (votes : Array (PlayerId × VoteChoice))
  /-- `player` used or declined a once-each-turn token-creation replacement window of `source` (CR 614.5). -/
  | tokenReplacementUsed (player : PlayerId) (source : ObjectId)
  /-- CR 701.31 / 901.11: `player` planeswalked (optionally to plane `toPlane?`, away from `fromPlaneIds`,
  and simultaneously to any additional `extraToPlaneIds` such as Spatial Merging). -/
  | planeswalked (player : PlayerId) (toPlane? : Option ObjectId := none)
      (fromPlaneIds : Array ObjectId := #[]) (extraToPlaneIds : Array ObjectId := #[])
  /-- CR 311.7 / 901.9b: Chaos ensued under `player`'s control (optionally restricted to `onlyPlaneId?`
  for The Fertile Lands of Saulvinia). -/
  | chaosEnsued (player : PlayerId) (onlyPlaneId? : Option ObjectId := none)
  /-- CR 901.9: `player` rolled the planar die (`0` = blank, `1` = planeswalk, `2` = chaos). -/
  | rolledPlanarDie (player : PlayerId) (outcome : Nat)
  /-- CR 312 / 901.11: `player` encountered phenomenon `phenomenon`. -/
  | encounteredPhenomenon (player : PlayerId) (phenomenon : ObjectId)
  /-- `player` lost the game (CR 104.3 / 704.5a–c). -/
  | lost (player : PlayerId) (reason : LossReason := .lifeZeroOrLess)
  /-- `player` left the game (CR 104.5 / 800.4a). -/
  | leftGame (player : PlayerId)
  /-- The game ended with `result` (CR 104). -/
  | gameEnded (result : GameResult)
deriving DecidableEq, Inhabited, BEq

/-- Turn, phase, and step transitions and extra-turn/phase/step insertion (CR 500). -/
inductive TurnEvent where
  | turnBegan (player : PlayerId) (extra : Bool)
  | phaseBegan (phase : Phase)
  | stepBegan (step : Step) (active : PlayerId := ⟨0⟩)
  | stepEnded (step : Step)
  | phaseEnded (phase : Phase)
  | turnEnded (player : PlayerId)
  | dayNightChanged (night : Bool)                                -- 732.2 (non-goal today)
  | extraTurnAdded (player : PlayerId) (after : TurnRef := .current)
      (rule? : Option RuleModification := none)                   -- 500.7
  | extraPhaseAdded (phase : Phase) (afterPhase : PhaseRef := .current)
      (followedByMain : Bool := false) (untapAttackedAtStart : Bool := false)
      (attackerPred? : Option ObjectPred := none)
      (untapAllControlledAtStart : Bool := false)
      (mainOnly : Bool := false) -- 500.8
  | extraStepAdded (step : Step) (anchor : StepAnchor)            -- 500.9
  /-- A departed player (and their entire team, if any) would have begun a turn here (CR 702.26m–n / 800.4j). -/
  | departedTurnSkipped (player : PlayerId)
  /-- CR 901 / Temple of Atropos: The game's turn order reversed direction. -/
  | turnOrderReversed
deriving Inhabited, BEq

/-- One queued extra turn entry on `Game.extraTurns` (CR 500.7 / 800.4a). -/
structure QueuedExtraTurn where
  player : PlayerId
  cause : EventCause
  rule? : Option RuleModification := none
deriving Inhabited, BEq

/-- Casting and activation lifecycle events (CR 601.2 / 602.2 / 605.3b). -/
inductive CastEvent where
  | proposed (obj : ObjectId) (player : PlayerId) (fromZone : Zone) (way : CastWay)  -- 601.2a
  | announced (obj : ObjectId) (modes : Array Nat) (x : Option Nat)
      (costs : Array AdditionalCostChoice)                                         -- 601.2b
  | targeted (obj : ObjectId) (targets : Array Target) (division : Array Nat)
      (skippedOptionalSlots : Array Nat := #[])                                   -- 601.2c–d
  | spellCast (spell : EventObject) (player : PlayerId) (fromZone : Zone)          -- 601.2i
  | abilityActivated (ability : ObjectId) (source : EventObject) (player : PlayerId)
      (kind : ActivationKind)                                                       -- 602.2b; mana abilities 605.3b
deriving Inhabited, BEq

/-- Stack-entry and ability-metadata payload for `TriggerQueueEvent.putOnStack` (CR 603.3 / 603.12). -/
structure StackTriggerSpec where
  triggeredAbility : Option TriggeredAbility := none
  abilityEffect : Option Effect := none
  isReflexive : Bool := false
  sourceId : Option ObjectId := none
  abilityName : Option String := none
  delayedTrigger : Option (DelayedTriggerKind × EventCause) := none
  delayedStepEnv : Array (VarId × StepOutcome) := #[]
  triggerLkiObjects : Array (ObjectId × EventObject) := #[]
  lastKnownPower : Option Int := none
  lastKnownToughness : Option Int := none
  triggerCauseId : Option ObjectId := none
  triggerCauseIds : Array ObjectId := #[]
  triggerCauseAttachmentId? : Option ObjectId := none
  triggerCauseController : Option PlayerId := none
  triggerCausePlayers : Array PlayerId := #[]
  triggerCauseVotes : Array (PlayerId × VoteChoice) := #[]
  triggerCausePower : Option Int := none
  triggerCauseStatus : Option Status := none
  triggerCauseCounters : CounterBag := #[]
  /-- Linked `X` value captured when the trigger is put on the stack (e.g. CR 701.37c `"monstrosity X"`). -/
  chosenX : Option Nat := none
  /-- CR 701.27g: `transformCount` of `source` captured at stack-entry time (or at
  creation time for a delayed triggered ability). -/
  sourceTransformCount? : Option Nat := none
  /-- Permanent that granted this triggered ability (`ObjectExpr.grantor`). -/
  grantorId? : Option ObjectId := none
  /-- True when this triggered ability was caused by a creature attacking (Firebender Ascension). -/
  causedByAttack : Bool := false
deriving Inhabited, BEq

/-- Triggered ability queueing and stack placement events (CR 603.2 / 603.3). -/
inductive TriggerQueueEvent where
  | triggered (source : EventObject) (controller : PlayerId) (ability : TriggeredAbility)
      (origin : BatchId) (causedByAttack : Bool := false)
      (grantorId? : Option ObjectId := none)                                        -- 603.2
  | putOnStack (stackObj : ObjectId) (source : EventObject) (controller : PlayerId)
      (spec : StackTriggerSpec := {})                                               -- 603.3
  | modeChosen (source : ObjectId) (mode : Nat) (lifetime : Bool := false)          -- 603.3c / 700.2
deriving Inhabited, BEq

/-- Stack-object events (CR 608 / 707.10). -/
inductive StackObjectEvent where
  /-- `original` was copied on the stack as `copy` under `controller`'s control (CR 707.10). -/
  | copied (original : ObjectId) (copy : EventObject) (controller : PlayerId)
  /-- `obj` resolved (`nth` counted resolution for this ability on `turn`, or `0` for uncounted CR 608.2n / 608.3 stack resolution). -/
  | resolved (obj : EventObject) (nth : Nat := 1)
      (sourceId : Option ObjectId := none)
      (ability : Option TriggeredAbility := none)
  /-- `obj` was removed from the stack on resolution because its intervening “if” condition failed or all its targets were illegal (CR 603.4 / 608.2a / 608.2b). -/
  | removedOnResolution (obj : EventObject)
deriving Inhabited, BEq

/-- Combat declaration, state transitions, damage assignment, and removal events (CR 506–511). -/
inductive CombatEvent where
  | attackersDeclared (player : PlayerId) (decls : Array (EventObject × AttackTarget))
  | becameAttacking (creature : EventObject) (target : AttackTarget)
  | blockersDeclared (player : PlayerId) (decls : Array (EventObject × ObjectId))
  | becameBlocked (attacker : EventObject) (blockers : Array ObjectId)
      (blockerSnapshots : Array EventObject := #[])
  /-- One or more creatures were put onto the battlefield blocking an already-blocked
  attacking creature (CR 509.4 / 509.3d / 509.3e). Carries only the newly added blockers
  (for CR 509.3d `"becomes blocked by a creature"`), their block-time LKI snapshots, and
  the pre/post total blocker counts on `attacker` (for CR 509.3e `"becomes blocked by N or
  more creatures"`), without re-triggering CR 509.3c `"becomes blocked"` (`minBlockers ≤ 1`). -/
  | addedBlockers (attacker : EventObject) (newBlockers : Array ObjectId)
      (prevBlockerCount : Nat) (totalBlockerCount : Nat)
      (blockerSnapshots : Array EventObject := #[])
  | remainedUnblocked (attacker : EventObject)
  | damageAssigned (firstStrike : Bool) (forAttackers : Bool)
      (assignments : Array CreatureCombatAssignment)
  | removedFromCombat (object : EventObject)
deriving Inhabited, BEq

/-- Lifecycle events for CR 603.7 delayed triggered abilities. -/
inductive DelayedTriggerEvent where
  | created (dt : DelayedTrigger)
  | consumed (dt : DelayedTrigger)
  | expired (dt : DelayedTrigger)
deriving Inhabited, BEq

/-- A rules-level occurrence in the game (CR 603.2 / 610 / 611 / 614). -/
inductive RulesEvent where
  /-- Zone-change, token/copy creation, and cease-to-exist events. -/
  | zone (e : ZoneEvent)
  /-- Permanent status, counter, attachment, control, and designation events. -/
  | permanent (e : PermanentEvent)
  /-- Damage facts and damage results. -/
  | damage (e : DamageEvent)
  /-- Life gain and life loss events. -/
  | life (e : LifeEvent)
  /-- Player-level keyword actions (scry, surveil, behold, proliferate). -/
  | player (e : PlayerEvent)
  /-- Turn, phase, and step transitions and extra-turn/phase/step insertion. -/
  | turn (e : TurnEvent)
  /-- Casting and activation lifecycle events. -/
  | cast (e : CastEvent)
  /-- Triggered ability queueing and stack placement events. -/
  | triggerQueue (e : TriggerQueueEvent)
  /-- Stack-object copy, resolution, and fizzle events. -/
  | stackObject (e : StackObjectEvent)
  /-- Combat declaration, state transitions, damage assignment, and removal events. -/
  | combat (e : CombatEvent)
  /-- Continuous-effect creation and expiration events (CR 611). -/
  | continuousEffect (e : ContinuousEffectEvent)
  /-- Delayed triggered ability creation, consumption, and expiration events (CR 603.7). -/
  | delayedTrigger (e : DelayedTriggerEvent)
deriving Inhabited, BEq

end Mtg.Engine
