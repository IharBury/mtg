import Mtg.Engine.Card.Counter
import Mtg.Engine.Card.TriggerPattern
import Mtg.Engine.Game.Player
import Mtg.Engine.Turn
import Mtg.Engine.TypeLine
import Mtg.Engine.Zone

/-!
# Game events (CR 603.2 / 614.1)

Every change to the game state is one `GameEvent`. The log on `Game` is
those changes, oldest first, for the whole game. A condition asks the log
whether an action happened. A triggered ability matches the change that
happened. A replacement effect matches the change that would happen, before
it is recorded; a replaced change is not recorded (CR 614.6).
-/

namespace Mtg.Engine

/-- One non-rules engine metadata change on a `GameObject` (CR 109 / 607). -/
inductive ObjectChange where
  | abilityEffect (v : Option Effect)
  | linkedExile (v : Array ObjectId)
  | pushLinkedExile (id : ObjectId)
  | returnToZone (v : Option Zone)
  | leaveTriggerExile (v : Array ObjectId)
  | pushLeaveTriggerExile (id : ObjectId)
  | linkedObjects (v : Array ObjectId)
  | pushLinkedObject (id : ObjectId)
  | exiledBy (v : Option ObjectId)
deriving Inhabited, BEq

/-- One pregame or format-setup change on a `Player` (CR 102 / 103). -/
inductive PlayerChange where
  | mulligansTaken (v : Nat)
  | keptOpeningHand (v : Bool)
  | sideboard (v : Array CardDef)
deriving Inhabited, BEq

/-- One change to a `ProposedSpell` (CR 601.2f–h / 602.2b). -/
inductive ProposalChange where
  | cost (v : ManaCost)
  | reduceCostBy (c : ManaCost)
  | tapped (v : Array ObjectId)
  | pushTapped (id : ObjectId)
  | needsSacrificeOther (v : Bool)
  | needsDiscardCard (v : Bool)
  | chosenAltCast (v : Option AlternativeCastChoice)
  | morphAnnounced (v : Bool)
  | impendingAnnounced (v : Bool)
  | kicked (v : Bool)
  | kickerAnnounced (v : Bool)
  | timesKicked (n : Nat)
  | timesSquad (n : Nat)
  | squadAnnounced (v : Bool)
  | timesReplicate (n : Nat)
  | replicateAnnounced (v : Bool)
  | giftTo (v : Option PlayerId)
  | giftAnnounced (v : Bool)
  | teamworkPaid (v : Bool)
  | teamworkAnnounced (v : Bool)
  | teamworkCreatures (v : Array ObjectId)
  | teamworkNeed (v : Option Nat)
  | additionalGeneric (n : Nat)
  | needsBehold (v : Option CardSubtype)
  | payLife (n : Nat)
  | alternativeCost (v : Bool)
  | origPerm (v : Option PlayPermission)
  | loyaltyPaid (v : Bool)
  | choiceCostPaid (v : Bool)
deriving Inhabited, BEq

/-- The kind of replacement effect (CR 614 / 616.1a–e). -/
inductive ReplacementKind where
  /-- CR 616.1e / 614.1c / 614.12: Intrinsic enters-tapped replacement on `object`. -/
  | entersTappedSelf (object : ObjectId)
  /-- CR 616.1e / 614.1c / 614.12: Pay `life` life as `object` enters so it doesn't enter tapped. -/
  | entersUntappedPayLife (object : ObjectId) (life : Nat)
  /-- CR 616.1e / 614.1c / 614.12: Decline to pay life as `object` enters, so it enters tapped. -/
  | entersTappedDeclinePayLife (object : ObjectId)
  /-- CR 616.1e / 614.1c / 614.12: Behold `beholdId` of `subtype` as `object` enters so it doesn't enter tapped. -/
  | entersUntappedBehold (object beholdId : ObjectId) (subtype : CardSubtype)
  /-- CR 616.1e / 614.1c / 614.12: Decline to behold as `object` enters, so it enters tapped. -/
  | entersTappedDeclineBehold (object : ObjectId)
  /-- CR 616.1e / 614.1c / 614.12: Reveal `revealId` from hand as `object` enters so it doesn't enter tapped. -/
  | entersUntappedRevealHand (object revealId : ObjectId)
  /-- CR 616.1e / 614.1c / 614.12: Decline to reveal from hand as `object` enters, so it enters tapped. -/
  | entersTappedDeclineRevealHand (object : ObjectId)
  /-- CR 616.1e / 614.1c / 614.12: Choose `color` as `object` enters. -/
  | asEntersChooseColor (object : ObjectId) (color : Color)
  /-- CR 616.1e / 614.1c / 614.12: Choose creature `subtype` as `object` enters. -/
  | asEntersChooseCreatureType (object : ObjectId) (subtype : CardSubtype)
  /-- CR 616.1e / 614.1c / 614.12: Choose odd (`true`) or even (`false`) as `object` enters. -/
  | asEntersChooseOdd (object : ObjectId) (odd : Bool)
  /-- CR 616.1e / 614.1c / 614.12: Name nonland card `name` as `object` enters. -/
  | asEntersChooseCardName (object : ObjectId) (name : String)
  /-- CR 616.1e / 614.1c / 614.12: Choose `cardType` as `object` enters. -/
  | asEntersChooseCardType (object : ObjectId) (cardType : CardType)
  /-- CR 616.1e / 614.1c / 614.12: Choose `anchor` as `object` enters. -/
  | asEntersChooseAnchor (object : ObjectId) (anchor : String)
  /-- CR 616.1e / 614.1c / 614.12: Choose number `n` as `object` enters. -/
  | asEntersChooseNumber (object : ObjectId) (n : Int)
  /-- CR 616.1e / 614.1c: Causes `object` to enter untapped. -/
  | entersUntapped (object : Option ObjectId)
  /-- CR 616.1e / 614.1c / 508.4: Causes `object` to enter tapped and attacking `target?`. -/
  | entersTappedAndAttacking (object : Option ObjectId) (target? : Option AttackTarget := none)
  /-- CR 616.1e / 614.1a: Removes a `kind` counter from `object` instead of destroying it. -/
  | saveFromDestroyRemoveCounters (object : ObjectId) (kind : CounterKind)
  /-- CR 616.1e / 614.1c / 614.12: Intrinsic enters-with-counters replacement on `object`. -/
  | entersWithCountersSelf (object : ObjectId) (kind : CounterKind) (amount : Nat)
  /-- CR 616.1b: Modifies under whose control `object` enters the battlefield. -/
  | entersUnderControl (object : Option ObjectId) (newController : PlayerId)
  /-- CR 616.1c / 707.5: Makes `object` enter the battlefield as a copy of `template`. -/
  | entersAsCopy (object : Option ObjectId) (template : CardDef)
  /-- CR 616.1c / 614.1c / 614.12: Optional enter-as-copy of `targetId` until EOT with haste. -/
  | entersAsCopyCreatureUntilEot (object targetId : ObjectId)
  /-- CR 616.1c / 614.1c / 614.12: Decline optional enter-as-copy. -/
  | declineEntersAsCopy (object : ObjectId)
  /-- CR 616.1d / 702.145b / 712.11: Causes `object` to enter the battlefield with its back face up. -/
  | entersBackFaceUp (object : Option ObjectId)
  /-- CR 303.4f–g / 614.12: Attach non-cast Aura `object` to `hostId` as it enters. -/
  | asEntersAttachAura (object hostId : ObjectId)
  /-- CR 616.1e: External effect causing `object` to enter with additional `kind` counters. -/
  | entersWithExtraCounters (object : Option ObjectId) (kind : CounterKind) (amount : Nat)
  /-- CR 616.1e / 122.6: Modifies the number of counters put on `object` (`count * mult + add`). -/
  | modifyCountersPut (object : Option ObjectId) (kind : Option CounterKind) (add : Nat := 0) (mult : Nat := 1) (scope? : Option ObjectFilter := none) (byPlayer? : Option PlayerFilter := none)
  /-- CR 616.1e / 702.34a: Exiles `object` when leaving the stack instead of going elsewhere. -/
  | exileInsteadOfStackLeave (object : Option ObjectId)
  /-- CR 616.1e / 702.88a: Rebound exiles `object` as it resolves from stack and creates a next-upkeep cast delayed trigger for `controller`. -/
  | reboundExile (object : ObjectId) (controller : PlayerId)
  /-- CR 616.1e / 614.1a: Exiles `object` instead of putting it into a graveyard (optionally queueing a reflexive Wolf trigger). -/
  | exileInsteadOfGraveyard (object : Option ObjectId) (createsWolf : Bool := false)
  /-- CR 616.1e / 122.1c: Removes a shield counter from `object` instead of destroying it. -/
  | shieldCounterDestroy (object : ObjectId)
  /-- CR 616.1e / 121.2: Replaces a card draw by `player` with `factor` card draws. -/
  | replaceDraw (player : PlayerId) (factor : Nat := 2) (exceptFirstDrawStep : Bool := true)
  /-- CR 616.1e / 121.6: Replaces a card draw by `player` with choosing land/nonland and revealing until one is found. -/
  | replaceDrawWithRevealUntil (player : PlayerId) (optional : Bool := true)
  /-- CR 616.1e / 701.50: Replaces connive by `player`'s creature with drawing `n` cards, then conniving. -/
  | extraDrawOnConnive (player : PlayerId) (n : Nat := 1)
  /-- CR 616.1e / 614.1a: Adds `bonus` to noncombat damage dealt by `source`. -/
  | addNoncombatDamage (source : Option ObjectId) (bonus : Nat)
  /-- CR 616.1e / 614.1a: Multiplies damage dealt by `source` by `factor`. -/
  | multiplyDamage (source : Option ObjectId) (factor : Nat := 2)
  /-- CR 616.1e / 119: Modifies life gained by `player` (`amount * mult + add`). -/
  | modifyLifeGain (player : PlayerId) (add : Nat := 0) (mult : Nat := 1)
  /-- CR 616.1e / 111: Creates `extraCount` extra `extraToken`s alongside each token
  matching `triggerPred` created by `player`. -/
  | createExtraTokenWithFood (player : PlayerId) (extraToken : CardDef)
      (extraCount : Nat := 1) (triggerPred : ObjectPred := .hasSubtype (.literal .food))
  /-- CR 616.1e / 111: Replaces tokens matching `fromPred` created under `player`'s control with `newToken`. -/
  | artifactTokensBecome (player : PlayerId) (newToken : CardDef) (fromPred : ObjectPred := .hasType .artifact)
  /-- CR 616.1e / 111: Multiplies the number of tokens created under `player`'s control by `factor`. -/
  | multiplyTokenCreation (player : PlayerId) (factor : Nat := 2)
  /-- CR 616.1e / 122.1d: Removes a stun counter from `object` instead of untapping it. -/
  | stunCounterUntap (object : ObjectId)
deriving Inhabited, BEq

/-- Priority tier of a `ReplacementKind` under CR 616.1a–e. -/
def ReplacementKind.tier : ReplacementKind → ReplacementTier
  | .entersUnderControl .. => .control
  | .entersAsCopy .. => .copy
  | .entersAsCopyCreatureUntilEot .. => .copy
  | .declineEntersAsCopy _ => .copy
  | .entersBackFaceUp _ => .backFaceUp
  | .asEntersAttachAura .. => .auraHost
  | _ => .other

/-- A replacement effect specification (CR 614). -/
structure ReplacementSpec where
  id : ReplacementId
  source : Option ObjectId := none
  controller : Option PlayerId := none
  affectedPlayer : PlayerId := ⟨0⟩
  kind : ReplacementKind
  tier : ReplacementTier := kind.tier
deriving Inhabited, BEq

/-- The kind of prevention effect (CR 615). -/
inductive PreventionKind where
  /-- CR 615: Prevent all damage that would be dealt to `target`. -/
  | preventAllDamageToPermanent (target : ObjectId)
  /-- CR 615: Prevent all damage that would be dealt by `source`. -/
  | preventAllDamageFromSource (source : ObjectId)
  /-- CR 702.16e: Protection on `protectedObject` prevents all damage from `damageSource`. -/
  | protectionPreventDamage (protectedObject : ObjectId) (damageSource : ObjectId)
  /-- CR 702.16j: Protection from everything on `player` prevents all damage to `player`. -/
  | protectionFromEverythingPlayer (player : PlayerId)
  /-- CR 615: Prevent all damage that would be dealt to `player`. -/
  | preventAllDamageToPlayer (player : PlayerId)
  /-- CR 122.1c: Shield counter on `object` prevents damage that would be dealt to it and removes a shield counter. -/
  | shieldCounterPreventDamage (object : ObjectId)
  /-- CR 615.7: Prevent the next `amount` damage that would be dealt to `target`. -/
  | preventNextDamageToPermanent (target : ObjectId) (amount : Nat)
  /-- CR 615.7: Prevent the next `amount` damage that would be dealt to `player`. -/
  | preventNextDamageToPlayer (player : PlayerId) (amount : Nat)
deriving Inhabited, BEq

/-- A prevention effect specification (CR 615). -/
structure PreventionSpec where
  id : ReplacementId
  source : Option ObjectId := none
  controller : Option PlayerId := none
  affectedPlayer : PlayerId := ⟨0⟩
  kind : PreventionKind
deriving Inhabited, BEq

/-- Unified replacement or prevention effect (CR 614–616). -/
inductive ReplacementOrPrevention where
  | replacement (spec : ReplacementSpec)
  | prevention (spec : PreventionSpec)
deriving Inhabited, BEq

/-- Priority tier of a replacement or prevention effect under CR 616.1a–e. -/
def ReplacementOrPrevention.tier : ReplacementOrPrevention → ReplacementTier
  | .replacement s => s.tier
  | .prevention _ => .other

/-- The `ReplacementId` of a `ReplacementOrPrevention` effect (CR 614.5). -/
def ReplacementOrPrevention.replacementId : ReplacementOrPrevention → ReplacementId
  | .replacement s => s.id
  | .prevention s => s.id

/-- An applicable replacement or prevention effect candidate in the CR 616.1 loop. -/
structure ReplacementCandidate where
  id : ReplacementId
  spec : ReplacementOrPrevention
  affectedPlayer : PlayerId
  tier : ReplacementTier := spec.tier
deriving Inhabited, BEq

/-- Construct a `ReplacementCandidate` from a `ReplacementOrPrevention` (CR 616.1). -/
def ReplacementOrPrevention.toCandidate : ReplacementOrPrevention → ReplacementCandidate
  | .replacement s => { id := s.id, spec := .replacement s, affectedPlayer := s.affectedPlayer, tier := s.tier }
  | .prevention s => { id := s.id, spec := .prevention s, affectedPlayer := s.affectedPlayer, tier := .other }

/-- Duration of a continuous effect (CR 611.2a–b / 514.2). -/
inductive EffectDuration where
  /-- Ends in the cleanup step of the current turn (CR 514.2 / 703.4p). -/
  | untilEndOfTurn
  /-- Ends at the end of the combat phase (CR 511.2). -/
  | untilEndOfCombat
  /-- Ends at the end of step or phase `s` (CR 500.5). -/
  | untilEndOfStepOrPhase (s : StepOrPhase)
  /-- Expires as step or phase `s` begins (CR 500.4). -/
  | untilStepOrPhase (s : StepOrPhase)
  /-- Expires as `p`'s next turn begins (CR 611.2a). -/
  | untilNextTurnOf (p : PlayerId)
  /-- Ends in cleanup of `p`'s first turn that began after creation (CR 611.2a). -/
  | untilEndOfNextTurnOf (p : PlayerId)
  /-- Lasts for as long as `src` remains on the battlefield (CR 611.2b / 702.26f). -/
  | whileSourceOnBattlefield (src : ObjectId)
  /-- Lasts for as long as `src` remains tapped on the battlefield (CR 611.2b). -/
  | whileTapped (src : ObjectId)
  /-- Lasts until `src` leaves the battlefield (CR 611.2a / 702.26d). Unlike
  `.whileSourceOnBattlefield`, phasing `src` out does not end or suppress it. -/
  | untilSourceLeaves (src : ObjectId)
  /-- Lasts for as long as `src` has at least one `k` counter (CR 611.2b). -/
  | whileSourceHasCounter (src : ObjectId) (k : CounterKind)
  /-- Lasts for as long as `controller` controls `src` on the battlefield (CR 611.2b). -/
  | whileControlledBy (src : ObjectId) (controller : PlayerId)
  /-- Lasts for as long as `obj` remains in `z` (CR 611.2b / 400.7). -/
  | whileInZone (obj : ObjectId) (z : Zone)
  /-- Lasts indefinitely (until the affected object leaves its zone, CR 400.7 / 611.2a). -/
  | indefinite
deriving DecidableEq, Inhabited, BEq

/-- Whether this duration is a resolving-effect timed or `untilSourceLeaves`
duration whose affected set is locked in when created (CR 611.2b–c / 702.26b,d,e). -/
def EffectDuration.isTimedResolvingDuration : EffectDuration → Bool
  | .untilEndOfTurn | .untilEndOfCombat | .untilEndOfStepOrPhase _ | .untilStepOrPhase _
  | .untilNextTurnOf _ | .untilEndOfNextTurnOf _ | .untilSourceLeaves _ => true
  | .whileSourceOnBattlefield _ | .whileTapped _ | .whileSourceHasCounter _ _
  | .whileControlledBy _ _ | .whileInZone _ _ | .indefinite => false

/-- Whether this duration ends in the cleanup step of the current turn (CR 514.2). -/
@[inline] def EffectDuration.endsAtCleanup : EffectDuration → Bool
  | .untilEndOfTurn => true
  | _ => false

/-- Closed-data scope of a layered continuous effect (CR 611.2c / 611.3). -/
inductive ObjectScope where
  /-- Specific object(s) locked in when the effect was created (CR 611.2c). -/
  | objects (ids : Array ObjectId)
  /-- Creatures controlled by `p` (CR 611.3). -/
  | creaturesControlledBy (p : PlayerId)
  /-- Creatures without keywords `k` (CR 611.3). -/
  | creaturesWithout (k : Array KeywordAbility)
  /-- Permanents of subtype `s` controlled by `p` (CR 611.3). -/
  | permanentsOfSubtype (p : PlayerId) (s : CardSubtype)
deriving Inhabited, BEq

/-- Abilities added by a Layer 6 effect (CR 613.1f). -/
structure AbilitySet where
  keywords : Array KeywordAbility := #[]
  firstStrikeOnYourTurn : Bool := false
  staticAbilities : Array StaticAbility := #[]
  triggeredAbilities : Array TriggeredAbility := #[]
  activatedAbilities : Array ActivatedAbility := #[]
  ironFistTapGrants : Nat := 0
deriving Inhabited, BEq

/-- Abilities removed by a Layer 6 effect (CR 613.1f). -/
inductive AbilityRemoval where
  | none
  | all
  | loseIndestructible
deriving DecidableEq, Inhabited, BEq

/-- Layer 7a characteristic-defining ability or dynamic P/T effect (CR 604.3 / 613.4a). -/
inductive PtCda where
  | cardsInHandPower
  | pumpPerArtifact
deriving DecidableEq, Inhabited, BEq

/-- Layered characteristic-modifying effect in CR 613.1 / 613.4 order. -/
inductive LayerEffect where
  | copy (values : CardDef)                                            -- Layer 1 (CR 613.1a / 707)
  | control (p : PlayerId)                                             -- Layer 2 (CR 613.1b)
  | text (change : TextChange)                                         -- Layer 3 (CR 613.1c / 612)
  | types (mode : SetOrAdd) (types : Array CardType)
      (subtypes : Array CardSubtype) (supertypes : Array Supertype)
      (removeTypes : Array CardType := #[])
      (removeSubtypes : Array CardSubtype := #[])
      (removeSupertypes : Array Supertype := #[])                      -- Layer 4 (CR 613.1d)
  | colors (mode : SetOrAdd) (colors : ColorSet)
      (removeColors : ColorSet := ColorSet.empty)                      -- Layer 5 (CR 613.1e)
  | abilities (add : AbilitySet) (remove : AbilityRemoval)             -- Layer 6 (CR 613.1f)
  | ptCda (cda : PtCda)                                                -- Layer 7a–7c dynamic P/T (CR 613.4a–c)
  | ptSet (power toughness : Int)                                      -- Layer 7b (CR 613.4b)
  | ptModify (power toughness : Int)                                   -- Layer 7c (CR 613.4c)
  | ptSwitch                                                           -- Layer 7d (CR 613.4d)
deriving Inhabited, BEq

/-- Continuous rule or cost/restriction effect affecting a player (CR 611.2c / 613.11). -/
inductive PlayerRule where
  | additionalLands (n : Nat := 1)
  | protectionFromEverything
  | lifeCantChange
  | lifeLocked
  | cantCastSpells
  | typeSpellCostLess (cardType : CardType) (n : Nat)
  | supertypeSpellCostLess (supertype : Supertype) (n : Nat)
  | jaceLoyaltyAtInstantSpeed
  | legendRuleOff
  | mountainExtraRed (n : Nat := 1)
  | nextSpellCantBeCountered
  | nextSpellHasKeyword (filter : ObjectPred) (kw : KeywordAbility)
  | cantAttackJaces (jaceController : PlayerId)
  | cantAttackPlayer (target : Option PlayerId := none)
  | assignCombatDamageEqualToughness
  | pendingFreeRGCreature
  | controlsPlayer (controlled : PlayerId) (onNextTurn : Bool := false)
  | protectionFrom (quality : ProtectionQuality) (sourceId? : Option ObjectId := none)
      (controller? : Option PlayerId := none)
  | hexproof (from? : Option QualityFilter := none) (sourceId? : Option ObjectId := none)
      (controller? : Option PlayerId := none)
  | maxHandSize (limit? : Option Nat)
deriving Inhabited, BEq

/-- Continuous rule or restriction effect affecting game rules or objects (CR 611.2c / 613.11). -/
inductive GameRule where
  | creaturesWithoutFlyingCantBlock
  | powerUpsForbidden
  | cantUntap (object : ObjectId) (source : ObjectId)
  | cantBeBlockedByPlayer (object : ObjectId) (player : PlayerId)
  | cantBeBlockedExceptByHaste (object : ObjectId)
  | cantBlock (object : ObjectId)
  | goaded (object : ObjectId) (goader : PlayerId)
  | cantAttackPlayer (object : ObjectId) (protectedPlayer : PlayerId)
      (protectPlaneswalkers : Bool := false)
      (includePlayer : Bool := true)
      (planeswalkerPred? : Option ObjectPred := none)
  | cantAttackPlayerMatching (controller : PlayerId)
      (attackerPred : ObjectPred) (protectedPlayer : PlayerId)
      (protectPlaneswalkers : Bool := false)
      (includePlayer : Bool := true)
      (planeswalkerPred? : Option ObjectPred := none)
      (attackerController? : Option PlayerId := none)
  | cantActivateLoyaltyAbilities
  | uncounterable (object : ObjectId)
  | commandEmblem (object : ObjectId)
  | extraTrigger (object : ObjectId) (extra : Nat)
deriving Inhabited, BEq

/-- Continuous permission to play or cast an object or spend mana on it (CR 611.2 / 701.18). -/
inductive PlayPermissionSpec where
  | playFromExile (object : ObjectId) (perm : PlayPermission)
  | flashback (object : ObjectId)
  | colorlessGrant (object : ObjectId) (card : ObjectId)
deriving Inhabited, BEq

/-- Specification of a continuous effect (CR 611 / 613). -/
inductive ContinuousEffectSpec where
  | layered (scope : ObjectScope) (e : LayerEffect) (d : EffectDuration)
  | playerRule (p : PlayerId) (r : PlayerRule) (d : EffectDuration)
  | gameRule (r : GameRule) (d : EffectDuration)
  | replacement (r : ReplacementSpec) (d : EffectDuration := .untilEndOfTurn)
  | prevention (r : PreventionSpec) (d : EffectDuration := .untilEndOfTurn)
  | permission (p : Option PlayerId) (r : PlayPermissionSpec) (d : EffectDuration)
deriving Inhabited, BEq

abbrev ContinuousEffect := ContinuousEffectSpec

namespace ContinuousEffectSpec

/-- `object` gets `power`/`toughness` until end of turn (CR 611.2 / 613.4c). -/
@[inline] def pump (object : ObjectId) (power toughness : Int) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.ptModify power toughness) .untilEndOfTurn

/-- `object` gets `power`/`toughness` until `player`'s next turn (CR 611.2 / 613.4c). -/
@[inline] def untilTurnOfPump (object : ObjectId) (player : PlayerId) (power toughness : Int) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.ptModify power toughness) (.untilNextTurnOf player)

/-- `object` gets +1/+1 for each artifact its controller controls until end of turn (CR 611.2). -/
@[inline] def pumpPerArtifactUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.ptCda .pumpPerArtifact) .untilEndOfTurn

/-- `object` gains `keywords` until end of turn (CR 611.2 / 613.1f). -/
@[inline] def keywordsUntilEot (object : ObjectId) (keywords : Array KeywordAbility) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.abilities { keywords := keywords } .none) .untilEndOfTurn

/-- `object` can't be blocked this turn (CR 509.1b / 611.2 / 613.1f). -/
@[inline] def cantBeBlockedUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.abilities { staticAbilities := #[.cantBeBlocked] } .none) .untilEndOfTurn

/-- `object` has first strike as long as it's its controller's turn (CR 611.2 / 613.1f). -/
@[inline] def firstStrikeOnYourTurn (object : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.abilities { firstStrikeOnYourTurn := true } .none) .untilEndOfTurn

/-- `object` loses indestructible until end of turn (CR 611.2 / 613.1f). -/
@[inline] def loseIndestructibleUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.abilities {} .loseIndestructible) .untilEndOfTurn

/-- If `object` would die this turn, exile it instead (CR 611.2 / 614.1a). -/
@[inline] def exileIfDiesUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  .replacement
    { id := { kind := .untilEotExileIfDies, object := some object }
      source := some object
      kind := .exileInsteadOfGraveyard (some object) false }
    .untilEndOfTurn

/-- `object` has base power and toughness `pt` until end of turn (CR 611.2 / 613.4b). -/
@[inline] def setBasePTUntilEot (object : ObjectId) (pt : Int × Int) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.ptSet pt.1 pt.2) .untilEndOfTurn

/-- `object`'s power and toughness are each equal to cards in its controller's hand until end of turn (CR 611.2 / 613.4a). -/
@[inline] def cardsInHandPowerUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.ptCda .cardsInHandPower) .untilEndOfTurn

/-- `object` becomes a creature in addition to its other types (CR 611.2 / 613.1d). -/
@[inline] def additionalCreature (object : ObjectId) (untilEot : Bool := false) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.types .add #[.creature] #[] #[])
    (if untilEot then .untilEndOfTurn else .indefinite)

/-- `object` becomes an artifact in addition to its other types until end of turn (CR 611.2 / 613.1d). -/
@[inline] def additionalArtifactUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.types .add #[.artifact] #[] #[]) .untilEndOfTurn

/-- `object` gains `subtype` in addition to its other types (CR 611.2 / 613.1d). -/
@[inline] def additionalSubtype (object : ObjectId) (subtype : CardSubtype) (dedup : Bool := false) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.types (if dedup then .addDedup else .add) #[] #[subtype] #[]) .indefinite

/-- `object`'s creature types are replaced by `subtypes` until end of turn (CR 611.2 / 613.1d). -/
@[inline] def replacedCreatureTypesUntilEot (object : ObjectId) (subtypes : Array CardSubtype) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.types .setAndKeepNoncreatureSubtypes #[] subtypes #[]) .untilEndOfTurn

/-- `object` is a Food artifact and loses all other card types and subtypes (CR 611.2 / 613.1d). -/
@[inline] def onlyFoodArtifact (object : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.types .set #[.artifact] #[.food] #[]) .indefinite

/-- `object` is an artifact and not a creature (CR 611.2 / 613.1d). -/
@[inline] def returnedAsArtifact (object : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.types .add #[.artifact] #[] #[] #[.creature]) .indefinite

/-- `object` isn't a creature (CR 611.2 / 702.176). -/
@[inline] def notACreature (object : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.types .add #[] #[] #[] #[.creature]) .indefinite

/-- `object` gains static ability `ability` (CR 611.2 / 613.1f). -/
@[inline] def grantedStatic (object : ObjectId) (ability : StaticAbility) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.abilities { staticAbilities := #[ability] } .none) .indefinite

/-- `object` gains triggered ability `ability` (CR 611.2 / 613.1f). -/
@[inline] def grantedTriggered (object : ObjectId) (ability : TriggeredAbility) (untilEot : Bool := false) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.abilities { triggeredAbilities := #[ability] } .none)
    (if untilEot then .untilEndOfTurn else .indefinite)

/-- `object` gains Iron Fist tap ability `n` times until end of turn (CR 611.2 / 613.1f). -/
@[inline] def ironFistTapUntilEot (object : ObjectId) (n : Nat := 1) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.abilities { ironFistTapGrants := n } .none) .untilEndOfTurn

/-- `object` gains combat-damage-creates-Treasure trigger until end of turn (CR 611.2 / 613.1f). -/
@[inline] def combatDamageCreatesTreasureUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  grantedTriggered object
    (TriggeredAbility.mkTrigger .thisDealsCombatDamageToPlayer (Effect.triggerCreateTokens .treasure 1)) true

/-- `object` loses all abilities until end of turn (CR 611.2 / 613.1f). -/
@[inline] def losesAbilitiesUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.abilities {} .all) .untilEndOfTurn

/-- `object` loses all abilities for as long as `source` remains on the battlefield (CR 611.2b / 613.1f). -/
@[inline] def losesAbilitiesWhileSource (object : ObjectId) (source : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.abilities {} .all) (.whileSourceOnBattlefield source)

/-- `object` has hexproof for as long as `source` remains on the battlefield (CR 611.2b / 613.1f). -/
@[inline] def hexproofWhileSource (object : ObjectId) (source : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.abilities { keywords := #[Keyword.hexproof] } .none) (.whileSourceOnBattlefield source)

/-- Prevent all damage that would be dealt by `object` for as long as `source` remains on the battlefield (CR 611.2b / 615). -/
@[inline] def preventDamageWhileSource (object : ObjectId) (source : ObjectId) : ContinuousEffectSpec :=
  .prevention
    { id := { kind := .preventDamageGrantedBy, object := some object, grantor := some source }
      source := some source
      kind := .preventAllDamageFromSource object }
    (.whileSourceOnBattlefield source)

/-- `object` doesn't untap during its controller's untap step for as long as `source` remains on the battlefield (CR 611.2b). -/
@[inline] def cantUntapWhileSource (object : ObjectId) (source : ObjectId) : ContinuousEffectSpec :=
  .gameRule (.cantUntap object source) (.whileSourceOnBattlefield source)

/-- `player`'s creatures can't block `object` this turn (CR 611.2). -/
@[inline] def cantBeBlockedByPlayerUntilEot (object : ObjectId) (player : PlayerId) : ContinuousEffectSpec :=
  .gameRule (.cantBeBlockedByPlayer object player) .untilEndOfTurn

/-- `object` can't be blocked except by creatures with haste this turn (CR 611.2). -/
@[inline] def cantBeBlockedExceptByHasteUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  .gameRule (.cantBeBlockedExceptByHaste object) .untilEndOfTurn

/-- `object` can't block this turn (CR 611.2). -/
@[inline] def cantBlockUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  .gameRule (.cantBlock object) .untilEndOfTurn

/-- `object` gains `{T}: Add {C}{C}` until `card` is cast from exile (CR 611.2, ruling 729). -/
@[inline] def colorlessGrantUntilCast (object : ObjectId) (card : ObjectId) : ContinuousEffectSpec :=
  .permission none (.colorlessGrant object card) .indefinite

/-- `object` gains flashback until end of turn (CR 611.2). -/
@[inline] def flashbackUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  .permission none (.flashback object) .untilEndOfTurn

/-- If `object` would be put into a graveyard from the stack, exile it instead (CR 611.2 / 614.1a). -/
@[inline] def exileInstantSorceryInstead (object : ObjectId) : ContinuousEffectSpec :=
  .replacement
    { id := { kind := .exileInstantSorceryInstead, object := some object }
      source := some object
      kind := .exileInsteadOfGraveyard (some object) false }
    (.whileInZone object .stack)

/-- `object` can't be countered as a spell (CR 611.2). -/
@[inline] def uncounterableThisCast (object : ObjectId) : ContinuousEffectSpec :=
  .gameRule (.uncounterable object) (.whileInZone object .stack)

/-- `object` may be played from exile under `perm` with duration `d` (CR 611.2 / 701.18). -/
@[inline] def playPermission (object : ObjectId) (perm : PlayPermission)
    (turnEnds : Nat := 1)
    (d : EffectDuration :=
      if perm.fromAdventure || perm.whileExiled || turnEnds == 0 then .whileInZone object .exile
      else if turnEnds >= 2 then .untilEndOfNextTurnOf perm.player
      else .untilEndOfTurn) : ContinuousEffectSpec :=
  .permission (some perm.player) (.playFromExile object perm) d

/-- `object` (an emblem) lasts until `player`'s next turn (CR 611.2). -/
@[inline] def commandEmblemUntilTurnOf (object : ObjectId) (player : PlayerId) : ContinuousEffectSpec :=
  .gameRule (.commandEmblem object) (.untilNextTurnOf player)

/-- `object` becomes a copy with `printed` characteristics (CR 611.2, 707 / 613.1a). -/
@[inline] def copy (object : ObjectId) (printed : CardDef)
    (untilEot : Bool := false) (untilNextTurn : Bool := false)
    (untilSourceLeaves : Option ObjectId := none)
    (nextTurnOf : Option PlayerId := none) : ContinuousEffectSpec :=
  let d : EffectDuration :=
    match untilSourceLeaves with
    | some src => .untilSourceLeaves src
    | none =>
      if untilEot then .untilEndOfTurn
      else if untilNextTurn then
        match nextTurnOf with
        | some p => .untilNextTurnOf p
        | none => .untilEndOfTurn
      else .indefinite
  .layered (.objects #[object]) (.copy printed) d

/-- `controller` gains control of `object` (CR 611.2 / 613.1b). -/
@[inline] def control (object : ObjectId) (controller : PlayerId)
    (untilEot : Bool := false) (turnEndsLeft : Nat := 0)
    (untilSourceLeaves : Option ObjectId := none) : ContinuousEffectSpec :=
  let d : EffectDuration :=
    match untilSourceLeaves with
    | some src => .untilSourceLeaves src
    | none =>
      if untilEot || turnEndsLeft == 1 then .untilEndOfTurn
      else if turnEndsLeft >= 2 then .untilEndOfNextTurnOf controller
      else .indefinite
  .layered (.objects #[object]) (.control controller) d

/-- `controller` gains control of `object` for as long as `source` remains on
the battlefield (CR 611.2b / 613.1b / 702.26f). -/
@[inline] def controlWhileSource (object : ObjectId) (controller : PlayerId)
    (source : ObjectId) : ContinuousEffectSpec :=
  .layered (.objects #[object]) (.control controller) (.whileSourceOnBattlefield source)

/-- `player` may play `n` additional lands this turn (CR 611.2). -/
@[inline] def additionalLandsThisTurn (player : PlayerId) (n : Nat := 1) : ContinuousEffectSpec :=
  .playerRule player (.additionalLands n) .untilEndOfTurn

/-- `player` has protection from everything until their next turn (CR 611.2 / 702.16j). -/
@[inline] def protectionFromEverything (player : PlayerId) : ContinuousEffectSpec :=
  .playerRule player .protectionFromEverything (.untilNextTurnOf player)

/-- `player`'s life total can't change until their next turn (CR 611.2). -/
@[inline] def lifeCantChange (player : PlayerId) : ContinuousEffectSpec :=
  .playerRule player .lifeCantChange (.untilNextTurnOf player)

/-- `player`'s life total can't change this turn (CR 611.2). -/
@[inline] def lifeLocked (player : PlayerId) : ContinuousEffectSpec :=
  .playerRule player .lifeLocked .untilEndOfTurn

/-- Spells of `cardType` `player` casts cost `n` less this turn (CR 611.2). -/
@[inline] def typeSpellCostLessThisTurn (player : PlayerId) (cardType : CardType) (n : Nat) : ContinuousEffectSpec :=
  .playerRule player (.typeSpellCostLess cardType n) .untilEndOfTurn

/-- Spells of `supertype` `player` casts cost `n` less this turn (CR 611.2). -/
@[inline] def supertypeSpellCostLessThisTurn (player : PlayerId) (supertype : Supertype) (n : Nat) : ContinuousEffectSpec :=
  .playerRule player (.supertypeSpellCostLess supertype n) .untilEndOfTurn

/-- `player` may activate loyalty abilities of Jace planeswalkers at instant speed this turn (CR 611.2). -/
@[inline] def jaceLoyaltyAtInstantSpeedThisTurn (player : PlayerId) : ContinuousEffectSpec :=
  .playerRule player .jaceLoyaltyAtInstantSpeed .untilEndOfTurn

/-- The "legend rule" doesn't apply to permanents `player` controls this turn (CR 611.2). -/
@[inline] def legendRuleOffThisTurn (player : PlayerId) : ContinuousEffectSpec :=
  .playerRule player .legendRuleOff .untilEndOfTurn

/-- Whenever `player` taps a Mountain for mana this turn, add an additional {R} (CR 611.2). -/
@[inline] def mountainExtraRedThisTurn (player : PlayerId) (n : Nat := 1) : ContinuousEffectSpec :=
  .playerRule player (.mountainExtraRed n) .untilEndOfTurn

/-- The next spell `player` casts this turn can't be countered (CR 611.2). -/
@[inline] def nextSpellCantBeCounteredThisTurn (player : PlayerId) : ContinuousEffectSpec :=
  .playerRule player .nextSpellCantBeCountered .untilEndOfTurn

/-- `player`'s creatures can't attack Jace planeswalkers `jaceController` controls this turn (CR 611.2). -/
@[inline] def cantAttackJacesThisTurn (player jaceController : PlayerId) : ContinuousEffectSpec :=
  .playerRule player (.cantAttackJaces jaceController) .untilEndOfTurn

/-- Creatures without flying can't block this turn (CR 611.2). -/
@[inline] def creaturesWithoutFlyingCantBlockUntilEot : ContinuousEffectSpec :=
  .gameRule .creaturesWithoutFlyingCantBlock .untilEndOfTurn

/-- Creatures `player` controls assign combat damage equal to their toughness this turn (CR 611.2). -/
@[inline] def assignCombatDamageEqualToughnessUntilEot (player : PlayerId) : ContinuousEffectSpec :=
  .playerRule player .assignCombatDamageEqualToughness .untilEndOfTurn

/-- The next red or green creature spell `player` casts this turn costs {0} (CR 611.2). -/
@[inline] def pendingFreeRGCreatureThisTurn (player : PlayerId) : ContinuousEffectSpec :=
  .playerRule player .pendingFreeRGCreature .untilEndOfTurn

/-- `controller` controls `controlled` during their turn (CR 611.2, 724). -/
@[inline] def playerControl (controller controlled : PlayerId) (onNextTurn : Bool := false) : ContinuousEffectSpec :=
  .playerRule controller (.controlsPlayer controlled onNextTurn)
    (if onNextTurn then .indefinite else .untilEndOfTurn)

/-- Creatures can't get +X/+Y from spells or abilities this turn (CR 611.2). -/
@[inline] def powerUpsForbiddenThisTurn : ContinuousEffectSpec :=
  .gameRule .powerUpsForbidden .untilEndOfTurn

/-- Duration of this continuous effect specification (CR 611.2). -/
def duration : ContinuousEffectSpec → EffectDuration
  | .layered _ _ d => d
  | .playerRule _ _ d => d
  | .gameRule _ d => d
  | .replacement _ d => d
  | .prevention _ d => d
  | .permission _ _ d => d

end ContinuousEffectSpec

/-- Continuous-effect creation and expiration events (CR 611). -/
inductive ContinuousEffectEvent where
  | created (id : EffectId) (spec : ContinuousEffectSpec)
  | expired (id : EffectId) (spec? : Option ContinuousEffectSpec := none)
deriving Inhabited, BEq

/-- Who or what receives or loses counters (CR 122.1). Players store all
counters, including poison counters (CR 122.1f), in `Player.counters`. -/
inductive CounterTarget where
  | object (o : EventObject)
  | player (p : PlayerId)
deriving Inhabited, BEq

/-- Whether counters are put on or removed from a target (CR 122.1). -/
inductive CounterDelta where
  | put (count : Nat)
  | removed (count : Nat)
deriving DecidableEq, Inhabited, BEq

/-- Permanent status, counter, attachment, control, and designation events
(CR 110.5, 122, 701.3, 701.26, 702.26, 708, 712). -/
inductive PermanentEvent where
  | tapped (object : EventObject) (duringControllersTurn : Bool := false)    -- 701.26a
  | untapped (object : EventObject)                                          -- 701.26b
  | phasedOut (object : EventObject) (indirectly : Bool := false)            -- 702.26b / 702.26g
  | phasedIn (object : EventObject) (indirectly : Bool := false)             -- 702.26c / 702.26g
  | transformed (object : EventObject) (nowBackFace : Bool)                  -- 701.27a / 712.15
  | turnedFaceUp (object : EventObject)                                      -- 116.2b / 708.8
  | turnedFaceDown (object : EventObject)                                    -- 708.2
  | counters
      (target : CounterTarget)
      (kind : CounterKind)
      (delta : CounterDelta)
      (actor : Option PlayerId := none)                                      -- 122.1
  | attached (attachment : EventObject) (host : ObjectId)
      (previous : Option ObjectId := none)                                   -- 701.3a / 303.4 / 301.5
  | unattached (attachment : EventObject) (fromHost : ObjectId)              -- 701.3d / 704.5n / 704.5p
  | designation (object : EventObject) (d : PermanentDesignation) (gained : Bool)
  | exerted (object : EventObject) (actor : PlayerId)                        -- 701.43a
  | exertCleared (object : EventObject) (player : PlayerId)                  -- 701.43a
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
deriving Inhabited, BEq

/-- Damage facts and damage results (CR 120.3 / 120.4b). -/
inductive DamageEvent where
  /-- The fact that damage was dealt (CR 120.2 / 120.4b). Marked damage, life
  loss, loyalty removal, and poison are recorded in the accompanying result
  events. -/
  | dealt (packets : Array DamagePacket)
  /-- Result of damage to a creature (CR 120.3e): damage marked on `object`. -/
  | marked (object : ObjectId) (amount : Nat)
  /-- Result of cleanup (CR 514.2 / 703.4p) or regeneration (CR 701.19a): clears
  marked damage on `objects`. -/
  | markedCleared (objects : Array ObjectId)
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
or damage (CR 104, 106.4, 500.5, 701.4, 701.20–25, 701.34, 701.54, 702.131, 726, 800.4a). -/
inductive PlayerEvent where
  /-- `player` added `units` of mana to their mana pool (CR 106.4). -/
  | manaAdded (player : PlayerId) (units : Array ManaUnit)
  /-- `player` spent `units` of mana for `forObject` (CR 118.3 / 601.2h). -/
  | manaSpent (player : PlayerId) (units : Array ManaUnit) (forObject : Option ObjectId)
  /-- `player`'s mana pool emptied (CR 500.5 / 703.4q). `units` is the mana
  that was in the pool; `keptColorless` is true when unspent mana became
  colorless instead of emptying. -/
  | manaEmptied (player : PlayerId) (units : Array ManaUnit := #[]) (keptColorless : Bool := false)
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
  /-- The Ring tempted `player` at `stage` with `bearer` (CR 701.54). -/
  | ringTempted (player : PlayerId) (bearer : Option ObjectId) (stage : Nat)
  /-- `player` beheld `quality` (CR 701.4). Later zone changes do not undo it. -/
  | beheld (player : PlayerId) (quality : CardSubtype)
  /-- `player` chose to have The Sensational She-Hulk deal damage. Once each turn. -/
  | sheHulkDealtDamage (player : PlayerId)
  /-- `player` chose the optional once-each-turn action of `source` (MSH 69). -/
  | optionalOnceActed (player : PlayerId) (source : ObjectId)
  /-- `player` attempted to draw a card from an empty library (CR 121.4 / 704.5b). -/
  | drawFromEmptyAttempted (player : PlayerId)
  /-- `player` became the monarch (CR 726). -/
  | becameMonarch (player : PlayerId) (previous : Option PlayerId := none)
  /-- `player` gained lasting designation `d` (CR 702.131). -/
  | gainedDesignation (player : PlayerId) (d : PlayerDesignation)
  /-- `player` faced a dilemma by choosing modes for a modal spell or ability (CR 700.17). -/
  | facedDilemma (player : PlayerId)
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
      (followedByMain : Bool := false) (untapAttackedAtStart : Bool := false) -- 500.8
  | extraStepAdded (step : Step) (anchor : StepAnchor)            -- 500.9
  /-- A departed player (and their entire team, if any) would have begun a turn here (CR 702.26m–n / 800.4j). -/
  | departedTurnSkipped (player : PlayerId)
deriving Inhabited, BEq

/-- One queued extra turn entry on `Game.extraTurns` (CR 500.7 / 800.4a). -/
structure QueuedExtraTurn where
  player : PlayerId
  cause : EventCause
  rule? : Option RuleModification := none
deriving Inhabited, BEq

/-- How a spell was proposed to be cast (CR 601.2a). -/
inductive CastWay where
  | normal
  | alternative (name : String)          -- flashback, sneak, impending, prepare, miracle, cascade, free copy, etc.
deriving DecidableEq, Inhabited, BEq

/-- An additional or alternative cost choice recorded during announcement (CR 601.2b). -/
inductive AdditionalCostChoice where
  | kicker
  | multikicker (times : Nat)
  | squad (times : Nat)
  | replicate (times : Nat)
  | morph
  | gift (recipient : PlayerId)
  | teamwork (tapped : Array ObjectId)
  | behold (chosen : ObjectId)
  | sacrifice (sacrificed : ObjectId)
  | discard (discarded : ObjectId)
  | impending (timeCounters : Nat)
  | sneak (returned : ObjectId) (attackTarget : Option AttackTarget := none)
  | beamMeUp (returned : ObjectId)
  | genericMana (amount : Nat)
deriving DecidableEq, Inhabited, BEq

/-- Whether an activated ability is a non-mana or mana ability (CR 602.2b / 605.3b). -/
inductive ActivationKind where
  | nonMana (loyalty : Option Int) (equip : Bool) (powerUp : Bool) (boast : Bool)
      (abilityIdx : Option Nat := none) (exhaust : Bool := false)
  | mana (abilityIdx : Option Nat := none) (powerUp : Bool := false) (exhaust : Bool := false)
deriving DecidableEq, Inhabited, BEq

def ActivationKind.abilityIdx? : ActivationKind → Option Nat
  | .nonMana _ _ _ _ idx _ => idx
  | .mana idx _ _ => idx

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
  lastKnownPower : Option Int := none
  lastKnownToughness : Option Int := none
  triggerCauseId : Option ObjectId := none
  triggerCauseIds : Array ObjectId := #[]
  triggerCauseController : Option PlayerId := none
  triggerCausePower : Option Int := none
  triggerCauseStatus : Option Status := none
deriving Inhabited, BEq

/-- Triggered ability queueing and stack placement events (CR 603.2 / 603.3). -/
inductive TriggerQueueEvent where
  | triggered (source : EventObject) (controller : PlayerId) (ability : TriggeredAbility)
      (origin : BatchId)                                                            -- 603.2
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

/-- One batch of identical tokens in a proposed token-creation event, tracked
through the CR 616.1 replacement loop. -/
structure ProposedTokenBatch where
  controller : PlayerId
  printed : CardDef
  count : Nat := 1
  tapped : Bool := false
  attacking : Bool := false
  attackingTarget : Option AttackTarget := none
  extraCounters : CounterBag := #[]
  cause : Option EventCause := none
  isBonus : Bool := false
deriving Inhabited, BEq

/-- One pending graveyard move determined during a single CR 704.3 state-based
action check (`checkSBACounted`). -/
structure SbaGraveyardMove where
  objectId : ObjectId
  reason : String
  verb : Option ZoneVerb := none
  actor : Option PlayerId := none
  sba : StateBasedAction
deriving Inhabited, BEq

/-- How `Game.logPutCounterDelta` formats the post-replacement log for `kind`
counters put on a permanent. -/
inductive PutCounterLog where
  /-- `"A(n) <kind> counter is put on <name>"` / `"<k> <kind> counters are put on <name>"`. -/
  | isPutOn
  /-- `"<name> gets a(n) <kind> counter"` / `"<name> gets <k> <kind> counters"`. -/
  | gets
  /-- `"<name> gets a(n) <kind> counter (<total>)"` / `"<name> gets <k> <kind> counters (<total>)"`. -/
  | getsWithTotal
  /-- `"<name> gets <k> <kind> counter(s)"`. -/
  | getsCount
  /-- `"<k> <kind> counter(s) are put on <name>"`. -/
  | countArePutOn
  /-- `"<player> puts a(n) <kind> counter on <name>"` / `"<player> puts <k> <kind> counters on <name>"`. -/
  | playerPutsOn (player : PlayerId)
  /-- `"<name> enters with a(n) <kind> counter"` / `"<name> enters with <k> <kind> counters"`. -/
  | entersWith
deriving DecidableEq, Inhabited, BEq

/-- Post-entry log mode for `Entering.enterBattlefieldBatch` once arrival on
`.battlefield` completes. -/
inductive PutBattlefieldEntryLog where
  | none
  | enters
  | entersTapped
  /-- `"<player> puts <name> onto the battlefield[ tapped]"` (`placeSearchedBatch`). -/
  | playerPuts (p : PlayerId)
deriving DecidableEq, Inhabited, BEq

/-- Mode of a generic pause-safe multi-object zone-move batch (`WorkStep.moveBatch`). -/
inductive MoveBatchKind where
  /-- Move each card into its owner's graveyard silently (`moveCardsToGraveyardLoop`). -/
  | toOwnerGraveyard
  /-- Move each card into its owner's graveyard and log arrival (`placeSearchedGraveyardLoop`). -/
  | searchedToOwnerGraveyard
  /-- Exile each card silently (`exileCardsLoop`). -/
  | exile
  /-- Exile each card from `p`'s graveyard as a cost with `actor := some p` (`exileZemoBoastCards`). -/
  | exileFromGraveyard (p : PlayerId)
  /-- Exile each card, link to `source`'s CR 607.2a `leaveTriggerExile`, and log (`exileSearchedLinkedLoop`). -/
  | exileLinked (p : PlayerId) (source : Option ObjectId)
  /-- Return each battlefield permanent to its owner's hand and log arrival (`returnPermanentsToHandLoop`). -/
  | returnPermanentToOwnerHand
  /-- Reveal each card, move to `p`'s hand, and log arrival (`placeSearchedHandLoop`). -/
  | searchedToHand (p : PlayerId)
  /-- Move each public/hand card to its owner's hand and log (`chooseCardsToHandLoop`). -/
  | chosenToOwnerHand (p : PlayerId)
  /-- Move up to `maxLeft` (optionally public-only) cards into `p`'s hand and log (`movePublicCardsToHandLoop`). -/
  | publicToHand (p : PlayerId) (maxLeft : Nat) (playerPutsStyle : Bool) (requirePublicZone : Bool := true)
  /-- Discard `(player, cardId)` pairs inside an open batch (`discardHandIdsLoop` / `discardMultiHandIdsLoop`). -/
  | discard (pairs : Array (PlayerId × ObjectId)) (logEach : Bool)
  /-- Return each creature on the battlefield owned by `p` to hand, log, and schedule Bird Soldiers (`returnOwnedCreaturesLoop`). -/
  | returnOwnedCreaturesForBirds (p : PlayerId) (srcId : Option ObjectId) (returnedCount : Nat := 0)
deriving Inhabited, BEq

/-- Deferred post-step continuation (`Continuations.runPostStep`) resumed after a CR 616.1
`Pending.chooseReplacement` pause finishes. -/
inductive PostStep where
  | enteredBattlefieldPutRestBottomRandom (p : PlayerId) (cardId : ObjectId)
      (rest : Array ObjectId) (cause : Option EventCause)
  | enteredBattlefieldSilent (cardId : ObjectId) (isLand : Bool := false)
      (log? : Option String := none)
  | returnedBattlefieldEndStep (cardId : ObjectId) (isLand : Bool)
  | returnedToBattlefield (cardId : ObjectId) (isLand : Bool)
  | shuffleThenGainLife (p : PlayerId) (life : Nat)
  | discardCleanupIds (p : PlayerId) (remainingIds : Array ObjectId)
      (justDiscarded : Option (ObjectId × PlayerId) := none)
  | beginDiscardCardsStep (players : Array PlayerId)
  | continueAfterDiscardStep (remaining : Array PlayerId) (samePlayer : Bool := false)
      (count : Nat := 1)
  | closeDiscardBatchStep
  | finishSurveilHandMove (p : PlayerId) (fromId : ObjectId) (cardName : String)
      (remainingGy : Array ObjectId) (cause : Option EventCause)
  | logPutsIntoHand (revealer : PlayerId) (fromId : ObjectId) (cardName : String)
  | logInfluenceThenScryTwo (sourceId : ObjectId) (beforeInfluence : Nat)
  | logCreatedTokensSummary (controller : PlayerId) (startEventIdx : Nat)
  | putRestOnBottomRandom (p : PlayerId) (rest : Array ObjectId) (cause : Option EventCause)
  | continueOpeningBegin (remainingIds : Array ObjectId)
  | resumeChooseModeAfterLeave (p : PlayerId)
  | resumeChooseTargetsAfterLeave (p : PlayerId)
  | resumeTriggerModesAfterLeave (p : PlayerId) (objectId : ObjectId)
      (minTotal maxTotal : Nat) (chosen : Array Nat)
  | resumeProposalCostAfterLeave (p : PlayerId) (savedP : Pending)
  | runAfterRandom (after : AfterRandom)
  | finishEndCombatPhase (remainingStackIds : Array ObjectId) (actor : PlayerId)
      (cause : EventCause) (sbaDone : Bool)
  | grantAdventureExilePermission (controller : PlayerId) (cardId : ObjectId)
      (cause : Option EventCause)
  | finishExileUntilSourceLeaves (sourceId : Option ObjectId) (fromId : ObjectId)
  | finishExileUntilNextEndStep (controller : PlayerId) (fromId : ObjectId) (cause : EventCause)
  | logGiftTreasureGiven (recipient : PlayerId)
  | resolveCascadeLoop (p : PlayerId) (maxMv : Nat) (cause : EventCause)
      (exiled : Array ObjectId := #[]) (pendingFromId : Option ObjectId := none)
  | exileUntilInstantOrSorceryLoop (victim controller : PlayerId)
      (cause : Option EventCause) (others : Array ObjectId := #[])
      (pendingFromId : Option ObjectId := none)
  | logExiledIfInExile (fromId : ObjectId) (msg : String)
  | recordCostSacrificedPower (abilityId : Option ObjectId) (fromId : ObjectId) (pw : Int)
  | logReturnedToHand (fromId : ObjectId) (to : PlayerId) (cardName : String)
  | finishBounceCost (p : PlayerId) (spellId : ObjectId) (choice : AdditionalCostChoice)
      (label : String) (cause : Option EventCause)
  | finishMoveToOwnerGraveyardLog (fromId : ObjectId) (fromZone : Zone) (owner : PlayerId)
      (cardName reason : String) (verb : Option ZoneVerb)
  | logPutOnOwnerLibrary (fromId : ObjectId) (owner : PlayerId) (cardName : String)
      (top : Bool) (msgOverride : Option String := none)
  | finishZemoBoastExileLogs (p : PlayerId) (sourceId : ObjectId) (preIds : Array ObjectId)
  | markNonManaCostPaid
  | moveIdsInOrderLoop (ids : Array ObjectId) (dest : Zone) (log : String)
      (cause : Option EventCause) (placedCount : Nat := 0)
      (prevMoved : Option (ObjectId × Zone) := none)
  | millOpponentsOnly (opponents : Array PlayerId) (n : Nat) (cause : Option EventCause)
  | gainLifePlayer (p : PlayerId) (amount : Nat) (cause : Option EventCause := none)
  | drawCardsPlayer (p : PlayerId) (amount : Nat) (cause : Option EventCause := none)
  | exileOpponentLibrariesLoop (remainingOpps : Array PlayerId)
      (curOpp : Option PlayerId := none) (curIds : Array ObjectId := #[])
      (movedAnyForCur : Bool := false) (pendingId : Option ObjectId := none)
  /-- Log `msg` only if `cardId` arrived in `owner`'s graveyard (CR 614.6); also
  used for the CR 303.4g stack-Aura graveyard log. -/
  | logDiscardIfInGraveyard (cardId : ObjectId) (owner : PlayerId) (msg : String)
  /-- Log `msg` only if some counter kind on `targetId` increased over `before`
  (CR 122.1 / 614.6). -/
  | logIfCountersIncreased (targetId : ObjectId) (before : CounterBag) (msg : String)
  | afterTriggerTargetsChosen
  | finishAbilityResolution (snap : EventObject) (controller : PlayerId)
      (sourceId : Option ObjectId) (sagaChapter : Option Nat)
      (ab? : Option TriggeredAbility) (alreadyResolved : Bool)
  | applyRiddlesToHandLoop (p : PlayerId) (remainingHand : Array ObjectId)
      (toGy : Array ObjectId)
  | finishInspectLibraryRest (p : PlayerId) (restSpec : RestPlacement)
      (rest : Array ObjectId) (cause : EventCause)
  | fightCreatures (srcId destId : ObjectId) (cause : Option EventCause := none)
deriving Inhabited, BEq

/-- Stage of `StateBasedActions.finishSbaSweep` across `Pending.chooseReplacement` pauses. -/
inductive SbaSweepStage where
  | counterAnnihilation (startIdx : Nat)
  | dyingCreatures
  | planeswalkersAndLegend
  | tokensOutside
  | copiesOutside
  | finalChapterSagas
  | illegalAttachments
deriving DecidableEq, Inhabited, BEq

/-- Stage of `ActivationCosts.finishActivationExtraCosts` across `Pending.chooseReplacement` pauses. -/
inductive ActivationExtraCostStage where
  | removeCounters
  | stunAndSacrifice
  | sacrificeAndExile
  | exileOnly
deriving DecidableEq, Inhabited, BEq

/-- Stage of `SacrificeDiscard.finishConniveDraws` across `Pending.chooseReplacement` pauses. -/
inductive ConniveDrawStage where
  | draws
  | discardOnly
deriving DecidableEq, Inhabited, BEq

/-- Stage of `Pumps.finishAmassOn` across `Pending.chooseReplacement` pauses. -/
inductive AmassStage where
  | putCounters
  | postCounters
deriving DecidableEq, Inhabited, BEq

/-- Stage of `Tokens.empowerJaceStep` across `Pending.chooseReplacement` pauses. -/
inductive EmpowerJaceStage where
  | initial
  | afterTokenCreate
  | afterPutCounters (prevLoyalty : Nat)
deriving DecidableEq, Inhabited, BEq

/-- Stage of `ResolutionHelpers.resumeFlickerLoop` across `Pending.chooseReplacement` pauses. -/
inductive FlickerStage where
  | beforeExileBatch
  | exileBatch
  | startReturnBatch
  | returnBatch
  | postReturn
deriving DecidableEq, Inhabited, BEq

/-- Sequential cost-payment stage of `Decisions.finishProposedSpellCosts`
across `Pending.chooseReplacement` pauses (CR 601.2h). -/
inductive ProposedSpellCostStage where
  | teamwork
  | behold
  | sneak
  | finalize
deriving DecidableEq, Inhabited, BEq

/-- Deferred library-bottoming or CR 704.5e copy cleanup run once a mid-resolution
proposed spell finishes casting (`becomeCast`) or is reversed (`reverseProposedSpell?`). -/
inductive PostCastCleanup where
  | cascadeBottom (caster : PlayerId) (cardId : ObjectId) (others : Array ObjectId)
  | grimaBottom (victim : PlayerId) (cardId : ObjectId) (others : Array ObjectId)
  | copyCeaseToExist (copyId : ObjectId)
  | lookedBottom (caster : PlayerId) (cardId : ObjectId) (allLooked : Array ObjectId)
deriving Inhabited, BEq

/-- Action boundary marker within a proposal slice so `reverseToProposalCheckpoint?`
can reverse or retain discrete mana abilities and cost actions as whole CR 734.1
actions. -/
inductive ProposalActionKind where
  | manaAbility (source : Option ObjectId := none)
  | costAction
deriving DecidableEq, Inhabited, BEq

/-- Final CR 608.2n / 608.2p / 608.3 step run when a resolving stack object's
`ContinuationFrame` completes all `Pending` and `resolveRandom` pauses. -/
inductive ResolutionFinish where
  | ability (objId : ObjectId) (snap : EventObject) (controller : PlayerId)
      (sourceId : Option ObjectId := none) (sagaChapter : Option Nat := none)
  | spell (entry : StackEntry) (snap : EventObject) (fromGy : Bool)
deriving Inhabited, BEq

/-- Structured mutation to a `StackEntry` identified by `objectId`. -/
inductive StackEntryChange where
  | skipOptionalSlot (slot : Nat)
  | targetsAnnounced (done : Bool)
  | lastKnownPT (power toughness : Option Int)
  | clearChosenModes
deriving Inhabited, BEq

/-- Execution context for the unified Phase-8 `Instruction` interpreter (CR 608.2). -/
structure InterpCtx where
  controller : PlayerId := ⟨0⟩
  sourceId : Option ObjectId := none
  sourceSnapshot : Option EventObject := none
  targets : Array Target := #[]
  targetSlots : Array (Array Target) := #[]
  targetSpec : TargetSpec := .none
  triggerSubjectId : Option ObjectId := none
  triggerSubjectIds : Array ObjectId := #[]
  triggerSubjectSnapshot : Option EventObject := none
  triggerPlayers : Array (TriggerPlayerRole × PlayerId) := #[]
  chosenX : Nat := 0
  castFromGraveyard : Bool := false
  kicked : Bool := false
  giftPromised : Bool := false
  lastKnownPower : Option Int := none
  lastKnownToughness : Option Int := none
  skippedOptionalSlots : Array Nat := #[]
  /-- Active one-shot effect ID for CR 614.6 event-slice outcome summarization. -/
  oneShotEffectId : EffectId := ⟨0⟩
deriving Inhabited, BEq

/-- Per-target item for immediate-flicker two-batch moves (`DelayedReturnSpec.immediately`,
`returnThenExileAtEndStep`, `returnIfThenExileAtEndStep`). -/
structure ImmediateFlickerItem where
  origId : ObjectId
  dstP : PlayerId
  cardName : String
  tapped : Bool
  returnable : Bool
deriving Inhabited, BEq

/-- Continuation action for a random object selected by `RandomRequest.chooseObject`. -/
inductive RandomObjectAction where
  | discard (p : PlayerId)
  | putBattlefieldRestBottom (controller : PlayerId) (revealed : Array ObjectId)
deriving Inhabited, BEq

/-- Action run by `InterpCont.onObjectsChoice` once `ResolutionChoice.chooseObjects` delivers its selection. -/
inductive InterpObjectsAction where
  /-- Move chosen looked-at/revealed cards to `dest` (`mods`) and place each owner's unchosen cards according to `rest`. -/
  | putLookedAndRest (ownersLooked : Array (PlayerId × Array ObjectId)) (dest : DestZoneSpec)
      (mods : MoveMods) (rest : RestPlacement) (cause : EventCause) (revealTaken : Bool := false)
  /-- After `splitter` separates `looked` into two piles, prompt `pileChooser` to choose a pile. -/
  | splitPilesChoose (splitter pileChooser : PlayerId) (looked : Array ObjectId)
      (chosenDest otherDest : DestZoneSpec) (cause : EventCause)
  /-- Reveal the chosen cards by `p` (optionally continuing across `remainingPids`),
  logging and delivering combined `StepOutcome` to any enclosing `.bindClose`. -/
  | revealObjects (p : PlayerId) (cause : EventCause)
      (remainingPids : Array PlayerId := #[])
      (whoExpr : PlayerExpr := .you)
      (objsExpr : ObjectExpr := .inZones .yourHand .anyObject)
      (count? : Option ExprCountRange := none)
      (accumObjs : Array ObjectId := #[])
      (accumPlayers : Array PlayerId := #[])
  /-- Exile one chosen nonland card from `victim`'s hand linked to `sourceId` (until source leaves). -/
  | exileRevealedHand (p victim : PlayerId) (sourceId : Option ObjectId) (cause : EventCause)
  /-- Reveal two chosen differently-named cards from outside the game, then let a matching chooser pick one. -/
  | extrapolateReveal (p : PlayerId) (chooserExpr : PlayerExpr := .opponents)
  /-- Remove a counter from one chosen creature (prompting for counter kind if multiple), then draw. -/
  | removeAnyCounterAndDraw (p : PlayerId) (cause : EventCause)
  /-- Move the chosen objects to `dest` under `verb` / `mods` (optionally unlinking moved exile cards). -/
  | moveObjects (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods)
      (linkedExileSrcIds : Array ObjectId := #[]) (cause : EventCause)
      (discardChooser? : Option PlayerId := none)
  /-- Sacrifice the chosen permanents in one simultaneous batch. -/
  | sacrificeObjects (chooser : PlayerId) (cause : EventCause)
  /-- Tap (`tapped := true`) or untap (`tapped := false`) the chosen battlefield permanents. -/
  | setTappedObjects (tapped : Bool) (cause : EventCause)
  /-- Assimilate the chosen objects (CR 701.72a–b), optionally linking them to the source. -/
  | assimilateObjects (linkToSource : Bool) (cause : EventCause)
  /-- Interactively behold a chosen `quality` permanent or card in hand (CR 701.62a),
  running `onYes` if beheld or `onNo` if declined/illegal. -/
  | beholdQuality (chooser : PlayerId) (quality : CardSubtype) (onYes onNo : Instruction)
      (cause : EventCause)
  /-- Apply counter modification `mode` to the chosen permanents. -/
  | modifyCountersObjects (mode : CounterModifyMode) (cause : EventCause)
deriving Inhabited, BEq

/-- APNAP simultaneous multi-player choice mode for `InterpCont.collectPlayersChoice` (CR 101.4). -/
inductive MultiPlayerCollectMode where
  /-- Each player may put any number of creature cards from hand onto the battlefield simultaneously. -/
  | worldsPutCreatures (exiledVar : VarId)
  /-- Each player chooses a creature matching `pred` to sacrifice simultaneously in one batch. -/
  | sacrificeCreatures (pred : ObjectPred) (allowEmptyMsg : Bool := true)
      (createBeastFor? : Option PlayerId := none) (temptFor? : Option PlayerId := none)
      (passiveLog : Bool := false)
  /-- Each player chooses `lo` to `hi` matching cards from hand (optionally
  filtered by `objs?`, `filter?`, and/or `extremeMetric?`) to discard simultaneously in one batch. -/
  | discardCards (lo : Nat) (hi : Nat := lo)
      (afterBatch? : Option (Nat × ObjectPred × Instruction) := none)
      (objs? : Option ObjectExpr := none)
      (filter? : Option ObjectPred := none)
      (extremeMetric? : Option (Bool × ObjectMetric) := none)
  /-- Each player may choose to discard their hand and draw `drawCount` cards simultaneously. -/
  | mayWheel (drawCount : Nat)
deriving Inhabited, BEq

/-- Post-batch continuation for `InterpCont.afterMultiPlayerBatch`. -/
inductive MultiPlayerAfterBatch where
  /-- Log simultaneous battlefield entries and refresh `exiledVar` to cards still in exile. -/
  | worldsAfterPut (exiledVar : VarId) (validChosen : Array (ObjectId × PlayerId × String))
  /-- Run `follow` for each opponent who discarded fewer than `minMatch` cards matching `matchPred`. -/
  | afterCollectDiscard (opps : Array PlayerId) (startEventIdx : Nat)
      (minMatch : Nat) (matchPred : ObjectPred) (follow : Instruction)
  /-- Draw `drawCount` cards for each remaining wheel player. -/
  | wheelDraws (drawCount : Nat) (remainingPlayers : Array PlayerId)
  /-- Tempt `controller` with the Ring after simultaneous combat-damager sacrifices. -/
  | temptRing (controller : PlayerId)
deriving Inhabited, BEq

/-- One suspended continuation frame inside the unified `Instruction` interpreter. -/
inductive InterpCont where
  /-- Resume after a `RandomRequest.chooseObject` completes with `chosenId?`
  (`none` when all candidate objects vanished before resolving). -/
  | afterRandomObject (action : RandomObjectAction) (chosenId? : Option ObjectId := none)
  /-- Remaining instructions in a `.seq` block starting at cursor `pc`. -/
  | seqRest (rest : Array Instruction) (pc : Nat := 0) (bumpEffectId : Bool := false)
  /-- Pause-safe CR 701.57a discover exile loop across CR 616.1 replacement pauses. -/
  | afterDiscoverLoop (p : PlayerId) (maxMv : Nat) (missed : Array ObjectId)
      (cause : EventCause) (pendingFromId? : Option ObjectId := none)
  /-- Post-cast fallback for CR 701.57a discover: put `hitId` into hand if still in exile,
  then put `missed` on the bottom of `p`'s library in a random order. -/
  | afterDiscoverCast (p : PlayerId) (hitId : ObjectId) (missed : Array ObjectId)
      (cause : EventCause)
  /-- Close a `.bind v step body` scope once `step` completes: summarize events
  since `startEventIdx` filtered by `stepEffectId`, bind `v`, then run `body`. -/
  | bindClose (v : VarId) (startEventIdx : Nat) (stepEffectId : EffectId)
      (body : Instruction) (extraOverride? : Option StepOutcome := none)
  /-- Branch on whether the preceding step succeeded (via `summarizeStepOutcome` since
  `startEventIdx` filtered by `stepEffectId`) without introducing a synthetic `VarId` in `stepEnv`.
  When `bindVar?` is supplied and the step succeeded, binds the summarized `StepOutcome` to it. -/
  | ifStepSucceeded (startEventIdx : Nat) (stepEffectId : EffectId)
      (onTrue onFalse : Instruction) (bindVar? : Option VarId := none)
  /-- Prune moved IDs no longer in exile from `linkedExile` / `leaveTriggerExile` on `srcIds`
  after a `.linkedExile` move finishes (including across CR 616.1 replacement pauses). -/
  | unlinkExileAfterMove (srcIds : Array ObjectId) (movedIds : Array ObjectId)
  /-- Remaining players in `.forEach (.eachPlayer ..)` (APNAP order), bound to `v`. -/
  | forEachPlayerRest (v : VarId) (players : Array PlayerId) (body : Instruction)
  /-- Remaining objects in `.forEach (.eachObject ..)`, bound to `v`. -/
  | forEachObjectRest (v : VarId) (objects : Array ObjectId) (body : Instruction)
  /-- Remaining iterations in `.forEach (.repeatTimes ..)`. -/
  | repeatRest (remaining : Nat) (body : Instruction)
  /-- Run `onYes` or `onNo` after a `chooseBool` choice delivers `answer?` (`times` for repeatable payments).
  When `thenIfSucceeded?` is `some follow`, accepting wraps `onYes` with `.ifStepSucceeded` to run `follow`
  only if `onYes` actually succeeded. -/
  | onBoolChoice (onYes onNo : Instruction) (answer? : Option Bool := none) (times : Nat := 1)
      (thenIfSucceeded? : Option Instruction := none)
  /-- Run `branches[chosenIdx]` after a `chooseOption (.mode (.interp ..))` delivers `chosenIdx?`,
  optionally recording `GameEvent.triggerModeChosen` on `(srcId, lifetime)`. -/
  | chooseBranch (branches : Array Instruction) (isLibrary : Bool := false)
      (chosenIdx? : Option Nat := none) (recordUnused? : Option (ObjectId × Bool) := none)
  /-- Run `ifUnpaid` unless `payer` paid in `chooseBool` (incl. CR 800.4f departure). -/
  | unlessPays (payer : PlayerId) (ifUnpaid : Instruction) (paid? : Option Bool := none)
  /-- After an optional cost prompt resolves with `accepted?`, bind `cost.bindVar?` (if any) from
  events since `startEventIdx` and run `onYes` (optionally re-offering up to `maxExtra` more times) or `onNo`. -/
  | afterOptionalCost (who : PlayerExpr) (cost : CostSpec) (onYes onNo : Instruction)
      (startEventIdx : Nat) (maxExtra : Nat := 0) (accepted? : Option Bool := none) (paidTimes : Nat := 1)
  /-- Re-offer an `.optional` instruction up to `remaining` additional times after `onYes` finishes. -/
  | repeatOptional (who : PlayerExpr) (cost? : Option CostSpec) (onYes : Instruction)
      (remaining : Nat)
  /-- Handle object selection delivered by `ResolutionChoice.chooseObjects (.resumeInterp)`. -/
  | onObjectsChoice (action : InterpObjectsAction) (chosen? : Option (Array ObjectId) := none)
  /-- After controller picks an opponent to separate revealed cards into piles in multiplayer
  `.splitIntoPiles`, prompt that opponent via `ResolutionChoice.chooseObjects`. -/
  | afterChoosePileSplitter (pileChooser : PlayerId) (looked : Array ObjectId)
      (chosenDest otherDest : DestZoneSpec) (cause : EventCause)
      (chosenSplitter? : Option PlayerId := none)
  /-- After revealer picks an opponent in multiplayer `.outsideTheGame` (Extrapolate the Impossible),
  prompt that opponent to choose one of the two revealed cards. -/
  | afterChooseExtrapolateOpponent (revealer : PlayerId) (cardA cardB : ObjectId)
      (chosenOpponent? : Option PlayerId := none)
  /-- After `pileChooser` picks Pile 1 (`some true`) or Pile 2 (`some false`) via `chooseBool`,
  move the chosen pile to `chosenDest` and the other pile to `otherDest`. -/
  | afterSplitPilePick (pile1 pile2 : Array ObjectId)
      (chosenDest otherDest : DestZoneSpec) (cause : EventCause)
      (choosePile1? : Option Bool := none)
  /-- Unified APNAP simultaneous multi-player choice collector (CR 101.4 / 701.9b / 701.21). -/
  | collectPlayersChoice (mode : MultiPlayerCollectMode) (currentPlayer? : Option PlayerId)
      (rest : Array PlayerId) (chosen : Array (PlayerId × Array ObjectId))
      (deliveredObjects? : Option (Array ObjectId) := none)
      (deliveredBool? : Option Bool := none)
  /-- Post-batch follow-up after `collectPlayersChoice` executes its simultaneous batch. -/
  | afterMultiPlayerBatch (kind : MultiPlayerAfterBatch)
  /-- Post-damage check recording `optionalOnceActed` if damage was actually dealt since `startIdx`. -/
  | afterSheHulkDamage (p : PlayerId) (startIdx : Nat) (sourceId : Option ObjectId := none)
  /-- Post-entry follow-up for a single permanent moved onto the battlefield.
  When `skipFinish` is true (used by daybound Nick Fury), `afterPermanentEnters`
  has already been handled by the caller so only `maybePromptTransformEntered` runs. -/
  | afterPutToBattlefield (fromId : ObjectId) (fromGyOrExile : Bool)
      (mods : MoveMods) (cause : EventCause) (skipFinish : Bool := false)
  /-- Post-exile follow-up for exile-and-return-immediately flicker effects. -/
  | afterExileReturnBriefly (dstP : PlayerId) (fromId : ObjectId) (cardName : String)
      (returnable : Bool) (cause : EventCause)
      (tapped : Bool := true) (mods : MoveMods := {})
  /-- Post-return follow-up for returning a permanent tapped and exiling it at end step. -/
  | afterReturnTappedEndStepExile (dstP : PlayerId) (fromId : ObjectId)
      (cardName : String) (cause : EventCause)
      (tapped : Bool := true) (mods : MoveMods := {})
  /-- Log `msg` if any counter kind on `targetId` increased over `before` (CR 122.1 / 614.6). -/
  | logIfCountersIncreased (targetId : ObjectId) (before : CounterBag) (msg : String)
  /-- Post-move log after Explore puts a revealed land into hand (CR 701.44a). -/
  | exploreAfterLandMove (controller : PlayerId) (cardId : ObjectId)
      (destOwner : PlayerId) (cardName : String)
  /-- Offer the Explore optional graveyard move after putting a +1/+1 counter (CR 701.44a). -/
  | exploreOfferGraveyard (controller : PlayerId) (cardId : ObjectId)
      (cause? : Option EventCause := none)
  /-- Remaining exploring creatures in a multi-creature `.explore` loop (CR 701.44). -/
  | afterExploreLoop (remainingIds : Array ObjectId) (cause : EventCause)
  /-- Remaining players in a multi-player interactive `.addMana` loop. -/
  | afterAddManaLoop (remainingPids : Array PlayerId) (out : ManaOutput)
      (mp : ManaProductionSpec) (cause : EventCause)
  /-- Put non-matching revealed/looked-at cards into `restPlacement?` (or bottom/shuffle when `none`,
  and optionally apply Dack hits). -/
  | afterRevealUntil (p : PlayerId) (rest : Array ObjectId) (shuffle : Bool)
      (dackTargets : Array ObjectId) (cause : EventCause)
      (restPlacement? : Option RestPlacement := none)
  /-- Continue moving remaining cards from a distinct-name library search. -/
  | afterDistinctSearchMove (p : PlayerId) (remainingIds : Array ObjectId) (cause : EventCause)
  /-- Post-entry token modifiers (haste, sacrifice/exile at end step, counters, attach) for
  tokens created since `startEventIdx`. -/
  | afterTokensEnter (startEventIdx : Nat) (p : PlayerId) (mods : EnterMods) (cause : EventCause)
  /-- Remaining players in `execCreate` `.tokens` loop (preserving single interpreter stack
  across CR 616.1 replacement and entering-attack/copy-choice pauses). -/
  | afterCreateTokensLoop (remainingPids : Array PlayerId) (n : Nat) (spec : TokenSpec)
      (mods : EnterMods) (extraCounters : CounterBag) (copyEnv : StoredEvalEnv)
      (cause : EventCause)
  /-- Remaining objects in a multi-object zone move loop. -/
  | afterMoveLoop (remainingIds : Array ObjectId) (dest : DestZoneSpec)
      (verb : ZoneVerb) (mods : MoveMods) (cause : EventCause)
      (discardChooser? : Option PlayerId := none)
  /-- Remaining targets in a unified damage batch loop with optional slot
  re-legality checks, opponent-permanent filter, excess-damage tracking, and
  aggregated lifelink. -/
  | afterDamageBatch (remaining : Array (Option Nat × Target × Nat)) (srcName : String)
      (srcSnap? : Option EventObject) (startEventIdx : Nat) (cause : EventCause)
      (oppOnlyCtrl? : Option PlayerId := none)
      (logIllegalSlot : Bool := false)
      (trackExcess : Bool := false) (accumExcess : Nat := 0)
      (pendingExcess? : Option (ObjectId × Nat × Nat) := none)
  /-- Remaining targets in a multi-object `execCounterOp` loop with CR 800.4c pause handling. -/
  | afterCounterOpLoop (remainingIds : Array ObjectId) (mode : CounterModifyMode)
      (cause : EventCause) (distributeShares? : Option (Array Nat) := none)
  /-- Remaining targets in `execMoveZone` `copyAndCast` exile loop with CR 616.1 pause handling. -/
  | afterCopyAndCastExileLoop (remainingIds : Array ObjectId) (exiledIds : Array ObjectId)
      (gp : GrantPlayPermSpec) (cause : EventCause)
      (pendingFrom? : Option (ObjectId × String) := none)
  /-- Put remaining moved/doubled counters onto `targetId` after a `.moveAll`/`.moveOne`/`.double`
  removal or placement paused on CR 800.4c / 616.1 (CR 122.5). -/
  | afterMoveCountersPut (targetId : ObjectId) (remainingCounters : Array (CounterKind × Nat))
      (cause : EventCause)
  /-- Put remaining copied counters onto `targetId` after `.copyFromLki` paused on `sbaPaused`,
  then emit `logMsg` if any counter increased over `dstBefore`. -/
  | afterCopyCountersFromBag (targetId : ObjectId) (remainingCounters : Array (CounterKind × Nat))
      (dstBefore : CounterBag) (logMsg : String) (cause : EventCause)
  /-- Put remaining missing keyword counters from `otherId` onto `targetId` starting at
  `startSpecIdx` after `.copyMissingKeywords` paused on `sbaPaused`. -/
  | afterCopyMissingKeywords (targetId otherId : ObjectId) (startSpecIdx : Nat) (cause : EventCause)
  /-- Create and offer copies from `origIds` that arrived in exile after the
  exile batch has closed (CR 608.2c / 616.1 / 707.12). -/
  | afterCopyAndCastCopies (origIds : Array ObjectId) (gp : GrantPlayPermSpec) (cause : EventCause)
  /-- Return `fromId` from exile to the battlefield under `dstP`'s control after
  the exile step of an immediate return or return-then-exile-at-end-step paused
  on CR 616.1 replacement. -/
  | afterExileImmediateReturn (dstP : PlayerId) (fromId : ObjectId) (tapped : Bool)
      (mods : MoveMods) (exileAtEndStep : Bool) (cause : EventCause)
  /-- Finish enter mods, optional end-step exile delayed trigger, and ETB triggers
  after `putOntoBattlefield` in an immediate return paused on CR 616.1 replacement. -/
  | afterReturnImmediate (fromId : ObjectId) (mods : MoveMods) (exileAtEndStep : Bool)
      (cause : EventCause)
  /-- Generalized two-batch immediate-flicker exile stage (Batch 1). -/
  | afterImmediateFlickerExileLoop (remaining : Array ImmediateFlickerItem)
      (allItems : Array ImmediateFlickerItem) (mods : MoveMods)
      (exileAtEndStep briefLog : Bool) (cause : EventCause)
  /-- Start Batch 2 (return from exile) after Batch 1 of an immediate flicker closed. -/
  | afterImmediateFlickerStartReturn (allItems : Array ImmediateFlickerItem) (mods : MoveMods)
      (exileAtEndStep briefLog : Bool) (cause : EventCause)
  /-- Generalized two-batch immediate-flicker return stage (Batch 2). -/
  | afterImmediateFlickerReturnLoop (remaining : Array (ImmediateFlickerItem × ObjectId))
      (allReturned : Array (ImmediateFlickerItem × ObjectId)) (mods : MoveMods)
      (exileAtEndStep briefLog : Bool) (cause : EventCause)
      (preBattlefield : Option (Array GameObject) := none)
  /-- Post-return stage (Stage 3) after Batch 2 of an immediate flicker closed. -/
  | afterImmediateFlickerPostReturn (returned : Array (ImmediateFlickerItem × ObjectId))
      (mods : MoveMods) (exileAtEndStep briefLog : Bool) (cause : EventCause)
  /-- Resume `execInspectLibrary` `.revealUntil` (`exileWhileRevealing := true`)
  across CR 616.1 replacement pauses and multi-player APNAP iteration, tracking
  both matching hits and non-matching exiled cards before executing `action` and `rest`. -/
  | afterRevealUntilExileLoop (p : PlayerId) (remainingPids : Array PlayerId)
      (matchPred : ObjectPred) (limit : Nat)
      (hits missed : Array ObjectId)
      (done : Array (PlayerId × Array ObjectId × Array ObjectId))
      (action : InspectAction) (rest : RestPlacement) (chooser : PlayerId)
      (cause : EventCause) (pendingTop? : Option ObjectId := none)
  /-- Deliver post-replacement battlefield-entry `StepOutcome` to an enclosing
  `.bindClose` once `.revealUntil` battlefield placement finishes resuming. -/
  | afterInspectBattlefieldMove (startEventIdx : Nat)
  /-- Finish post-exile metadata (`linkToSource`, `grantPlayPerm?`, exile log)
  after `moveOneObject` (`.exile`) pauses on CR 616.1 replacement. -/
  | afterExileMove (fromId : ObjectId) (cardName : String) (mods : MoveMods) (cause : EventCause)
  /-- Offer resolution-time casting/playing (`gp.castNow == true`) for `origIds`
  that arrived in exile after an exile move batch closes (CR 608.2g / 616.1). -/
  | afterExileCastNow (origIds : Array ObjectId) (gp : GrantPlayPermSpec) (cause : EventCause)
  /-- Complete `ownerChoosesTopBottom` library placement for `objectId` once the
  owner chooses top (`some 0`) or bottom (`some 1`). -/
  | afterLibraryTopBottom (objectId : ObjectId) (whose : DestOwnerSpec) (topPos : LibraryPosSpec)
      (verb : ZoneVerb) (mods : MoveMods) (cause : EventCause) (chosenIdx? : Option Nat := none)
  /-- Complete optional `mayTransformOnEnter` after a `chooseBool` decision without
  clobbering `ctx.triggerSubjectId`. -/
  | afterMayTransform (objectId : ObjectId) (cause : EventCause) (answer? : Option Bool := none)
  /-- Pause-safe multi-object assimilation loop (CR 701.72a–b / 616.1). -/
  | afterAssimilateLoop (remainingIds : Array ObjectId) (linkToSource : Bool)
      (cause : EventCause) (pendingFrom? : Option (ObjectId × Bool) := none)
deriving Inhabited, BEq

/-- Complete resumable state of the unified `Instruction` interpreter. -/
structure InterpState where
  ctx : InterpCtx := {}
  queue : Array Instruction := #[]
  pc : Nat := 0
  stack : Array InterpCont := #[]
deriving Inhabited, BEq

/-- True when all instructions in `st.queue` starting at cursor `st.pc` have been consumed. -/
@[inline] def InterpState.isQueueEmpty (st : InterpState) : Bool :=
  st.pc ≥ st.queue.size

/-- Pre-batch game state snapshot shared across `CoreGameState` (`Game` /
`ProposalCheckpoint`), `EngineChange.pauseBatch`, and
`WorkStep.restorePausedBatch` for CR 603.10 look-back triggers.
`startIdx?` records the `Game.events` index where the snapshot was captured so
`EngineChange.pauseBatch` can reference that index without embedding board
arrays in `Game.events`. -/
structure OpenBatchSnapshot where
  objects : Array GameObject := #[]
  players : Array Player := #[]
  effects : Array (EffectId × ContinuousEffectSpec) := #[]
  pending : Pending := .none
  stack : Array StackEntry := #[]
  startIdx? : Option Nat := none
deriving Inhabited, BEq

/-- Mutations to the top frame of `Game.continuations`. Acyclic (independent of
`TaskFrame` / `WorkStep`), so `ReplayableEngineChange` uses it directly. -/
inductive ContinuationChange where
  | pendingDrawAfterScry (v : Option (PlayerId × Nat))
  | recentTokenIds (v : Array ObjectId)
  | pendingFreeCopies (v : Option (PlayerId × Array ObjectId × Nat × Nat))
  | pendingMayCastFromExile (v : Option (PlayerId × Array ObjectId × Nat))
      (spec? : Option ResolutionCastSpec := none)
  | postCastCleanup (v : Option PostCastCleanup)
  | surveilReturnMvAtMost (v : Option Nat)
  | conniveSource (v : Option ObjectId)
  | thirstDiscardsLeft (v : Nat)
  | thirstDiscardType (v : CardType)
  | pendingDiscardsLeft (v : Nat)
  | discardCountPerPlayer (v : Nat)
  | discardBatch (v : Option (BatchId × Nat))
  | stagedAttackTokenBatches (v : Array ProposedTokenBatch)
  | stashedCause (v : Option EventCause)
  | resolvingSpell (v : Option ObjectId)
  | resolvingAbility (v : Option ObjectId)
  | resolvingDivision (v : Array Nat)
  | resolvingSkippedSlots (v : Array Nat)
  | afterRandom (v : AfterRandom)
  | resolutionFinish (v : Option ResolutionFinish)
  | pendingResolvedEvent (v : Option (EventObject × PlayerId × EventCause))
  | stepEnv (v : Array (VarId × StepOutcome))
  | bindStepOutcome (v : VarId) (o : StepOutcome)
deriving Inhabited, BEq

/-- Non-scaffolding `EngineChange` subset that can survive CR 734.1
kept-stream filtering (never containing `TaskFrame` or `ContinuationFrame`,
keeping `TaskFrame`..`GameEvent` strictly acyclic). -/
inductive ReplayableEngineChange where
  | player (p : PlayerId) (c : PlayerChange)
  | addPlayer (pl : Player)
  | materializeObject (obj : GameObject) (libraryPosition : Option LibraryPosition := none)
      (isInitial : Bool := true)
  | object (id : ObjectId) (c : ObjectChange)
  | removeStackEntry (objectId : ObjectId)
  | pushStack (e : StackEntry)
  | popStack
  | stackEntry (objectId : ObjectId) (c : StackEntryChange)
  | continuation (c : ContinuationChange)
  | priority (v : PlayerId)
  | pendingBlockerAssignments (v : Array CreatureCombatAssignment)
  | startingPlayer (v : PlayerId)
  | nextEffectId (v : Nat)
  | pregameRandom (v : PregameRandom)
  | log (v : Array String)
  | logMsg (msg : String)
  | format (v : Format)
  | brawl (v : Bool)
  | consecutivePasses (v : Nat)
  | cleanupGivesPriority (v : Bool)
  | awaitingOpeningBegin (v : Bool)
  | mulliganToDeclare (v : Array PlayerId)
  | willMulligan (v : Array PlayerId)
  | pushWillMulligan (p : PlayerId)
  | mulliganToBottom (v : Array PlayerId)
  | blockersQueue (v : Array PlayerId)
  | queuePfeCheck (oid : ObjectId)
  | clearPfeCheck (oids : Array ObjectId)
  | logPlayFromExileExpired (oid : ObjectId) (name : String)
  | castingFromTop (v : Bool)
  | sbaChecked
deriving Inhabited, BEq

/-- A non-scaffolding `GameEvent` kept for CR 734.1–734.2 checkpoint replay.
Defined independently of `TaskFrame` so `TaskFrame`..`GameEvent`
is strictly acyclic. -/
inductive CheckpointReplayEvent where
  | rules (turn : Nat) (e : RulesEvent) (cause : EventCause) (batch : Option BatchId := none)
  | engine (turn : Nat) (c : ReplayableEngineChange) (batch : Option BatchId := none)
deriving Inhabited, BEq

/-- Resumable state for a CR 734.1–734.2 kept-stream checkpoint replay paused
on `Pending.chooseReplacement` or `Pending.chooseLegend`. -/
structure CheckpointReplayState where
  cursor : Nat := 0
  fullKeptStream : Array (Bool × CheckpointReplayEvent) := #[]
  revMap : Array (ObjectId × ObjectId) := #[]
  liveObjMap : Array (ObjectId × ObjectId) := #[]
  effRevMap : Array (EffectId × EffectId) := #[]
  minPostCkptEffId : Nat := 0
  suppressInteractive : Bool := false
  keptOrigNextEffs : Array Nat := #[]
deriving Inhabited, BEq

/-- Explicit state machine for CR 500 / 502 / 514 turn, phase, and step transitions,
stepped uniformly by `TaskFrame.driver (.turnStep st)` on the trampoline so every
stage pauses uniformly on `g.sbaPaused` / `g.pending != .none`. -/
inductive TurnMachineState where
  /-- Begin a player's turn: run CR 500.4 turn-start expiry prefix, then `.beginTurnAfterStartExpiry`. -/
  | beginTurn
  /-- Finish deferred turn-start protection/life-lock expiry, then begin `.untap` followed by `.upkeep`. -/
  | beginTurnAfterStartExpiry
  /-- Begin step `step` (clear checkpoints/pending/passes, record `phaseBegan` if phase start). -/
  | beginStep (step : Step)
  /-- Continue into `step` after step/phase-end replacement pauses (handles combat cleanup / extra combat log). -/
  | beginStepCont (step : Step)
  /-- Record `stepBegan step`, then enter `.beginStepBody step`. -/
  | beginStepAfterPhaseBegan (step : Step)
  /-- Execute turn-based actions and priority/prompt entry for `step`. -/
  | beginStepBody (step : Step)
  /-- Untap permanents during untap step after CR 502.1 phase-in completes. -/
  | untapStepAfterPhaseIn
  /-- Record `stepEnded .untap` after untap step permanents finish untapping. -/
  | recordUntapStepEnded
  /-- Run `clearEOT` after cleanup discard-to-max-hand-size completes (CR 514.2). -/
  | cleanupAfterDiscard
  /-- Run cleanup SBA fixpoint after `clearEOT` completes (CR 514.3). -/
  | cleanupAfterClearEot
  /-- Complete cleanup after cleanup SBA fixpoint finishes: grant priority (CR 514.3a) or end cleanup/turn. -/
  | postSbaCleanup (sba : Bool)
  /-- Record `phaseEnded .ending` and start next turn once `stepEnded .cleanup` completes. -/
  | endTurnAfterCleanupStepEnded
  /-- Advance to the next living player's turn (`runBeginTurn := true` enters `.beginTurn` afterward). -/
  | startNextTurn (runBeginTurn : Bool := true)
  /-- Resume departed-player skipped-turn expiry and `turnBegan` across pauses (CR 800.4k / 800.4m). -/
  | continueStartNextTurn (nextP : PlayerId) (remainingDeparted : Array PlayerId)
      (runBeginTurn : Bool := false) (alreadyExpired : Array PlayerId := #[])
  /-- Advance from the current step after all living players pass with an empty stack (CR 500.2). -/
  | advanceStep
  /-- Record `phaseEnded` and enter the next step after `stepEnded` replacement pauses complete. -/
  | advanceAfterStepEnded
deriving Inhabited, BEq

/-- State for the idempotent CR 704.3 / 800.4a SBA + player-departure fixpoint
driver (`TaskFrame.sbaFixpoint`). -/
structure SbaFixpointState where
  /-- True if any SBA or player departure occurred in an earlier pass (CR 514.3a). -/
  didSba : Bool := false
  /-- Non-SBA pending decision saved across player departures until fixpoint completes. -/
  savedPending : Option Pending := none
  /-- Players who have departed during this fixpoint (for CR 800.4 redirection on restore). -/
  departed : Array PlayerId := #[]
  /-- Whether an aborted proposal rewind is deferred until open departure batches finish. -/
  rewindProposal : Bool := false
  /-- True when driving CR 514.3 cleanup SBAs (schedules `.postSbaCleanup didSba` at fixpoint). -/
  forCleanup : Bool := false
  /-- True when the caller (e.g. `.concedeTail`) owns restoring `savedPending` after fixpoint. -/
  deferRestore : Bool := false
deriving Inhabited, BEq

/-- State for the CR 104.3a / 800.4a / 810.8a concession tail driver (`ControlDriver.concedeTail`). -/
structure ConcedeTailState where
  remaining : Array PlayerId := #[]
  wasPregame : Bool := false
  midResolutionOrBatch : Bool := false
  wasIdlePriority : Bool := false
  savedPriority : Option PlayerId := none
  wasAssigningCombatDamage : Option Bool := none
  savedPending : Option Pending := none
  departed : Array PlayerId := #[]
  rewindProposal : Bool := false
  didSba : Bool := false
deriving Inhabited, BEq

/-- Proposal owner metadata stored on a delimited CR 734.1 `.proposalScope` frame. -/
inductive ProposalCompleteStep where
  /-- Casting a spell from priority (`grantPriority := true`) or during resolution (`grantPriority := false`). -/
  | spell (grantPriority : Bool := true)
  /-- Activating a non-mana ability (CR 602.2). -/
  | activatedAbility
  /-- Turning a face-down permanent face up (CR 116.2b / 702.37e). -/
  | turnFaceUp
  /-- Activating a mana ability (CR 605.3 / 734.1), optionally nested inside another prompt or proposal. -/
  | manaAbility (prevPending : Pending := .none)
deriving Inhabited, BEq

/-- Stage of the CR 117.3 / 603.3b / 704.3 `receivePriority` loop. -/
inductive PriorityStage where
  /-- Complete active resolutions, run SBAs, stack waiting triggers, then recheck SBAs before granting priority. -/
  | full
  /-- SBA fixpoint completed for this pass; stack waiting triggers or grant priority if idle. -/
  | afterSba
  /-- Placed one player's triggers in this CR 603.3b pass; continue stacking remaining players before rechecking SBAs. -/
  | stackingTriggers
deriving DecidableEq, Inhabited, BEq

/-- Explicit control-flow owner on `Game.tasks` (`TaskFrame.driver`).
Atomic `.work` frames never invent priority grants or mutate ambient priority;
control flow returns naturally to the enclosing `.driver` on `g.tasks`. -/
inductive ControlDriver where
  /-- CR 117.3 / 603.3b / 704.3: complete active resolutions, run SBAs & trigger stacking, then grant priority to `p`. -/
  | receivePriority (p : PlayerId) (stage : PriorityStage := .full)
  /-- CR 608.2n / 608.2p / 608.3: reopen deferred exile/free-copy casts and finish resolving stack object(s). -/
  | finishResolution
  /-- CR 500 / 502 / 514: advance the explicit turn/phase/step state machine. -/
  | turnStep (state : TurnMachineState)
  /-- CR 702.21a: complete ward resolution after `.payWard` is paid or declined. -/
  | afterWard
  /-- CR 104.3a / 800.4a / 810.8a: finish conceding player departure(s) and post-concession restoration/priority. -/
  | concedeTail (state : ConcedeTailState)
deriving Inhabited, BEq

/-- Atomic rules action, batch close, or loop/completion continuation stored
inside `TaskFrame.work` when an operation pauses on `Pending.chooseReplacement`
or `Pending.chooseLegend` (CR 616.1 / 704.5j). Keeps top-level control-flow
drivers out of `WorkStep` (completion steps that finish a cast, activation,
mana ability, or post-leave prompt delegate priority ownership to
`ensureControlOwner`). -/
inductive WorkStep where
  | dealDamageToPlayer (p : PlayerId) (n : Nat)
      (source : Option EventObject) (unpreventable : Bool)
      (cause : Option EventCause) (suppressLifelink : Bool := false)
  | dealDamageToPlayers (players : Array PlayerId) (n : Nat)
      (source : Option EventObject) (cause : Option EventCause)
      (startEventIdx : Option Nat := none) (suppressLifelink : Bool := false)
  | dealDamageFrom (sourceName : String) (source : Option EventObject) (targetId : ObjectId)
      (n : Nat) (deathtouch : Bool)
      (cause : Option EventCause) (suppressLifelink : Bool := false)
  | dealFightDamage (sourceId targetId : ObjectId) (cause : Option EventCause)
      (amount : Option Nat := none)
  | dealDamageToPermanent (targetId : ObjectId) (n : Nat)
      (source : Option EventObject)
      (cause : Option EventCause) (suppressLifelink : Bool := false)
  | markDamageOn (targetId : ObjectId) (n : Nat) (msg : String)
      (deathtouch : Bool) (source : Option EventObject) (combat : Bool)
      (unpreventable : Bool) (cause : Option EventCause)
      (skipReplace : Bool := false)
  | dealAssignedCombatDamage (startIdx : Nat := 0)
  | gainLife (p : PlayerId) (n : Nat) (cause : Option EventCause)
  | putCounters (targetId : ObjectId) (kind : CounterKind) (n : Nat)
      (byPlayer : Option PlayerId := none) (cause : Option EventCause := none)
      (log? : Option PutCounterLog := none) (entersWith : Bool := false)
      (requireSaga : Bool := false)
  | move (id : ObjectId) (dest : Zone) (controller : Option PlayerId)
      (verb : Option ZoneVerb)
      (actor : Option PlayerId) (faceDown? : Option Bool) (tapped : Bool)
      (attacking : Bool) (attackingTarget : Option AttackTarget)
      (transformed : Bool) (returnedAsArtifact : Bool) (onlyFoodArtifact : Bool)
      (extraEntersWith : CounterBag) (libraryPosition : Option LibraryPosition)
      (fromStackTime : Nat) (applyHope : Bool)
      (preBattlefield : Option (Array GameObject) := none)
      (isCopy : Option Bool := none)
      (overridePrinted : Option CardDef := none)
      (adventurerCard : Option CardDef := none)
      (summoningSick : Bool := true)
      (attachedTo : Option ObjectId := none)
      (enterMods : Array EnterMod := #[])
      (cause : Option EventCause)
      (lkiController? : Option PlayerId := none)
      (skipUnattachIds : Array ObjectId := #[])
  | moveSimultaneousToGraveyard (ids : Array ObjectId)
      (preBattlefield : Option (Array GameObject))
      (cause : Option EventCause)
  | destroyPermanent (targetId : ObjectId) (cause : Option EventCause)
      (preBattlefield : Option (Array GameObject) := none)
      (reason : Option String := none)
  | createToken (controller : PlayerId) (card : CardDef) (tapped : Bool)
      (attacking : Bool) (attackingTarget : Option AttackTarget)
      (applyFoodBonus : Bool) (extraCounters : CounterBag)
      (recordRecent : Bool := false) (cause : Option EventCause)
      (count : Nat := 1)
  | createTokenBatches (batches : Array ProposedTokenBatch)
      (attacking : Bool) (attackingTarget : Option AttackTarget)
      (extraCounters : CounterBag) (recordRecent : Bool)
      (cause : Option EventCause)
  | createTreasureTokens (controller : PlayerId) (n : Nat) (tapped : Bool)
      (cause : Option EventCause)
  | createKindTokens (controller : PlayerId) (kind : TokenSpec) (n : Nat)
      (tapped : Bool) (attacking : Bool) (attackingTarget : Option AttackTarget)
      (resetRecent : Bool) (cause : Option EventCause)
      (copyEnv : StoredEvalEnv := {})
  | createAndMarkTokensAttacking (controller : PlayerId) (kind : TokenSpec)
      (n : Nat) (tapped holds : Bool) (sourceId : Option ObjectId)
      (cause : Option EventCause := none)
      (copyEnv : StoredEvalEnv := {})
      (extraCounters : CounterBag := #[])
      (attackTargetOptions : Array AttackTarget := #[])
  | commitEnteringAttackItems (chosen : Array (EnteringAttackItem × Option AttackTarget))
      (cause : Option EventCause) (resetRecent : Bool)
      (postEntries : Array (ObjectId × PlayerId × String × List EnterMod × EnteringAttackLog) := #[])
      (preBattlefield : Option (Array GameObject) := none)
  | finishEnteringAttackCards
      (postEntries : Array (ObjectId × PlayerId × String × List EnterMod × EnteringAttackLog))
      (cause : Option EventCause)
  | finishEnteringAttackCard (newId : Option ObjectId) (effectController : PlayerId)
      (cardName : String) (mods : List EnterMod)
      (logKind : EnteringAttackLog) (cause : Option EventCause)
  | afterLastPermanentEnters (fromId : Option ObjectId := none) (isPlayLand : Bool := false)
      (attachedToHost : Option ObjectId := none)
  | addExtraCombatDamageStep
  | shuffleThen (player : PlayerId) (onDone : AfterRandom)
  | draw (p : PlayerId) (n : Nat) (cause : Option EventCause)
  | drawOne (p : PlayerId) (applied : Array ReplacementId) (drawStepFirst : Bool)
      (cause : Option EventCause)
  | drawSubDraws (p : PlayerId) (remaining : Nat) (applied : Array ReplacementId)
      (cause : Option EventCause)
  | connive (controller : PlayerId) (sourceId : Option ObjectId)
  | finishSbaSweep (moves : Array SbaGraveyardMove) (preBattlefield : Array GameObject)
      (stage : SbaSweepStage) (pwMoves : Array SbaGraveyardMove := #[])
      (sagaMoves : Array SbaGraveyardMove := #[])
      (tokensOutsideBf : Array ObjectId := #[])
      (copiesOutside : Array ObjectId := #[])
      (illegalAuras : Array ObjectId := #[])
      (illegalEquips : Array (ObjectId × ObjectId) := #[])
      (illegalCreatureAtts : Array (ObjectId × ObjectId) := #[])
      (legendGroups : Array (PlayerId × String × Array ObjectId) := #[])
  | untapPermanent (targetId : ObjectId) (duringUntapStep : Bool := false)
      (logUntap : Bool := true) (cause : Option EventCause := none)
  | untapStepPermanents (ids : Array ObjectId)
  | addLoreAfterDrawStep (sagaIds : Array ObjectId)
  | copyNontokenCreatures (controller : PlayerId) (snapshots : Array CardDef)
      (cause : Option EventCause)
  | finishManaAbilityMountainTrigger (player : PlayerId) (sourceId : ObjectId)
  | restorePending (p : Pending) (promptLog : Option String := none)
      (departed : Array PlayerId := #[]) (rewindProposal : Bool := false)
  | closeBatch (batchId : BatchId) (startIdx : Nat)
  | restorePausedBatch (batchId : BatchId) (startIdx : Nat) (wasDiscard : Bool)
      (cause : Option EventCause) (snapshot : OpenBatchSnapshot)
      (closeIfOrphaned : Bool := true) (queuedLinkedExile : Array ObjectId := #[])
  | completeActivation
  | finishBecomeActivated (caster : PlayerId) (sourceName : String)
      (sourceId : Option ObjectId) (activation : Option ActivatedAbility)
      (abilityId : Option ObjectId)
      (sourceSnapshot : Option EventObject) (sourceOriginal : Option GameObject)
  | finishBecomeCast (caster : PlayerId) (spellId : ObjectId) (grantPriority : Bool)
  | finishPostCast (caster : PlayerId) (grantPriority : Bool)
  | finishProposedSpellCosts (stage : ProposedSpellCostStage) (grantPriority : Bool)
  | finishTurnFaceUp (caster : PlayerId) (spellId : ObjectId)
  | endProposalAction (clearScope : Bool := false)
  | payCostPickItems (p : PlayerId) (abilityId sourceId : Option ObjectId) (pick : CostPick)
      (remainingIds : Array ObjectId)
      (counterKinds : Array CounterKind := #[])
  | finishActivationExtraCosts (p : PlayerId) (sourceId : ObjectId)
      (forObject : Option ObjectId) (sacrificeSource exileSource : Bool)
      (stage : ActivationExtraCostStage := .sacrificeAndExile)
      (sinceIdx : Nat := 0)
      (removeIndestructible : Bool := false)
      (removePlusOnes : Option Nat := none)
      (loyaltyDelta : Option Int := none)
      (putStun : Bool := false)
  | finishPostLoyaltyActivated (caster : PlayerId) (sourceName : String)
      (sourceId : Option ObjectId) (activation : Option ActivatedAbility)
      (abilityId : Option ObjectId)
      (sourceSnapshot : Option EventObject) (sourceOriginal : Option GameObject)
  | finishActivateManaAbilityPicks (p : PlayerId) (id : ObjectId) (oname : String)
      (mana : Array ManaType) (remainingPicks : Array CostPick)
      (remainingCostIds : Array ObjectId) (tap sacrificeSelf : Bool)
      (activatedIdx : Option Nat) (restriction : Option ManaSpendRestriction)
      (damageYou : Nat) (isMountain : Bool) (prevPending : Pending)
      (exileSelf : Bool := false) (powerUp : Bool := false) (exhaust : Bool := false)
      (riders : Array SpellRiderSpec := #[])
      (exileFromZone? : Option ZoneKind := none) (discardSelf : Bool := false)
      (exileSymIds : Array ObjectId := #[]) (extraEffect? : Option Effect := none)
      (removeIndestructible : Bool := false) (removePlusOnesCount : Nat := 0)
      (crewIds : Array ObjectId := #[]) (putStunOnSource : Bool := false)
      (crewPower? : Option Nat := none)
      (keepUntilEot : Bool := false)
  | finishActivateManaAbilityPostSac (p : PlayerId) (id : ObjectId) (oname : String)
      (srcSnap : EventObject) (mana : Array ManaType) (tap : Bool)
      (activatedIdx : Option Nat) (restriction : Option ManaSpendRestriction)
      (damageYou : Nat) (isMountain : Bool) (prevPending : Pending)
      (powerUp : Bool := false) (exhaust : Bool := false)
      (riders : Array SpellRiderSpec := #[])
      (extraEffect? : Option Effect := none)
      (keepUntilEot : Bool := false)
  | runModalManaEffect (p : PlayerId) (sourceId : ObjectId) (effect : Effect)
  | finishBeginRecruit (p : PlayerId)
  | finishConniveDraws (controller : PlayerId)
      (extraDraws : Array (Nat × ReplacementId))
      (conniveDrawCause : Option EventCause) (stage : ConniveDrawStage := .draws)
  | amass (controller : PlayerId) (subtype : CardSubtype) (n : Nat)
      (attach : Option ObjectId := none) (cause : Option EventCause := none)
  | finishAmassOn (controller : PlayerId) (armyId : ObjectId) (subtype : CardSubtype)
      (n : Nat) (attach : Option ObjectId := none) (stage : AmassStage := .putCounters)
      (cause : Option EventCause := none)
  | finishFreshAmass (controller : PlayerId) (subtype : CardSubtype) (n : Nat)
      (attach : Option ObjectId) (cause : Option EventCause) (startEventIdx : Nat := 0)
  | finishPlaceSearched (p : PlayerId) (fromId : ObjectId) (name : String)
      (tapped : Bool) (cause : Option EventCause)
  | finishSearchAfterPlace (p : PlayerId) (fromId : Option ObjectId)
      (dest : SearchDest) (after : Option Instruction) (fromLibrary : Bool)
      (handRest : Array ObjectId := #[]) (cause : Option EventCause := none)
  | surveilMoveLoop (p : PlayerId) (remainingGy : Array ObjectId) (cause : Option EventCause)
  | finishSurveilPostMove (p : PlayerId) (card : GameObject) (fromId : ObjectId)
      (remainingGy : Array ObjectId) (cause : Option EventCause)
  | finishLibraryLook
  | requestOrderInto (ids : Array ObjectId) (dest : Zone) (log : String)
      (cause : Option EventCause)
  | finishProliferateEachKind (controller : PlayerId) (targetId : ObjectId)
      (remainingKinds : Array CounterKind) (hasPlusOne : Bool)
      (effCause : EventCause)
  | finishProliferateTarget (p : PlayerId) (targetId : ObjectId)
      (remainingKinds : Array CounterKind) (hasPlusOne : Bool)
      (remainingTargets : Array Target) (permIds : Array ObjectId)
      (playerIds : Array PlayerId) (chosenEmpty : Bool)
      (remainingRounds : Nat) (cause : Option EventCause)
  | finishChooseDiscardCard (p : PlayerId) (card : GameObject)
      (remaining : Array PlayerId)
  | finishRecruitDiscard (p : PlayerId) (isLand : Bool)
  | finishBeginOnBattlefield (fromId : ObjectId) (remainingIds : Array ObjectId)
  | loseLifeAfterDraw (p : PlayerId) (life : Nat) (cause : Option EventCause)
  | continueSpellModes (controller : PlayerId) (modeEffects : Array Effect)
      (remainingTargets : Array Target)
      (castFromGraveyard kicked giftPromised : Bool) (chosenX : Option Nat := none)
      (sourceId : Option ObjectId := none)
      (skippedOptionalSlots : Array Nat := #[])
      (lastKnownPower : Option Int := none)
      (lastKnownToughness : Option Int := none)
  | empowerJace (controller : PlayerId) (n : Nat) (stage : EmpowerJaceStage := .initial)
      (targetId : Option ObjectId := none) (cause : Option EventCause := none)
  | destroyPermanentsLoop (remainingIds : Array ObjectId)
      (logMsgAfter : Option String := none)
      (preBattlefield : Option (Array GameObject) := none)
      (cause : Option EventCause := none)
  | sacrificePermanentsLoop (remaining : Array (PlayerId × ObjectId))
      (preBattlefield : Option (Array GameObject) := none)
      (cause : Option EventCause := none)
      (createBeastFor : Option PlayerId := none)
      (passiveLog : Bool := false)
  | enterBattlefieldBatch (controller : PlayerId) (remainingIds : Array ObjectId)
      (entered : Array (ObjectId × String) := #[])
      (useCardOwner : Bool := false) (haste : Bool := false)
      (tapped : Bool := false) (onlyFoodArtifact : Bool := false)
      (entryLog : PutBattlefieldEntryLog := .none)
      (extraEntersWith : CounterBag := #[])
      (cause : Option EventCause := none)
      (preBattlefield : Option (Array GameObject) := none)
      (pauseOnAnyPending : Bool := false)
  | moveBatch (ids : Array ObjectId) (kind : MoveBatchKind)
      (cause : Option EventCause := none)
      (pendingLog : Option (ObjectId × PlayerId × String) := none)
  | putShadowCounter (targetId : ObjectId)
  | finishShadowCounter (targetId : ObjectId) (before : Nat)
  | finishLinkedExileMove (remainingIds : Array ObjectId)
      (preBattlefield : Option (Array GameObject) := none)
      (pendingLog : Option (ObjectId × Zone) := none)
      (enteredFromIds : Array ObjectId := #[])
      (cause : Option EventCause := none)
  | untapPermanentsLoop (remainingIds : Array ObjectId)
      (cause : Option EventCause := none)
      (logged : Bool := false) (sourceId : Option ObjectId := none)
  | millCardsLoop (p : PlayerId) (remainingIds : Array ObjectId)
      (emptyTail : Bool := false) (cause : Option EventCause := none)
      (logCard : Option String := none) (freshCount : Option Nat := none)
  | flickerLoop (remainingIds : Array ObjectId)
      (exiledPreIds : Array ObjectId := #[])
      (enteredFromIds : Array ObjectId := #[])
      (logText : String := "is exiled, then returned to the battlefield")
      (stage : FlickerStage := .exileBatch) (tapped : Bool := false) (onlyLandTapped : Bool := false)
      (clearExileFields : Bool := false) (cause : Option EventCause := none)
      (preBattlefield : Option (Array GameObject) := none)
  | finishMillChooseForHand (p : PlayerId) (preIds : Array ObjectId)
      (types : Array CardType) (matchedPreIds : Array ObjectId)
      (max : Nat) (mustOne : Bool) (allMatches : Bool := false)
      (maxPut : Option Nat := none) (cause : Option EventCause := none)
  | finishPostStep (step : PostStep)
  | setLife (p : PlayerId) (life : Int) (msg : String) (cause : Option EventCause)
  | logMessage (msg : String)
  | counterStackSpell (spellId : ObjectId) (exilePermanent grantFreeCast : Bool)
      (ctrl : Option PlayerId) (cause : Option EventCause)
      (postMove : Bool := false) (name : String := "")
  | returnStackSpell (spellId : ObjectId) (owner : PlayerId) (name : String)
      (postMove : Bool := false)
  | endControlExileLoop (remaining : Array (ObjectId × String × Option PlayerId))
      (cause : Option EventCause := none)
      (pendingLog : Option (ObjectId × String) := none)
      (extraSkipIds : Array ObjectId := #[])
  | runPostCastCleanup (cleanup : PostCastCleanup)
  | continueCheckpointReplay (state : CheckpointReplayState)
  | phaseOutPermanentsLoop (remainingIds : Array ObjectId)
      (cause : Option EventCause := none)
      (preSnaps : Array (ObjectId × EventObject) := #[])
      (preCtrls : Option (Array PreControlEntry) := none)
      (reconcile : Bool := true)
  | phaseInControlled (p : PlayerId) (includeTeammates : Bool := false)
  | phaseInControlledLoop (remainingIds : Array ObjectId)
      (cause : Option EventCause := none)
      (preCtrls : Option (Array PreControlEntry) := none)
      (reconcile : Bool := true)
      (allowDirectSingle : Bool := false)
deriving Inhabited, BEq

/-- One frame on the unified LIFO `Game.tasks` stack stepped by
`Trampoline.runUntilIdleOrPrompt`. Strictly separates atomic work, suspended
`Instruction` interpreter execution, delimited CR 734.1 proposal scopes,
idempotent SBA/leave fixpoints, and explicit control-flow drivers. -/
inductive TaskFrame where
  /-- Atomic rules action, batch close, or loop; never grants priority. -/
  | work (step : WorkStep)
  /-- Suspended unified `Instruction` interpreter state. -/
  | interp (state : InterpState)
  /-- Delimited CR 734.1 unwind boundary keyed by pre-proposal `eventsSize`
  (paired with `Game.proposalCheckpoints` without embedding `CoreGameState`
  in `Game.events`). -/
  | proposalScope (eventsSize : Nat) (caster : PlayerId) (onComplete : ProposalCompleteStep)
  /-- Idempotent CR 704.3 / 800.4a SBA + player-departure fixpoint driver. -/
  | sbaFixpoint (state : SbaFixpointState)
  /-- Explicit top-level control-flow owner (priority, resolution, turns, ward, concede). -/
  | driver (owner : ControlDriver)
deriving Inhabited, BEq

/-- One frame of mid-resolution continuation state (CR 608.2). Grouping the
active resolution registers plus `resolvingContext`, `resolvingSpell`,
`resolvingAbility`, `resolvingDivision`, `afterRandom`, `resolutionFinish`,
and `stepEnv` into a frame on `Game.continuations` prevents nested resolution
choices (reflexive triggers, cast-during-resolution) from clobbering outer frames. -/
structure ContinuationFrame where
  /-- Draw these cards after the current scry finishes (e.g. Hithlain Knots). -/
  pendingDrawAfterScry : Option (PlayerId × Nat) := none
  /-- Tokens created by the most recent `createKindTokens` call, so a following
  step can haste them or exclude them from a counter/pump effect. -/
  recentTokenIds : Array ObjectId := #[]
  /-- Copies a player may still cast without paying their mana costs as an
  ability resolves, with the mana value left (Uldaros Theorix). -/
  pendingFreeCopies : Option (PlayerId × Array ObjectId × Nat × Nat) := none
  /-- Spells exiled by a resolving ability that may still be cast without
  paying their mana costs, and how many casts remain (Doom Reigns Supreme). -/
  pendingMayCastFromExile : Option (PlayerId × Array ObjectId × Nat) := none
  /-- Full `ResolutionCastSpec` preserved alongside `pendingMayCastFromExile` so multi-cast
  reopening honors free/paid mode, `landsAllowed`, `filter`, `maxManaValue?`, payment
  modifiers, and `ceaseCopiesOnFinish` (CR 608.2g / 707.12). -/
  pendingMayCastSpec : Option ResolutionCastSpec := none
  /-- Deferred post-cast cleanup (Cascade / Gríma / Cosmic Cube library bottoming
  or CR 704.5e copy cease-to-exist) run when the proposed cast completes or reverses. -/
  postCastCleanup : Option PostCastCleanup := none
  /-- After the pending surveil, a card with mana value at most this put into the graveyard goes to hand. -/
  surveilReturnMvAtMost : Option Nat := none
  /-- Source of the current connive action, if any (MSH / CR 701.50). -/
  conniveSource : Option ObjectId := none
  /-- Remaining discards for Thirst for Knowledge (MSH 344). -/
  thirstDiscardsLeft : Nat := 0
  /-- Discarding a card of this type finishes `thirstDiscardsLeft` early. -/
  thirstDiscardType : CardType := .artifact
  /-- Remaining discards for a required multi-card discard. -/
  pendingDiscardsLeft : Nat := 0
  /-- Per-player discard count for a multi-player `beginDiscardCards` instruction. -/
  discardCountPerPlayer : Nat := 0
  /-- Shared `(batchId, startEventIdx)` kept open across non-Thirst multi-card /
  multi-player `beginDiscardCards` prompts (CR 603.2c / 701.9b). -/
  discardBatch : Option (BatchId × Nat) := none
  /-- Pre-replaced single-token `ProposedTokenBatch`es staged across entering-attacking
  target choices (`createAndMarkTokensAttacking` -> `commitEnteringAttackItems`). -/
  stagedAttackTokenBatches : Array ProposedTokenBatch := #[]
  /-- Active resolving source object id and controller across pending resolution
  choices and delayed triggered abilities (CR 608 / 610.1). -/
  resolvingContext : Option (Option ObjectId × PlayerId) := none
  /-- Active one-shot `EventCause` carried across a multi-step resolution choice
  before the chosen cards move (CR 608.2c). -/
  stashedCause : Option EventCause := none
  /-- The spell whose effect is currently resolving (CR 608.2). -/
  resolvingSpell : Option ObjectId := none
  /-- The activated or triggered ability currently resolving (CR 608.2). -/
  resolvingAbility : Option ObjectId := none
  /-- Modes announced when the resolving stack ability was put onto the stack (CR 603.3c / 700.2). -/
  resolvingModes : Option (Array Nat) := none
  /-- Damage assigned to each target of the resolving divided-damage ability (CR 601.2d). -/
  resolvingDivision : Array Nat := #[]
  /-- Optional target-slot indices skipped when announcing the resolving spell or ability (CR 601.2c / 608.2b). -/
  resolvingSkippedSlots : Array Nat := #[]
  /-- Resolution-scoped continuation after a `--norandom` result is applied. -/
  afterRandom : AfterRandom := .none
  /-- Deferred CR 608.2n / 608.2p / 608.3 completion step for the resolving stack object. -/
  resolutionFinish : Option ResolutionFinish := none
  /-- Deferred `StackObjectEvent.resolved` payload waiting on an ETB replacement
  or as-enters choice opened during `resolutionFinish`. -/
  pendingResolvedEvent : Option (EventObject × PlayerId × EventCause) := none
  /-- Lexical `stepEnv` bindings from bound `Instruction.bind` steps and interactive choices (CR 608.2c / 614.6). -/
  stepEnv : Array (VarId × StepOutcome) := #[]
deriving Inhabited, BEq

/-- Internal engine state mutations that are not rules-level occurrences. -/
inductive EngineChange where
  /-- Update a player's pregame/format state. -/
  | player (p : PlayerId) (c : PlayerChange)
  | addPlayer (pl : Player)
  /-- Materialize a non-token `GameObject` directly into `g.objects` and its zone
  (pregame deck/sideboard cards, CR 114 command-zone emblems/effect objects,
  CR 602.2a proposed stack abilities, and test fixtures). `isInitial` is `true`
  when `obj.id` did not previously exist in `g.objects` and `false` for in-place
  updates. -/
  | materializeObject (obj : GameObject) (libraryPosition : Option LibraryPosition := none)
      (isInitial : Bool := true)
  /-- Update an object's non-rules engine metadata. -/
  | object (id : ObjectId) (c : ObjectChange)
  /-- Update the stack. -/
  | removeStackEntry (objectId : ObjectId)
  | pushStack (e : StackEntry)
  | popStack
  | stackEntry (objectId : ObjectId) (c : StackEntryChange)
  /-- Update or delimit the proposed spell or ability (CR 601.2 / 602.2 / 734.1). -/
  | proposedSpell (v : Option ProposedSpell)
  | proposal (c : ProposalChange)
  | proposalChanges (cs : Array ProposalChange)
  | pushProposalScope (caster : PlayerId) (onComplete : ProposalCompleteStep)
  | clearProposalScope
  | beginProposalAction (kind : ProposalActionKind)
  | endProposalAction
  /-- Update the unified LIFO `Game.tasks` stack. -/
  | pushTask (frame : TaskFrame)
  | popTask
  | insertTask (idx : Nat) (frame : TaskFrame)
  | setTasks (frames : Array TaskFrame)
  /-- Journal or clear an open rules-event batch paused on a player choice (CR 616.1).
  Production pauses store only `startIdx?` (reconstructed on replay without
  embedding board snapshots in `Game.events`); `snapshot?` is `some` only for
  explicit custom snapshots. -/
  | pauseBatch (batchId : BatchId) (cause : Option EventCause)
      (startIdx? : Option Nat := none) (snapshot? : Option OpenBatchSnapshot := none)
  | setPausedBatchCause (cause : Option EventCause)
  | clearPausedBatch
  /-- Update the continuation frame stack. -/
  | pushContinuationFrame (frame : ContinuationFrame)
  | popContinuationFrame
  | continuation (c : ContinuationChange)
  /-- Update game fields. -/
  | priority (v : PlayerId)
  | pendingBlockerAssignments (v : Array CreatureCombatAssignment)
  | startingPlayer (v : PlayerId)
  | pending (v : Pending)
  | nextEffectId (v : Nat)
  | pregameRandom (v : PregameRandom)
  | log (v : Array String)
  | logMsg (msg : String)
  | format (v : Format)
  | brawl (v : Bool)
  | consecutivePasses (v : Nat)
  | cleanupGivesPriority (v : Bool)
  | awaitingOpeningBegin (v : Bool)
  | mulliganToDeclare (v : Array PlayerId)
  | willMulligan (v : Array PlayerId)
  | pushWillMulligan (p : PlayerId)
  | mulliganToBottom (v : Array PlayerId)
  | blockersQueue (v : Array PlayerId)
  | waitingTriggers (v : Array WaitingTrigger)
  | enqueueWaitingTriggers (wts : Array WaitingTrigger)
  | queueLinkedExile (ids : Array ObjectId)
  | clearQueuedLinkedExile
  | queuePfeCheck (oid : ObjectId)
  | clearPfeCheck (oids : Array ObjectId)
  | logPlayFromExileExpired (oid : ObjectId) (name : String)
  | replacementOrder (ids : Array ReplacementId)
  | castingFromTop (v : Bool)
  | sbaChecked
deriving Inhabited, BEq

/-- One change to the game, without the turn number. -/
inductive GameChange where
  | rules (e : RulesEvent)
  | engine (c : EngineChange)
deriving Inhabited, BEq

/-- A game state change on a given turn (CR 500). `Game.events` records each
one that happens. Every `RulesEvent` carries an explicit `EventCause`;
internal `EngineChange` mutations are cause-free. -/
inductive GameEvent where
  | rules (turn : Nat) (e : RulesEvent) (cause : EventCause) (batch : Option BatchId := none)
  | engine (turn : Nat) (c : EngineChange) (batch : Option BatchId := none)
deriving Inhabited, BEq

def EngineChange.toReplayable? : EngineChange → Option ReplayableEngineChange
  | .player p c => some (.player p c)
  | .addPlayer pl => some (.addPlayer pl)
  | .materializeObject obj libPos isInitial => some (.materializeObject obj libPos isInitial)
  | .object id c => some (.object id c)
  | .removeStackEntry oid => some (.removeStackEntry oid)
  | .pushStack e => some (.pushStack e)
  | .popStack => some .popStack
  | .stackEntry oid c => some (.stackEntry oid c)
  | .continuation c => some (.continuation c)
  | .priority v => some (.priority v)
  | .pendingBlockerAssignments v => some (.pendingBlockerAssignments v)
  | .startingPlayer v => some (.startingPlayer v)
  | .nextEffectId v => some (.nextEffectId v)
  | .pregameRandom v => some (.pregameRandom v)
  | .log v => some (.log v)
  | .logMsg msg => some (.logMsg msg)
  | .format v => some (.format v)
  | .brawl v => some (.brawl v)
  | .consecutivePasses v => some (.consecutivePasses v)
  | .cleanupGivesPriority v => some (.cleanupGivesPriority v)
  | .awaitingOpeningBegin v => some (.awaitingOpeningBegin v)
  | .mulliganToDeclare v => some (.mulliganToDeclare v)
  | .willMulligan v => some (.willMulligan v)
  | .pushWillMulligan p => some (.pushWillMulligan p)
  | .mulliganToBottom v => some (.mulliganToBottom v)
  | .blockersQueue v => some (.blockersQueue v)
  | .queuePfeCheck oid => some (.queuePfeCheck oid)
  | .clearPfeCheck oids => some (.clearPfeCheck oids)
  | .logPlayFromExileExpired oid name => some (.logPlayFromExileExpired oid name)
  | .castingFromTop v => some (.castingFromTop v)
  | .sbaChecked => some .sbaChecked
  | .proposedSpell _ | .proposal _ | .proposalChanges _
  | .pushProposalScope .. | .clearProposalScope
  | .beginProposalAction _ | .endProposalAction
  | .pushTask _ | .popTask | .insertTask .. | .setTasks _
  | .pauseBatch .. | .setPausedBatchCause _ | .clearPausedBatch
  | .pushContinuationFrame _ | .popContinuationFrame
  | .pending _ | .waitingTriggers _ | .enqueueWaitingTriggers _
  | .queueLinkedExile _ | .clearQueuedLinkedExile | .replacementOrder _ => none

def ReplayableEngineChange.toEngineChange : ReplayableEngineChange → EngineChange
  | .player p c => .player p c
  | .addPlayer pl => .addPlayer pl
  | .materializeObject obj libPos isInitial => .materializeObject obj libPos isInitial
  | .object id c => .object id c
  | .removeStackEntry oid => .removeStackEntry oid
  | .pushStack e => .pushStack e
  | .popStack => .popStack
  | .stackEntry oid c => .stackEntry oid c
  | .continuation c => .continuation c
  | .priority v => .priority v
  | .pendingBlockerAssignments v => .pendingBlockerAssignments v
  | .startingPlayer v => .startingPlayer v
  | .nextEffectId v => .nextEffectId v
  | .pregameRandom v => .pregameRandom v
  | .log v => .log v
  | .logMsg msg => .logMsg msg
  | .format v => .format v
  | .brawl v => .brawl v
  | .consecutivePasses v => .consecutivePasses v
  | .cleanupGivesPriority v => .cleanupGivesPriority v
  | .awaitingOpeningBegin v => .awaitingOpeningBegin v
  | .mulliganToDeclare v => .mulliganToDeclare v
  | .willMulligan v => .willMulligan v
  | .pushWillMulligan p => .pushWillMulligan p
  | .mulliganToBottom v => .mulliganToBottom v
  | .blockersQueue v => .blockersQueue v
  | .queuePfeCheck oid => .queuePfeCheck oid
  | .clearPfeCheck oids => .clearPfeCheck oids
  | .logPlayFromExileExpired oid name => .logPlayFromExileExpired oid name
  | .castingFromTop v => .castingFromTop v
  | .sbaChecked => .sbaChecked

/-- Filter and project a `GameEvent` into a CR 734.1 `CheckpointReplayEvent`,
dropping proposal/trigger/batch/continuation scaffolding (`none`). -/
def GameEvent.toCheckpointReplayEvent? : GameEvent → Option CheckpointReplayEvent
  | .rules _ (.triggerQueue (.triggered ..)) _ _
  | .rules _ (.delayedTrigger (.consumed ..)) _ _ => none
  | .rules t r cause batch => some (.rules t r cause batch)
  | .engine t c batch => c.toReplayable?.map (fun rc => .engine t rc batch)

/-- Re-embed a CR 734.1 `CheckpointReplayEvent` as a `GameEvent`. -/
def CheckpointReplayEvent.toGameEvent : CheckpointReplayEvent → GameEvent
  | .rules t r cause batch => .rules t r cause batch
  | .engine t c batch => .engine t c.toEngineChange batch

/-- Whether `f` is any top-level control-flow driver frame. -/
@[inline] def TaskFrame.isDriver : TaskFrame → Bool
  | .driver _ => true
  | _ => false

/-- Whether `f` owns post-work control flow (priority grant, turn progression,
ward completion, or concession tail). Deliberately excludes `.driver .finishResolution`,
so a bare `resolveTop` test fixture without an enclosing priority driver does not
invent a priority grant unless a prompt is answered through a player decision. -/
@[inline] def TaskFrame.isControlOwner : TaskFrame → Bool
  | .driver (.receivePriority ..)
  | .driver (.turnStep _)
  | .driver .afterWard
  | .driver (.concedeTail _) => true
  | _ => false

/-- Whether `f` is a delimited CR 734.1 proposal scope boundary. -/
@[inline] def TaskFrame.isProposalScope : TaskFrame → Bool
  | .proposalScope .. => true
  | _ => false

/-- Pre-proposal `eventsSize` checkpoint key if `f` is a `.proposalScope`. -/
@[inline] def TaskFrame.proposalScopeEventsSize? : TaskFrame → Option Nat
  | .proposalScope evSz _ _ => some evSz
  | _ => none

/-- Whether `f` is an interactive-suppressed CR 734.1 checkpoint replay frame. -/
@[inline] def TaskFrame.hasSuppressedCheckpointReplay : TaskFrame → Bool
  | .work (.continueCheckpointReplay st) => st.suppressInteractive
  | _ => false

/-- Record that `p` left the game on any `.restorePending`, `.sbaFixpoint`, or
`.concedeTail` frame so prompt restoration re-runs `redirectPendingAfterLeave`
once pauses complete (CR 616.1 / 800.4). -/
def TaskFrame.appendDeparted (p : PlayerId) : TaskFrame → TaskFrame
  | .work (.restorePending pend promptLog dep rw) =>
    .work (.restorePending pend promptLog (if dep.contains p then dep else dep.push p) rw)
  | .sbaFixpoint st =>
    .sbaFixpoint { st with departed := if st.departed.contains p then st.departed else st.departed.push p }
  | .driver (.concedeTail st) =>
    .driver (.concedeTail { st with
      departed := if st.departed.contains p then st.departed else st.departed.push p })
  | other => other

def TaskFrame.appendDepartedMany (dep : Array PlayerId) (f : TaskFrame) : TaskFrame :=
  dep.foldl (fun acc p => acc.appendDeparted p) f

namespace EngineChange
@[inline] def pendingDrawAfterScry (v : Option (PlayerId × Nat)) : EngineChange := .continuation (.pendingDrawAfterScry v)
@[inline] def recentTokenIds (v : Array ObjectId) : EngineChange := .continuation (.recentTokenIds v)
@[inline] def pendingFreeCopies (v : Option (PlayerId × Array ObjectId × Nat × Nat)) : EngineChange := .continuation (.pendingFreeCopies v)
@[inline] def pendingMayCastFromExile (v : Option (PlayerId × Array ObjectId × Nat))
    (spec? : Option ResolutionCastSpec := none) : EngineChange :=
  .continuation (.pendingMayCastFromExile v spec?)
@[inline] def postCastCleanup (v : Option PostCastCleanup) : EngineChange := .continuation (.postCastCleanup v)
@[inline] def surveilReturnMvAtMost (v : Option Nat) : EngineChange := .continuation (.surveilReturnMvAtMost v)
@[inline] def conniveSource (v : Option ObjectId) : EngineChange := .continuation (.conniveSource v)
@[inline] def thirstDiscardsLeft (v : Nat) : EngineChange := .continuation (.thirstDiscardsLeft v)
@[inline] def thirstDiscardType (v : CardType) : EngineChange := .continuation (.thirstDiscardType v)
@[inline] def pendingDiscardsLeft (v : Nat) : EngineChange := .continuation (.pendingDiscardsLeft v)
@[inline] def discardCountPerPlayer (v : Nat) : EngineChange := .continuation (.discardCountPerPlayer v)
@[inline] def discardBatch (v : Option (BatchId × Nat)) : EngineChange := .continuation (.discardBatch v)
@[inline] def stagedAttackTokenBatches (v : Array ProposedTokenBatch) : EngineChange := .continuation (.stagedAttackTokenBatches v)
@[inline] def stashedCause (v : Option EventCause) : EngineChange := .continuation (.stashedCause v)
@[inline] def resolvingSpell (v : Option ObjectId) : EngineChange := .continuation (.resolvingSpell v)
@[inline] def resolvingAbility (v : Option ObjectId) : EngineChange := .continuation (.resolvingAbility v)
@[inline] def resolvingDivision (v : Array Nat) : EngineChange := .continuation (.resolvingDivision v)
@[inline] def resolvingSkippedSlots (v : Array Nat) : EngineChange := .continuation (.resolvingSkippedSlots v)
@[inline] def afterRandom (v : AfterRandom) : EngineChange := .continuation (.afterRandom v)
@[inline] def resolutionFinish (v : Option ResolutionFinish) : EngineChange := .continuation (.resolutionFinish v)
@[inline] def pendingResolvedEvent (v : Option (EventObject × PlayerId × EventCause)) : EngineChange := .continuation (.pendingResolvedEvent v)
@[inline] def stepEnv (v : Array (VarId × StepOutcome)) : EngineChange := .continuation (.stepEnv v)
@[inline] def bindStepOutcome (v : VarId) (o : StepOutcome) : EngineChange := .continuation (.bindStepOutcome v o)
end EngineChange

namespace GameEvent

/-- Turn number on which `e` occurred. -/
@[inline] def turn : GameEvent → Nat
  | .rules t .. | .engine t .. => t

/-- Batch identifier of `e` (`none` for unstamped engine changes or unbatched/proposed events). -/
@[inline] def batch : GameEvent → Option BatchId
  | .rules _ _ _ b | .engine _ _ b => b

/-- Return `e` stamped with `b`. -/
@[inline] def withBatch (e : GameEvent) (b : BatchId) : GameEvent :=
  match e with
  | .rules t r c _ => .rules t r c (some b)
  | .engine t c _ => .engine t c (some b)

/-- Tagged rules/engine payload of `e`. -/
@[inline] def change : GameEvent → GameChange
  | .rules _ r .. => .rules r
  | .engine _ c .. => .engine c

/-- `some cause` for a `RulesEvent`, or `none` for a cause-free `EngineChange`. -/
@[inline] def cause? : GameEvent → Option EventCause
  | .rules _ _ c _ => some c
  | .engine .. => none

/-- `object` moved from `fromZone` to `toZone` (CR 400.6 / 400.7). -/
def moved (turn : Nat) (before : EventObject) (fromZone toZone : Zone)
    (sacrificed : Bool := false) (discarded : Bool := false)
    (after : Option EventObject := none)
    (verb : Option ZoneVerb := none)
    (actor : Option PlayerId := none)
    (entersWith : CounterBag := #[])
    (libraryPosition : Option LibraryPosition := none)
    (cause : EventCause) : GameEvent :=
  let v :=
    match verb with
    | some v => v
    | none =>
      if sacrificed then .sacrifice
      else if discarded then .discard
      else if toZone == .exile then .exile
      else if toZone == .stack then .cast
      else .put
  let beforeObj := { before with zone := fromZone }
  let afterObj :=
    match after with
    | some a => { a with zone := toZone }
    | none =>
      { before with
        zone := toZone
        controller := if toZone == .battlefield || toZone == .stack then before.controller else none
        tapped := false
        attacking := false
        blocked := false
        attackingAlone := false
        blocking := false
        attachedTo := none
        counters := if toZone == .battlefield then entersWith else #[] }
  let actor' :=
    match actor with
    | some a => some a
    | none =>
      if sacrificed || v == .sacrifice then before.controller.orElse (fun _ => some before.owner)
      else if discarded || v == .discard then
        match fromZone with
        | .hand p => some p
        | _ => some before.owner
      else none
  rules turn
    (.zone (.moved beforeObj afterObj fromZone toZone v actor' entersWith libraryPosition))
    cause

/-- `player` drew `card` as the `nth` card this turn (CR 121.1 / 400.7). -/
def drew (turn : Nat) (player : PlayerId) (card : ObjectId) (nth : Nat)
    (firstOfOwnDrawStep : Bool := false)
    (before : Option EventObject := none)
    (after : Option EventObject := none)
    (cause : EventCause) : GameEvent :=
  let b := before.getD { id := some card, owner := player, zone := .library player }
  let a := after.getD { b with id := some card, owner := player, zone := .hand player }
  rules turn
    (.zone (.moved b a (.library player) (.hand player) (.draw nth firstOfOwnDrawStep) (some player)))
    cause

/-- `player` gained or lost life (CR 119.2 / 119.3). -/
def life (turn : Nat) (player : PlayerId) (amount : Nat)
    (gained : Bool := false) (fromDamage : Bool := false) (combat : Bool := false)
    (cause : EventCause) : GameEvent :=
  let ev :=
    if gained then LifeEvent.gained player amount
    else .lost player amount fromDamage combat
  rules turn (.life ev) cause

/-- Damage was dealt to an object (CR 120.3 / 120.4b). -/
def damaged (turn : Nat) (source : EventObject) (object : EventObject)
    (amount : Nat) (combat : Bool := false)
    (cause : EventCause) : GameEvent :=
  rules turn (.damage (.dealt #[{
    source := source
    recipient := .permanent object
    amount := amount
    combat := combat }])) cause

/-- Damage was dealt to a player (CR 120.3a / 120.4b). -/
def damagedPlayer (turn : Nat) (source : EventObject) (player : PlayerId)
    (amount : Nat) (combat : Bool := false)
    (cause : EventCause) : GameEvent :=
  rules turn (.damage (.dealt #[{
    source := source
    recipient := .player player
    amount := amount
    combat := combat }])) cause

/-- Result of damage to a creature (CR 120.3e): marks `amount` damage on `object`. -/
def damageMarked (turn : Nat) (object : ObjectId) (amount : Nat)
    (cause : EventCause) : GameEvent :=
  rules turn (.damage (.marked object amount)) cause

/-- Result of cleanup (CR 514.2) or regeneration (CR 701.19a): clears marked damage. -/
def damageMarkedCleared (turn : Nat) (objects : Array ObjectId)
    (cause : EventCause) : GameEvent :=
  rules turn (.damage (.markedCleared objects)) cause

/-- Damage that was prevented (CR 615.1 / 615.6). -/
def damagePrevented (turn : Nat) (source : EventObject)
    (recipient : DamageRecipient) (amount : Nat)
    (cause : EventCause) : GameEvent :=
  rules turn (.damage (.prevented source recipient amount)) cause

/-- Combat damage was assigned by attacking (`forAttackers`) or blocking
creatures (CR 510.1 / 510.4 / 703.4k). -/
def combatDamageAssigned (turn : Nat) (forAttackers : Bool)
    (assignments : Array CreatureCombatAssignment)
    (firstStrike : Bool := false)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.combat (.damageAssigned firstStrike forAttackers assignments))
    (cause.getD (.turnBased (.assignCombatDamage firstStrike)))

/-- `player` proposed casting `obj` from `fromZone` (CR 601.2a). -/
def proposed (turn : Nat) (obj : ObjectId) (player : PlayerId)
    (fromZone : Zone) (way : CastWay := .normal)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.cast (.proposed obj player fromZone way))
    (cause.getD (.gameRule .spellCast))

/-- `obj` had its modes, X value, and/or additional costs announced (CR 601.2b). -/
def announced (turn : Nat) (obj : ObjectId) (modes : Array Nat := #[])
    (x : Option Nat := none) (costs : Array AdditionalCostChoice := #[])
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.cast (.announced obj modes x costs))
    (cause.getD (.gameRule .spellCast))

/-- `obj` had its targets and/or damage division chosen (CR 601.2c–d). -/
def targeted (turn : Nat) (obj : ObjectId) (targets : Array Target)
    (division : Array Nat := #[])
    (skippedOptionalSlots : Array Nat := #[])
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.cast (.targeted obj targets division skippedOptionalSlots))
    (cause.getD (.gameRule .spellCast))

/-- `player` cast `spell` from `fromZone` (CR 601.2i). -/
def spellCast (turn : Nat) (player : PlayerId) (spell : EventObject) (fromZone : Zone)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.cast (.spellCast spell player fromZone))
    (cause.getD (.gameRule .spellCast))

/-- `player` declared `decls` as attackers (CR 508.1k / 508.3d). -/
def attackersDeclared (turn : Nat) (player : PlayerId)
    (decls : Array (EventObject × AttackTarget))
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.combat (.attackersDeclared player decls))
    (cause.getD (.turnBased .declareAttackers))

/-- `creature` entered the battlefield attacking or was made attacking by an effect (CR 508.4). -/
def becameAttacking (turn : Nat) (creature : EventObject) (target : AttackTarget)
    (cause : EventCause) : GameEvent :=
  rules turn (.combat (.becameAttacking creature target)) cause

/-- `player` declared `decls` as blockers (CR 509.1g). -/
def blockersDeclared (turn : Nat) (player : PlayerId)
    (decls : Array (EventObject × ObjectId))
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.combat (.blockersDeclared player decls))
    (cause.getD (.turnBased .declareBlockers))

/-- `attacker` became blocked by `blockers` (CR 509.1h / 509.3c). -/
def becameBlocked (turn : Nat) (attacker : EventObject) (blockers : Array ObjectId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.combat (.becameBlocked attacker blockers))
    (cause.getD (.turnBased .declareBlockers))

/-- `attacker` remained unblocked after blockers were declared (CR 509.1h / 509.3g). -/
def remainedUnblocked (turn : Nat) (attacker : EventObject)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.combat (.remainedUnblocked attacker))
    (cause.getD (.turnBased .declareBlockers))

/-- `player` attacked `whom` with `attacker` (CR 508.1). -/
def attacked (turn : Nat) (player : PlayerId) (attacker : EventObject) (whom : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.combat (.attackersDeclared player #[(attacker, .player whom)]))
    (cause.getD (.turnBased .declareAttackers))

/-- `object` became tapped or untapped by a tap action (CR 701.26a). `nowTapped` is the result. -/
def tapped (turn : Nat) (object : EventObject) (nowTapped : Bool := true)
    (duringControllersTurn : Bool := false)
    (cause : EventCause) : GameEvent :=
  if nowTapped then
    rules turn (.permanent (.tapped object duringControllersTurn)) cause
  else
    rules turn (.permanent (.untapped object)) cause

/-- `actor` exerted `object` (CR 701.43a). -/
def exerted (turn : Nat) (object : EventObject) (actor : PlayerId)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.exerted object actor)) cause

/-- `player`'s next-untap-step exert lock on `object` expired (CR 701.43a). -/
def exertCleared (turn : Nat) (object : EventObject) (player : PlayerId)
    (cause : EventCause := .turnBased .untapAll) : GameEvent :=
  rules turn (.permanent (.exertCleared object player)) cause

/-- Counters were put on or removed from `object` (CR 122.1). -/
def counters (turn : Nat) (player : Option PlayerId) (object : EventObject)
    (kind : CounterKind) (n : Nat) (removed : Bool := false)
    (cause : EventCause) : GameEvent :=
  let delta := if removed then CounterDelta.removed n else .put n
  rules turn (.permanent (.counters (.object object) kind delta player)) cause

/-- `player` scried or surveilled (CR 701.22 / 701.25 / 610.1). `n` cards were looked at. `asked` is the
printed number; it defaults to `n`. -/
def looked (turn : Nat) (player : PlayerId) (n : Nat) (surveil : Bool := false)
    (asked : Nat := n) (id : Option EffectId := none)
    (top : Array ObjectId := #[]) (rest : Array ObjectId := #[])
    (cause : Option EventCause := none) : GameEvent :=
  let ev : PlayerEvent :=
    if surveil then .surveilled player top rest n asked
    else .scried player top rest n asked
  rules turn (.player ev) (cause.getD (.oneShotEffect id none (some player)))

/-- `player` created `object` (CR 111 / 701.7 / 707.10). -/
def created (turn : Nat) (player : PlayerId) (object : EventObject)
    (cause : EventCause) : GameEvent :=
  rules turn (.zone (.created object player)) cause

/-- `object` ceased to exist (CR 704.5d / 704.5e / 111.7). -/
def ceasedToExist (turn : Nat) (object : EventObject)
    (cause : EventCause) : GameEvent :=
  rules turn (.zone (.ceasedToExist object)) cause

/-- `player` began a turn (CR 500.1 / 500.7). -/
def turnBegan (turn : Nat) (player : PlayerId) (extra : Bool := false)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.turnBegan player extra))
    (cause.getD (.gameRule .stepAdvance))

/-- `phase` began (CR 500.1). -/
def phaseBegan (turn : Nat) (phase : Phase)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.phaseBegan phase))
    (cause.getD (.gameRule .stepAdvance))

/-- `step` began on `active`'s turn (CR 500.1). -/
def stepBegan (turn : Nat) (step : Step) (active : PlayerId := ⟨0⟩)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.stepBegan step active))
    (cause.getD (.gameRule .stepAdvance))

/-- `step` ended (CR 500.1). -/
def stepEnded (turn : Nat) (step : Step)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.stepEnded step))
    (cause.getD (.gameRule .stepAdvance))

/-- `phase` ended (CR 500.1). -/
def phaseEnded (turn : Nat) (phase : Phase)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.phaseEnded phase))
    (cause.getD (.gameRule .stepAdvance))

/-- `player`'s turn ended (CR 500.1 / 514). -/
def turnEnded (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.turnEnded player))
    (cause.getD (.gameRule .stepAdvance))

/-- `player` was granted an extra turn after `after` (CR 500.7). -/
def extraTurnAdded (turn : Nat) (player : PlayerId) (after : TurnRef := .current)
    (cause : EventCause) (rule? : Option RuleModification := none) : GameEvent :=
  rules turn (.turn (.extraTurnAdded player after rule?)) cause

/-- An extra `phase` was added after `afterPhase` (CR 500.8). -/
def extraPhaseAdded (turn : Nat) (phase : Phase) (afterPhase : PhaseRef := .current)
    (followedByMain : Bool := false) (untapAttackedAtStart : Bool := false)
    (cause : EventCause) : GameEvent :=
  rules turn (.turn (.extraPhaseAdded phase afterPhase followedByMain untapAttackedAtStart)) cause

/-- An extra `step` was added at `anchor` (CR 500.9). -/
def extraStepAdded (turn : Nat) (step : Step) (anchor : StepAnchor)
    (cause : EventCause) : GameEvent :=
  rules turn (.turn (.extraStepAdded step anchor)) cause

/-- Departed `player`'s turn would have begun here (CR 702.26m–n / 800.4j). -/
def departedTurnSkipped (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.departedTurnSkipped player))
    (cause.getD (.gameRule .stepAdvance))

/-- The step or phase changed (CR 500.1). -/
def stepped (turn : Nat) (step : Step) (active : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.stepBegan step active)) (cause.getD (.gameRule .stepAdvance))

/-- `player` activated an ability `ability` of `source` (CR 602.2b / 605.3b). -/
def abilityActivated (turn : Nat) (ability : ObjectId) (source : EventObject)
    (player : PlayerId) (kind : ActivationKind)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.cast (.abilityActivated ability source player kind))
    (cause.getD (.gameRule .abilityActivated))

/-- `ability` on `source` triggered for `controller` from batch `origin` (CR 603.2). -/
def triggered (turn : Nat) (source : EventObject) (controller : PlayerId)
    (ability : TriggeredAbility) (origin : BatchId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.triggerQueue (.triggered source controller ability origin))
    (cause.getD (.gameRule .triggeredAbility))

/-- A triggered ability of `source` was put on the stack as `stackObj` (CR 603.3). -/
def triggerPutOnStack (turn : Nat) (stackObj : ObjectId) (source : EventObject)
    (controller : PlayerId) (spec : StackTriggerSpec := {})
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.triggerQueue (.putOnStack stackObj source controller spec))
    (cause.getD (.gameRule .triggeredAbility))

/-- Mode `mode` of a modal triggered ability on `source` was chosen (CR 603.3c / 700.2). -/
def triggerModeChosen (turn : Nat) (source : ObjectId) (mode : Nat)
    (lifetime : Bool := false)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.triggerQueue (.modeChosen source mode lifetime))
    (cause.getD (.gameRule .triggeredAbility))

/-- `original` on the stack was copied as `copy` under `controller`'s control (CR 707.10). -/
def stackObjectCopied (turn : Nat) (original : ObjectId) (copy : EventObject)
    (controller : PlayerId)
    (cause : EventCause) : GameEvent :=
  rules turn (.stackObject (.copied original copy controller)) cause

/-- `obj` was removed from the stack on resolution because its intervening “if” condition failed or all its targets were illegal (CR 603.4 / 608.2a / 608.2b). -/
def removedOnResolution (turn : Nat) (obj : EventObject)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.stackObject (.removedOnResolution obj))
    (cause.getD (.gameRule .abilityFinishedResolving))

/-- `obj` resolved (`nth` counted resolution for this ability on `turn`, or `0`
for uncounted CR 608.2n / 608.3 stack resolution; CR 608 / 610.1). -/
def resolved (turn : Nat) (player : PlayerId) (nth : Nat) (obj : EventObject)
    (id : Option EffectId := none)
    (sourceId : Option ObjectId := none)
    (ability : Option TriggeredAbility := none)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.stackObject (.resolved obj nth sourceId ability))
    (cause.getD (.oneShotEffect id (sourceId.orElse (fun _ => obj.id)) (some player)))

/-- `attachment` became attached to `host` (CR 701.3a / 303.4 / 301.5). -/
def attached (turn : Nat) (attachment : EventObject) (host : ObjectId)
    (previous : Option ObjectId := none)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.attached attachment host previous)) cause

/-- `attachment` became unattached from `fromHost` (CR 701.3d / 704.5n / 704.5p). -/
def unattached (turn : Nat) (attachment : EventObject) (fromHost : ObjectId)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.unattached attachment fromHost)) cause

/-- `object` gained or lost designation `d` (CR 400.7 / 701.15b / 701.54b / 903.3). -/
def designation (turn : Nat) (object : EventObject) (d : PermanentDesignation)
    (gained : Bool := true) (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.designation object d gained)) cause

/-- `object` phased out (CR 702.26b / 702.26g). -/
def phasedOut (turn : Nat) (object : EventObject) (indirectly : Bool := false)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.phasedOut object indirectly)) cause

/-- `object` phased in (CR 702.26c / 702.26g). -/
def phasedIn (turn : Nat) (object : EventObject) (indirectly : Bool := false)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.phasedIn object indirectly)) cause

/-- `object` transformed (CR 701.27a / 712.15). -/
def transformed (turn : Nat) (object : EventObject) (nowBackFace : Bool)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.transformed object nowBackFace)) cause

/-- `object` was turned face up (CR 116.2b / 708.8). -/
def turnedFaceUp (turn : Nat) (object : EventObject)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.turnedFaceUp object)) cause

/-- `object` was turned face down (CR 708.2). -/
def turnedFaceDown (turn : Nat) (object : EventObject)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.turnedFaceDown object)) cause

/-- `player` beheld `quality` (CR 701.4). -/
def beheld (turn : Nat) (player : PlayerId) (quality : CardSubtype)
    (cause : EventCause) : GameEvent :=
  rules turn (.player (.beheld player quality)) cause

/-- `player` added `units` of mana to their mana pool (CR 106.4 / 605.3b). -/
def manaAdded (turn : Nat) (player : PlayerId) (units : Array ManaUnit)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.manaAdded player units))
    (cause.getD (.gameRule .abilityActivated))

/-- `player` spent `units` of mana for `forObject` (CR 118.3 / 601.2h). -/
def manaSpent (turn : Nat) (player : PlayerId) (units : Array ManaUnit)
    (forObject : Option ObjectId := none)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.manaSpent player units forObject))
    (cause.getD (.costPayment .mana player forObject))

/-- `player` looked at `cards`. -/
def lookedAt (turn : Nat) (player : PlayerId) (cards : Array ObjectId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.lookedAt player cards))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `player` revealed `cards` (CR 701.20). -/
def revealed (turn : Nat) (player : PlayerId) (cards : Array ObjectId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.revealed player cards))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `player` searched `libraryOwner`'s library, finding `found` (CR 701.23). -/
def searched (turn : Nat) (player : PlayerId) (libraryOwner : PlayerId)
    (found : Array ObjectId := #[])
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.searched player libraryOwner found))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `libraryOwner`'s library was shuffled into `newOrder` (CR 701.24). -/
def shuffled (turn : Nat) (libraryOwner : PlayerId) (newOrder : Array ObjectId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.shuffled libraryOwner newOrder))
    (cause.getD (.oneShotEffect none none (some libraryOwner)))

/-- `player` became the monarch (CR 726). -/
def becameMonarch (turn : Nat) (player : PlayerId) (previous : Option PlayerId := none)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.becameMonarch player previous))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `player` gained lasting designation `d` (CR 702.131). -/
def gainedDesignation (turn : Nat) (player : PlayerId) (d : PlayerDesignation)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.gainedDesignation player d))
    (cause.getD (.gameRule .staticAbility))

/-- The game ended with `result` (CR 104). -/
def gameEnded (turn : Nat) (result : GameResult)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.gameEnded result))
    (cause.getD (.gameRule .playerLeftGame))

/-- `player` got poison counters (CR 122.1f). -/
def poisoned (turn : Nat) (player : PlayerId) (n : Nat)
    (byPlayer : Option PlayerId := none)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.counters (.player player) .poison (.put n) byPlayer)) cause

/-- `player` got or lost `kind` counters (CR 122.1). -/
def playerCounters (turn : Nat) (player : PlayerId) (kind : CounterKind)
    (delta : CounterDelta) (byPlayer : Option PlayerId := none)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.counters (.player player) kind delta byPlayer)) cause

/-- `player` proliferated (CR 701.34 / 610.1). -/
def proliferated (turn : Nat) (player : PlayerId)
    (id : Option EffectId := none)
    (permanents : Array ObjectId := #[]) (players : Array PlayerId := #[])
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.proliferated player permanents players))
    (cause.getD (.oneShotEffect id none (some player)))

/-- The Ring tempted `player` at `stage` with `bearer` (CR 701.54). -/
def ringTempted (turn : Nat) (player : PlayerId) (bearer : Option ObjectId)
    (stage : Nat) (id : Option EffectId := none)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.ringTempted player bearer stage))
    (cause.getD (.oneShotEffect id none (some player)))

/-- `player` chose to have The Sensational She-Hulk deal damage (CR 610.1). -/
def sheHulkDealtDamage (turn : Nat) (player : PlayerId)
    (id : Option EffectId := none) (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.sheHulkDealtDamage player))
    (cause.getD (.oneShotEffect id none (some player)))

/-- `player` chose the optional once-each-turn action of `source` (MSH 69). -/
def optionalOnceActed (turn : Nat) (player : PlayerId) (source : ObjectId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.optionalOnceActed player source))
    (cause.getD (.oneShotEffect none (some source) (some player)))

/-- `player` faced a dilemma (CR 700.17). -/
def facedDilemma (turn : Nat) (player : PlayerId) (source? : Option ObjectId := none)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.facedDilemma player))
    (cause.getD (.oneShotEffect none source? (some player)))

/-- `player` attempted to draw a card from an empty library (CR 121.4 / 704.5b). -/
def drawFromEmptyAttempted (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.drawFromEmptyAttempted player))
    (cause.getD (.turnBased .drawStepDraw))

/-- `object` untapped (CR 701.26b). -/
def untapped (turn : Nat) (object : EventObject) (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.untapped object)) cause

/-- `object` was removed from combat (CR 506.4 / 511.3 / 702.26b). -/
def removedFromCombat (turn : Nat) (object : EventObject)
    (cause : EventCause) : GameEvent :=
  rules turn (.combat (.removedFromCombat object)) cause

/-- `player`'s mana pool emptied (CR 500.5 / 703.4q). -/
def manaEmptied (turn : Nat) (player : PlayerId)
    (units : Array ManaUnit := #[]) (keptColorless : Bool := false)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.manaEmptied player units keptColorless))
    (cause.getD (.turnBased .emptyManaPools))

/-- `player` lost the game (CR 104.3 / 704.5a–c). -/
def playerLost (turn : Nat) (player : PlayerId)
    (reason : LossReason := .lifeZeroOrLess)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.lost player reason))
    (cause.getD (.stateBased .lifeZeroOrLess))

/-- `player` left the game (CR 104.5 / 800.4a). -/
def playerLeftGame (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.leftGame player))
    (cause.getD (.gameRule .playerLeftGame))

/-- A continuous effect begins (CR 611). -/
def effectCreated (turn : Nat) (id : EffectId) (spec : ContinuousEffectSpec)
    (cause : EventCause) : GameEvent :=
  rules turn (.continuousEffect (.created id spec)) cause

/-- A continuous effect ends (CR 611). -/
def effectExpired (turn : Nat) (id : EffectId) (spec : Option ContinuousEffectSpec := none)
    (cause : EventCause) : GameEvent :=
  rules turn (.continuousEffect (.expired id spec)) cause

/-- Delayed triggered ability `dt` was created (CR 603.7). -/
def delayedTriggerCreated (turn : Nat) (dt : DelayedTrigger)
    (cause : EventCause := dt.cause) (batch : Option BatchId := none) : GameEvent :=
  rules turn (.delayedTrigger (.created dt)) cause batch

/-- One-shot delayed triggered ability `dt` triggered and was consumed (CR 603.7b). -/
def delayedTriggerConsumed (turn : Nat) (dt : DelayedTrigger)
    (cause : EventCause := .gameRule .triggeredAbility) (batch : Option BatchId := none) : GameEvent :=
  rules turn (.delayedTrigger (.consumed dt)) cause batch

/-- Duration-scoped delayed triggered ability `dt` expired (CR 603.7b / 514.2 / 800.4i). -/
def delayedTriggerExpired (turn : Nat) (dt : DelayedTrigger)
    (cause : EventCause) (batch : Option BatchId := none) : GameEvent :=
  rules turn (.delayedTrigger (.expired dt)) cause batch

/-- A creature moved from the battlefield to a graveyard (CR 700.4). -/
def isCreatureToGraveyard (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _)) =>
    !before.phasedOut && before.creature
  | _ => false

/-- A permanent moved from the battlefield to a graveyard. -/
def isPermanentToGraveyard (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _)) => !before.phasedOut
  | _ => false

/-- An object left the stack for another zone. -/
def leavesStack (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved _ _ .stack toZone _ _ _ _)) => toZone != .stack
  | _ => false

/-- An instant or sorcery moved from the stack to its owner's graveyard. -/
def entersOwnGraveyardFromStack (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved before _ .stack (.graveyard owner) _ _ _ _)) =>
    before.instantOrSorcery && owner == before.owner
  | _ => false

/-- A permanent entered the battlefield. -/
def enteredBattlefield (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved _ after fromZone .battlefield _ _ _ _)) =>
    fromZone != .battlefield && !after.phasedOut
  | .rules (.zone (.created obj _)) => obj.zone == .battlefield && !obj.phasedOut
  | _ => false

/-- The kind of event a replacement effect watches (CR 614.1). -/
inductive ReplacementWatch where
  /-- A creature would die. -/
  | wouldDie
  /-- A permanent would move from the battlefield to a graveyard. -/
  | wouldEnterGraveyardFromBattlefield
  /-- An object would leave the stack. -/
  | wouldLeaveStack
  /-- An instant or sorcery would go from the stack to its owner's graveyard. -/
  | wouldEnterGraveyardFromStack
  /-- A player would draw a card. -/
  | wouldDraw
  /-- A player would gain life. -/
  | wouldGainLife
  /-- Damage would be dealt. -/
  | wouldDealDamage
  /-- A permanent would enter the battlefield. -/
  | wouldEnterBattlefield
  /-- A token would be created. -/
  | wouldCreateToken
  /-- Counters would be put on an object. -/
  | wouldPutCounter
  /-- A permanent would untap. -/
  | wouldUntap
deriving Inhabited, BEq, DecidableEq

/-- Whether this change is one `watch` replaces or modifies. -/
def watches (e : GameEvent) (watch : ReplacementWatch) : Bool :=
  match watch with
  | .wouldDie => e.isCreatureToGraveyard
  | .wouldEnterGraveyardFromBattlefield => e.isPermanentToGraveyard
  | .wouldLeaveStack => e.leavesStack
  | .wouldEnterGraveyardFromStack => e.entersOwnGraveyardFromStack
  | .wouldDraw =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) _ _ _)) => true
    | _ => false
  | .wouldGainLife =>
    match e.change with
    | .rules (.life (.gained _ _)) => true
    | _ => false
  | .wouldDealDamage =>
    match e.change with
    | .rules (.damage (.dealt _)) => true
    | _ => false
  | .wouldEnterBattlefield => e.enteredBattlefield
  | .wouldCreateToken =>
    match e.change with
    | .rules (.zone (.created object _)) =>
      object.zone == .battlefield && !object.phasedOut && object.token
    | _ => false
  | .wouldPutCounter =>
    match e.change with
    | .rules (.permanent (.counters (.object object) _ (.put n) _)) =>
      !object.phasedOut && n > 0
    | .rules (.permanent (.counters (.player _) _ (.put n) _)) => n > 0
    | .rules (.zone (.moved _ after _ .battlefield _ _ entersWith _)) =>
      !after.phasedOut && entersWith.any (fun (_, n) => n > 0)
    | .rules (.zone (.created object _)) =>
      object.zone == .battlefield && !object.phasedOut && !object.counters.isEmpty &&
        object.counters.any (fun (_, n) => n > 0)
    | _ => false
  | .wouldUntap =>
    match e.change with
    | .rules (.permanent (.untapped _)) => true
    | _ => false

/-- Counters put on objects in `e` (CR 122.1 / 122.6), including counters
placed as an object enters the battlefield via `ZoneEvent.moved.entersWith`
or `ZoneEvent.created`. -/
def countersPutInEvent (e : GameEvent) : Array (EventObject × CounterKind × Nat × Option PlayerId) :=
  match e.change with
  | .rules (.permanent (.counters (.object o) kind (.put n) actor)) =>
    if o.zone == .battlefield && !o.phasedOut && n > 0 then #[(o, kind, n, actor)] else #[]
  | .rules (.zone (.moved _ after fromZone .battlefield _ actor entersWith _)) =>
    if fromZone == .battlefield || after.phasedOut then #[]
    else
      entersWith.foldl (fun acc (kind, n) =>
        if n > 0 then acc.push (after, kind, n, actor.orElse (fun _ => after.controller)) else acc) #[]
  | .rules (.zone (.created object controller)) =>
    if object.zone != .battlefield || object.phasedOut then #[]
    else
      let enterCtrl := object.controller.getD controller
      object.counters.foldl (fun acc (kind, n) =>
        if n > 0 then acc.push (object, kind, n, some enterCtrl) else acc) #[]
  | _ => #[]

/-- All counters put on objects in `events` (CR 122.1 / 122.6), including
`entersWith` counters on entering permanents. -/
def countersPut (events : Array GameEvent) : Array (EventObject × CounterKind × Nat × Option PlayerId) :=
  events.foldl (fun acc e => acc ++ e.countersPutInEvent) #[]

/-- Fold over events in `[lo, min hi events.size)` belonging to `turn`. -/
@[inline] def foldTurnRange {α : Type} (events : Array GameEvent) (turn : Nat) (init : α)
    (f : α → GameEvent → α) (lo : Nat := 0) (hi : Nat := events.size) : α := Id.run do
  let hi' := min hi events.size
  let mut acc := init
  for i in [lo:hi'] do
    let e := events[i]!
    if e.turn == turn then
      acc := f acc e
  return acc

/-- True when any event in `[lo, min hi events.size)` belonging to `turn` satisfies `p`. -/
@[inline] def anyTurnRange (events : Array GameEvent) (turn : Nat)
    (p : GameEvent → Bool) (lo : Nat := 0) (hi : Nat := events.size) : Bool := Id.run do
  let hi' := min hi events.size
  for i in [lo:hi'] do
    let e := events[i]!
    if e.turn == turn && p e then
      return true
  return false

/-- Cards `p` drew on `turn` in `events`. -/
def draws (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) (some q) _ _)) => if q == p then n + 1 else n
    | _ => n) lo hi

/-- Life `p` gained on `turn`. -/
def lifeGained (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.life (.gained q amount)) => if q == p then n + amount else n
    | _ => n) lo hi

/-- Creatures that died on `turn`. -/
def creatureDeaths (events : Array GameEvent) (turn : Nat)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    if e.isCreatureToGraveyard then n + 1 else n) lo hi

/-- Spells `p` cast on `turn`. -/
def spellsCast (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.cast (.spellCast _ q _)) => if q == p then n + 1 else n
    | _ => n) lo hi

/-- Spells `p` cast across the entire game. -/
def spellsCastThisGame (events : Array GameEvent) (p : PlayerId) : Nat :=
  events.foldl (fun n e =>
    match e.change with
    | .rules (.cast (.spellCast _ q _)) => if q == p then n + 1 else n
    | _ => n) 0

/-- Number of times `p` faced a dilemma on `turn` (CR 700.17). -/
def dilemmasFaced (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.player (.facedDilemma q)) => if q == p then n + 1 else n
    | _ => n) lo hi

/-- Number of extra turns `p` has begun this game (CR 500.7). -/
def extraTurnsBegunThisGame (events : Array GameEvent) (p : PlayerId) : Nat :=
  events.foldl (fun n e =>
    match e.change with
    | .rules (.turn (.turnBegan q true)) => if q == p then n + 1 else n
    | _ => n) 0

/-- `p` scried at least one card on `turn`. -/
def scried (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.player (.scried q _ _ _ asked)) => q == p && asked > 0
    | _ => false) lo hi

/-- `p` surveilled on `turn`. Surveil 0 does not count. -/
def surveilled (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.player (.surveilled q _ _ _ asked)) => q == p && asked > 0
    | _ => false) lo hi

/-- An artifact entered under `p`'s control on `turn`. -/
def artifactEntered (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.zone (.moved _ after fromZone .battlefield _ _ _ _)) =>
      fromZone != .battlefield && !after.phasedOut && after.controller == some p && after.artifact
    | .rules (.zone (.created object q)) =>
      object.zone == .battlefield && !object.phasedOut && (object.controller.getD q) == p && object.artifact
    | _ => false) lo hi

/-- A permanent of `subtype` entered under `p`'s control on `turn`. -/
def subtypeEntered (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (subtype : CardSubtype) (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.zone (.moved _ after fromZone .battlefield _ _ _ _)) =>
      fromZone != .battlefield && !after.phasedOut && after.controller == some p && after.hasSubtype subtype
    | .rules (.zone (.created object q)) =>
      object.zone == .battlefield && !object.phasedOut && (object.controller.getD q) == p && object.hasSubtype subtype
    | _ => false) lo hi

/-- `p` activated a loyalty ability on `turn`. -/
def activatedLoyalty (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ _ q (.nonMana (some _) ..))) => q == p
    | _ => false) lo hi

/-- `p` was dealt noncombat damage on `turn`. -/
def dealtNoncombat (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.damage (.dealt pkts)) =>
      pkts.any (fun pkt => !pkt.combat && pkt.amount > 0 && pkt.recipient == .player p)
    | .rules (.life (.lost q amt true false)) => q == p && amt > 0
    | _ => false) lo hi

/-- Index of the `CastEvent.spellCast` event for `spell`, `0` when `events`
identifies `spell` as a non-spell stack ability, uncast stack copy, or
battlefield permanent (CR 400.7 / 707.10), or `events.size` when `spell` is a
spell that has not yet finished casting (CR 601.2h–i). -/
def castEventBound (events : Array GameEvent) (spell : ObjectId) : Nat :=
  match events.findIdx? (fun e =>
    match e.change with
    | .rules (.cast (.spellCast s ..)) => s.id == some spell
    | _ => false) with
  | some idx => idx
  | none =>
    let hasSpellProposal :=
      events.any fun e =>
        match e.change with
        | .rules (.cast (.proposed obj ..)) => obj == spell
        | .rules (.zone (.moved _ after _ .stack .cast ..)) => after.id == some spell
        | _ => false
    let isNonSpellOrBattlefieldPerm :=
      events.any fun e =>
        match e.change with
        | .rules (.cast (.abilityActivated ab ..)) => ab == spell
        | .rules (.triggerQueue (.putOnStack stObj ..)) => stObj == spell
        | .rules (.stackObject (.copied _ copy _)) => copy.id == some spell
        | .engine (.materializeObject obj _ _) =>
          obj.id == spell &&
            (obj.abilityEffect.isSome || obj.triggeredAbility.isSome || obj.zone == .battlefield)
        | .rules (.zone (.moved _ after _ .battlefield ..)) =>
          after.id == some spell
        | .rules (.zone (.created eo _)) =>
          eo.zone == .battlefield && eo.id == some spell
        | _ => false
    if !hasSpellProposal && isNonSpellOrBattlefieldPerm then 0 else events.size

/-- Mana recorded for `spell` when it was cast, if the log has that payment. -/
def manaSpentOn (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let preCast := events.extract 0 (castEventBound events spell)
  preCast.foldl (fun n e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      if forObj == some spell || oid? == some spell then max n units.size else n
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      if forObj == some spell then max n units.size else n
    | _, _ => n) 0

/-- Whether `srcId` was recorded as a Treasure permanent at its latest battlefield snapshot, departure, activation, or trigger (CR 109.2 / 608.2h / 702.26b). -/
def isTreasureSourceInLog (events : Array GameEvent) (srcId : ObjectId) : Bool := Id.run do
  let mut phasedOutFallback : Option Bool := none
  let mut i := events.size
  while i > 0 do
    i := i - 1
    match events[i]!.change with
    | .rules (.permanent (.phasedIn snap _)) =>
      if snap.id == some srcId then
        return phasedOutFallback.getD false
    | .rules (.permanent (.phasedOut snap _)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | .rules (.zone (.moved before after fromZ toZ ..)) =>
      if fromZ == .battlefield && before.id == some srcId then
        if !before.phasedOut then
          return before.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (before.subtypes.contains .treasure))
      if toZ == .battlefield && after.zone == .battlefield && after.id == some srcId then
        if !after.phasedOut then
          return after.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (after.subtypes.contains .treasure))
    | .rules (.zone (.ceasedToExist snap)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | .rules (.zone (.created snap _)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | .rules (.cast (.abilityActivated id snap _ _)) =>
      if snap.zone == .battlefield && (id == srcId || snap.id == some srcId) then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | .rules (.triggerQueue (.triggered snap _ _ _)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | .rules (.triggerQueue (.putOnStack _ snap _ spec)) =>
      if snap.zone == .battlefield && (snap.id == some srcId || spec.sourceId == some srcId) then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | _ => pure ()
  return phasedOutFallback.getD false

/-- Whether `u` came from a Treasure source (CR 111.10a provenance). -/
private def isTreasureManaUnit (u : ManaUnit) : Bool :=
  u.fromTreasure

/-- Whether mana from a Treasure was spent to cast `spell` (CR 106.6). -/
def treasureManaSpentOn (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let preCast := events.extract 0 (castEventBound events spell)
  preCast.any fun e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      (forObj == some spell || oid? == some spell) &&
        units.any isTreasureManaUnit
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      forObj == some spell && units.any isTreasureManaUnit
    | _, _ => false

/-- Whether mana carrying spell rider `rider` was spent to cast `spell`
(CR 106.6 / 106.12). -/
def riderManaSpentOn (events : Array GameEvent) (spell : ObjectId) (rider : SpellRiderSpec) : Bool :=
  let preCast := events.extract 0 (castEventBound events spell)
  preCast.any fun e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      (forObj == some spell || oid? == some spell) &&
        units.any (·.hasRider rider)
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      forObj == some spell && units.any (·.hasRider rider)
    | _, _ => false

/-- Total number of additional +1/+1 counters granted by mana carrying
`.entersWithPlusOneCounters n` riders spent to cast `spell` (CR 106.6 / 614.1c). -/
def plusOneCounterManaRidersSpentOn (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let preCast := events.extract 0 (castEventBound events spell)
  let countUnit (u : ManaUnit) : Nat :=
    u.allRiders.foldl (fun acc r =>
      match r with
      | .entersWithPlusOneCounters n => acc + n
      | _ => acc) 0
  preCast.foldl (fun acc e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      if forObj == some spell || oid? == some spell then
        acc + units.foldl (fun s u => s + countUnit u) 0
      else acc
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      if forObj == some spell then
        acc + units.foldl (fun s u => s + countUnit u) 0
      else acc
    | _, _ => acc) 0

/-- Whether mana carrying a `.cantBeCountered` spell rider (e.g. Delighted Halfling)
was spent to cast `spell` (CR 106.6 / 106.12). -/
def legendaryManaSpentOn (events : Array GameEvent) (spell : ObjectId) : Bool :=
  riderManaSpentOn events spell .cantBeCountered

/-- Creature spells `p` cast on `turn`. -/
def creatureSpells (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.cast (.spellCast spell q _)) => if q == p && spell.creature then n + 1 else n
    | _ => n) lo hi

/-- Noncreature spells `p` cast on `turn`. -/
def noncreatureSpells (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.cast (.spellCast spell q _)) => if q == p && !spell.creature then n + 1 else n
    | _ => n) lo hi

/-- Cards `p` milled on `turn` (CR 701.17a / 701.17c, including replacement redirects). -/
def milled (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library owner) toZone .mill _ _ _)) =>
      if owner == p && toZone != .library p then n + 1 else n
    | _ => n) lo hi

/-- `p` has already drawn the first card of their draw step on `turn`. -/
def drewFirstOfDrawStep (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ true) (some q) _ _)) => q == p
    | _ => false) lo hi

/-- Equip abilities `p` completed on `turn`. -/
def equipActivations (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ _ q (.nonMana _ true ..))) => if q == p then n + 1 else n
    | _ => n) lo hi

/-- Mana values of spells `p` cast on `turn`, oldest first. Copies are absent. -/
def castManaValues (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Array Nat :=
  foldTurnRange events turn #[] (fun acc e =>
    match e.change with
    | .rules (.cast (.spellCast spell q _)) => if q == p then acc.push spell.manaValue else acc
    | _ => acc) lo hi

/-- Cards `p` discarded on `turn` (CR 701.9c, including replacement redirects). -/
def discards (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand q) toZone .discard _ _ _)) =>
      if q == p && toZone != .hand q then n + 1 else n
    | _ => n) lo hi

/-- Life `p` lost on `turn`, including life lost to damage. -/
def lifeLost (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.life (.lost q amount _ _)) => if q == p then n + amount else n
    | _ => n) lo hi

/-- Counted resolutions for `p` on `turn` (optionally filtered to a specific
`sourceId` and/or `ability` for per-ability resolution counting). -/
def resolutions (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (sourceId : Option ObjectId := none)
    (ability : Option TriggeredAbility := none)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.stackObject (.resolved obj nth sId ab?)) =>
      let ctrlMatch := sourceId.isSome || (obj.controller.getD obj.owner) == p
      let srcMatch :=
        match sourceId with
        | some sid => sId == some sid
        | none => true
      let abMatch :=
        match ability with
        | some ab => ab? == some ab
        | none => true
      if nth > 0 && ctrlMatch && srcMatch && abMatch then n + 1 else n
    | _ => n) lo hi

/-- `ab` on `sourceId` has already triggered on `turn` in `events` (CR 603.2h). -/
def abilityTriggeredThisTurn (events : Array GameEvent) (turn : Nat)
    (sourceId : ObjectId) (ab : TriggeredAbility)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.triggerQueue (.triggered source _ ability _)) =>
      source.id == some sourceId && ability == ab
    | _ => false) lo hi

/-- An ability on `sourceId` has triggered on `turn` in `events` (CR 603.2h). -/
def sourceTriggeredThisTurn (events : Array GameEvent) (turn : Nat)
    (sourceId : ObjectId) (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.triggerQueue (.triggered source _ _ _)) =>
      source.id == some sourceId
    | _ => false) lo hi

/-- Lands `p` played on `turn` (CR 305.1). -/
def landsPlayed (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ .playLand (some q) _ _)) => if q == p then n + 1 else n
    | _ => n) lo hi

/-- Graveyard ids of creatures that moved from the battlefield to a graveyard
on `turn`. The id is the one the card has after it arrives (CR 400.7). -/
def creaturesToGraveyard (events : Array GameEvent) (turn : Nat)
    (lo : Nat := 0) (hi : Nat := events.size) : Array ObjectId :=
  foldTurnRange events turn #[] (fun acc e =>
    match e.change with
    | .rules (.zone (.moved before after .battlefield (.graveyard _) _ _ _ _)) =>
      if !before.phasedOut && before.creature then
        match after.id with
        | some id => acc.push id
        | none => acc
      else acc
    | _ => acc) lo hi

/-- Graveyard id of the most recent attacking creature that died. -/
def lastDiedAttacker (events : Array GameEvent) : Option ObjectId :=
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.zone (.moved before after .battlefield (.graveyard _) _ _ _ _)) =>
      if !before.phasedOut && before.creature && before.attacking then after.id else none
    | _ => none

/-- Id of the permanent that most recently became tapped. -/
def lastBecameTapped (events : Array GameEvent) : Option ObjectId :=
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.permanent (.tapped object _)) =>
      if !object.phasedOut then object.id else none
    | _ => none

/-- Player most recently dealt combat damage. -/
def lastCombatDamagePlayer (events : Array GameEvent) : Option PlayerId :=
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.damage (.dealt pkts)) =>
      pkts.findSomeRev? fun pkt =>
        match pkt.combat, pkt.recipient with
        | true, .player p => some p
        | _, _ => none
    | _ => none

/-- Someone chose to have The Sensational She-Hulk deal damage on `turn`. -/
def sheHulkDealtDamageThisTurn (events : Array GameEvent) (turn : Nat)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.player (.sheHulkDealtDamage _)) => true
    | _ => false) lo hi

/-- `id` entered the battlefield on `turn`. -/
def objectEntered (events : Array GameEvent) (turn : Nat) (id : ObjectId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.zone (.moved _ after fromZone .battlefield _ _ _ _)) =>
      fromZone != .battlefield && !after.phasedOut && after.id == some id
    | .rules (.zone (.created object _)) =>
      object.zone == .battlefield && !object.phasedOut && object.id == some id
    | _ => false) lo hi

/-- If `id` is a permanent that entered the battlefield from the stack (or later
left the battlefield), return the stack `ObjectId` it resolved from (CR 400.7d);
otherwise `id`. -/
def stackSpellIdOf (events : Array GameEvent) (id : ObjectId) : ObjectId :=
  events.foldr (fun e cur =>
    match e.change with
    | .rules (.zone (.moved before after .stack .battlefield ..)) =>
      if after.id == some cur then before.id.getD cur else cur
    | .rules (.zone (.moved before after .battlefield _ ..)) =>
      if after.id == some cur then before.id.getD cur else cur
    | _ => cur) id

/-- Resolve `spell` back through `ZoneEvent.moved` (`.stack → .battlefield`) and
`StackObjectEvent.copied` to the root spell id on the stack (CR 400.7d / 707.10). -/
def rootCopiedSpellId (events : Array GameEvent) (spell : ObjectId) : ObjectId :=
  let sid := stackSpellIdOf events spell
  events.foldr (fun e cur =>
    match e.change with
    | .rules (.stackObject (.copied original copy _)) =>
      if copy.id == some cur then original else cur
    | _ => cur) sid

/-- Last known targets of stack object `oid` from `events`, walking backward through
`CastEvent.targeted` and `StackObjectEvent.copied` ancestry so copied stack spells
retain their inherited (or retargeted) targets after leaving the stack
(CR 608.2h / 707.10c). -/
def lastKnownTargetsOf? (events : Array GameEvent) (oid : ObjectId) : Option (Array Target) :=
  if oid == noSourceSentinelId then none
  else Id.run do
    let mut curId := oid
    for revIdx in [0:events.size] do
      let idx := events.size - 1 - revIdx
      match events[idx]!.change with
      | .rules (.cast (.targeted tid ts _ _)) =>
        if tid == curId then return some ts
      | .rules (.stackObject (.copied original copy _)) =>
        if copy.id == some curId then
          curId := original
      | _ => pure ()
    return none

/-- Whether `id` (or the spell `id` resolved from, CR 400.7d) is an uncast stack
copy created directly on `.stack` via `StackObjectEvent.copied` (CR 707.10), as
opposed to a cast card-copy (`CR 707.12` / Ruling 742). -/
def isUncastStackCopy (events : Array GameEvent) (id : ObjectId) : Bool :=
  let sid := stackSpellIdOf events id
  let createdViaStackCopy :=
    events.any fun e =>
      match e.change with
      | .rules (.stackObject (.copied _ copy _)) =>
        copy.id == some sid || copy.id == some id
      | .rules (.zone (.moved _ after _ .stack ..)) =>
        after.isCopy && (after.id == some sid || after.id == some id)
      | _ => false
  let hasCastEvent :=
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ _)) => s.id == some sid || s.id == some id
      | .rules (.cast (.proposed obj _ _ _)) => obj == sid || obj == id
      | _ => false
  createdViaStackCopy && !hasCastEvent

/-- Whether `id` (or the spell it resolved from, CR 400.7d) was cast and is not
an uncast stack copy (CR 707.10 / 707.12). -/
def wasCast (events : Array GameEvent) (id : ObjectId) (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events id then false
  else
    let sid := stackSpellIdOf events id
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ _)) => s.id == some sid || s.id == some id
      | .rules (.cast (.proposed obj _ _ _)) => obj == sid || obj == id
      | .rules (.zone (.moved before after .stack .battlefield ..)) =>
        (after.id == some id || after.id == some sid) && !before.isCopy && !after.isCopy
      | .rules (.zone (.moved _ after _ .stack .cast ..)) =>
        after.id == some sid || after.id == some id
      | _ => false

/-- The cast of `spell` (or the spell `spell` resolved from, CR 400.7d) was from a graveyard. -/
def castFromGraveyard (events : Array GameEvent) (spell : ObjectId) (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ (.graveyard _))) => s.id == some sid || s.id == some spell
      | .rules (.cast (.proposed obj _ (.graveyard _) _)) => obj == sid || obj == spell
      | .rules (.cast (.proposed obj _ _ (.alternative "flashback"))) => obj == sid || obj == spell
      | .rules (.zone (.moved _ after (.graveyard _) .stack .cast ..)) =>
        after.id == some sid || after.id == some spell
      | _ => false

/-- The cast of `spell` (or the spell `spell` resolved from, CR 400.7d) was from a hand. -/
def castFromHand (events : Array GameEvent) (spell : ObjectId) (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ (.hand _))) => s.id == some sid || s.id == some spell
      | .rules (.cast (.proposed obj _ (.hand _) _)) => obj == sid || obj == spell
      | .rules (.zone (.moved _ after (.hand _) .stack .cast ..)) =>
        after.id == some sid || after.id == some spell
      | _ => false

/-- The cast of `spell` was from its controller's own hand (CR 702.88a Rebound). -/
def castFromControllersHand (events : Array GameEvent) (spell : ObjectId)
    (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s caster (.hand owner))) =>
        (s.id == some sid || s.id == some spell) && owner == caster
      | .rules (.cast (.proposed obj caster (.hand owner) _)) =>
        (obj == sid || obj == spell) && owner == caster
      | _ => false

/-- The cast of `spell` happened during its controller's main phase (CR 601.2i, e.g. Return to Dust).
Copies of spells are never cast and return `false`. -/
def castDuringControllersMainPhase (events : Array GameEvent) (spell : ObjectId)
    (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ _)) =>
        (s.id == some sid || s.id == some spell) && s.castDuringMainPhase
      | _ => false

/-- `spell` was proposed as a prepared spell copy (`way == .alternative "prepare"`). -/
def isPreparedSpell (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "prepare"))) => obj == sid || obj == spell
    | _ => false

/-- `spell` was proposed for its flashback cost (`way == .alternative "flashback"`, CR 702.34a). -/
def castWithFlashback (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "flashback"))) => obj == sid || obj == spell
    | _ => false

/-- Pre-cast `ObjectId` that moved onto `.stack` to become `spell` (CR 400.7), or `spell` itself. -/
def castOriginIdOf (events : Array GameEvent) (spell : ObjectId) : ObjectId :=
  let sid := stackSpellIdOf events spell
  events.foldr (fun e cur =>
    match e.change with
    | .rules (.zone (.moved before after _ .stack ..)) =>
      if after.id == some cur then before.id.getD cur else cur
    | _ => cur) sid

/-- Number of times `spell` (or the spell it resolved/copied from) was kicked (CR 702.33a,c / 707.10). -/
def timesKicked (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  (events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        let total := costs.foldl (fun acc c =>
          match c with
          | .kicker => acc + 1
          | .multikicker n => acc + n
          | _ => acc) 0
        if total > 0 then some total else none
      else none
    | _ => none).getD 0

/-- Number of times `spell`'s squad cost was paid (CR 702.157a / 707.10). -/
def timesSquad (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  (events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        let total := costs.foldl (fun acc c =>
          match c with
          | .squad n => acc + n
          | _ => acc) 0
        if total > 0 then some total else none
      else none
    | _ => none).getD 0

/-- Number of times `spell`'s replicate cost was paid (CR 702.56a / 707.10). -/
def timesReplicate (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  (events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        let total := costs.foldl (fun acc c =>
          match c with
          | .replicate n => acc + n
          | _ => acc) 0
        if total > 0 then some total else none
      else none
    | _ => none).getD 0

/-- `spell` was kicked (or copied from a kicked spell, CR 702.33 / 707.10 / 400.7d). -/
def wasKicked (events : Array GameEvent) (spell : ObjectId) : Bool :=
  timesKicked events spell > 0

/-- Whether `obj` has been exerted on `turn` (CR 701.43). -/
def exertedThisTurn (events : Array GameEvent) (turn : Nat) (obj : ObjectId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.permanent (.exerted eo _)) => eo.id == some obj
    | _ => false) lo hi

/-- Recipient promised a gift as `spell` was cast (or copied, CR 707.10 / 400.7d). -/
def giftPromisedTo? (events : Array GameEvent) (spell : ObjectId) : Option PlayerId :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        costs.findSome? (fun | .gift p => some p | _ => none)
      else none
    | _ => none

/-- A gift was promised as `spell` was cast (or copied, CR 707.10). -/
def giftPromised (events : Array GameEvent) (spell : ObjectId) : Bool :=
  (giftPromisedTo? events spell).isSome

/-- `spell` was cast using teamwork (or copied from a teamwork spell, CR 707.10). -/
def teamwork (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == spell || obj == sid || obj == root) &&
        costs.any (fun | .teamwork _ => true | _ => false)
    | _ => false

/-- Sneak attack target recorded when `spell` was cast (or copied, CR 707.10).
Returns `some atkTarget?` when sneak was paid, or `none` when sneak was not paid. -/
def sneakAttackTarget? (events : Array GameEvent) (spell : ObjectId) : Option (Option AttackTarget) :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        costs.findSome? (fun | .sneak _ atk => some atk | _ => none)
      else none
    | _ => none

/-- `spell` was cast for its beam me up cost (or copied from a beam-me-up spell, CR 702.196a / 707.10). -/
def beamMeUpPaid (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == spell || obj == sid || obj == root) &&
        costs.any (fun | .beamMeUp _ => true | _ => false)
    | .rules (.cast (.proposed obj _ _ (.alternative "beam me up"))) =>
      obj == spell || obj == sid || obj == root
    | _ => false

/-- Value of X announced for `id` (or the spell `id` resolved/moved/copied from, CR 107.3a / 400.7d / 707.10). -/
def chosenXOf? (events : Array GameEvent) (id : ObjectId) : Option Nat :=
  let moveOrigin :=
    events.foldr (fun e cur =>
      match e.change with
      | .rules (.zone (.moved before after .stack _ ..)) =>
        if after.id == some cur then before.id.getD cur else cur
      | _ => cur) id
  let root := rootCopiedSpellId events moveOrigin
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ (some x) _)) =>
      if obj == id || obj == moveOrigin || obj == root then some x else none
    | .rules (.zone (.moved before after .stack _ ..)) =>
      if after.id == some id || before.id == some moveOrigin || before.id == some root then
        before.chosenX.orElse (fun _ => after.chosenX)
      else none
    | .rules (.stackObject (.copied orig copy _)) =>
      if copy.id == some id || orig == moveOrigin || orig == root then copy.chosenX else none
    | _ => none

/-- Cards exiled from a graveyard to pay the boast activation cost of `abilityId` (MSH 227). -/
def boastExiledOf (events : Array GameEvent) (abilityId : ObjectId) : Array ObjectId :=
  events.foldl (fun acc e =>
    match e.change, e.cause? with
    | .rules (.zone (.moved _ after _ .exile ..)), some (.costPayment .exile _ (some aid)) =>
      if aid == abilityId then
        match after.id with
        | some id => acc.push id
        | none => acc
      else acc
    | _, _ => acc) #[]

/-- Last-known `before` snapshot for `id` from `ZoneEvent.moved`,
`ZoneEvent.ceasedToExist`, or `PermanentEvent.phasedOut` (CR 113.7a / 608.2h /
702.26b). Stops at `PermanentEvent.phasedIn` (so stale pre-phase-out LKI is
never returned after phasing back in), prefers a prior `!before.phasedOut`
`PermanentEvent.phasedOut` snapshot over a phased-out `.moved`/`.ceasedToExist`
`before` snapshot, and matches `before.id == some id` only so post-departure
moves under a new `ObjectId` never overwrite an earlier life's departure
snapshot (CR 400.7). -/
def lastKnownBefore? (events : Array GameEvent) (id : ObjectId) : Option EventObject := Id.run do
  let mut phasedOutFallback? : Option EventObject := none
  let mut i := events.size
  while i > 0 do
    i := i - 1
    match events[i]!.change with
    | .rules (.permanent (.phasedIn eo _)) =>
      if eo.id == some id then
        return phasedOutFallback?
    | .rules (.zone (.moved before _ ..)) =>
      if before.id == some id then
        if before.zone == .battlefield && before.phasedOut then
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some before)
        else
          return some before
    | .rules (.zone (.ceasedToExist before)) =>
      if before.id == some id then
        if before.zone == .battlefield && before.phasedOut then
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some before)
        else
          return some before
    | .rules (.permanent (.phasedOut before _)) =>
      if before.id == some id then
        if !before.phasedOut then
          return some before
        else
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some before)
    | _ => pure ()
  return phasedOutFallback?

/-- `id` entered from a spell cast for its impending cost (or a copy of one on
the stack, CR 702.176 / 707.10, ruling 970). -/
def castForImpending (events : Array GameEvent) (id : ObjectId) : Bool :=
  let announcedImpending (spellId : ObjectId) : Bool :=
    let rootId := rootCopiedSpellId events spellId
    events.any fun e =>
      match e.change with
      | .rules (.cast (.announced oid _ _ costs)) =>
        (oid == spellId || oid == rootId) && costs.any (fun | .impending _ => true | _ => false)
      | _ => false
  events.any fun e =>
    match e.change with
    | .rules (.continuousEffect (.created _ eff)) => eff == .notACreature id
    | .rules (.zone (.moved before after .stack .battlefield ..)) =>
      after.id == some id && before.id.any announcedImpending
    | _ => false

/-- All rules events caused by a one-shot effect in `events`, paired with their
`EffectId`s, in chronological order (CR 610). -/
def oneShotEffectsWithId (events : Array GameEvent) : Array (EffectId × RulesEvent) :=
  events.foldl (fun acc e =>
    match e.cause?.bind EventCause.oneShotEffectId?, e.change with
    | some id, .rules r =>
      match r with
      | .continuousEffect .. | .delayedTrigger .. => acc
      | _ => acc.push (id, r)
    | _, _ => acc) #[]

/-- All continuous effects created in `events` with their `EffectId`s, in chronological order (CR 611). -/
def createdEffectsWithId (events : Array GameEvent) : Array (EffectId × ContinuousEffectSpec) :=
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.continuousEffect (.created id eff)) => acc.push (id, eff)
    | _ => acc) #[]

/-- All continuous effects created in `events`, in chronological order (CR 611). -/
def createdEffects (events : Array GameEvent) : Array ContinuousEffectSpec :=
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.continuousEffect (.created _ eff)) => acc.push eff
    | _ => acc) #[]

/-- All continuous effects that expired in `events` with their `EffectId`s, in chronological order (CR 611). -/
def expiredEffectsWithId (events : Array GameEvent) : Array (EffectId × ContinuousEffectSpec) :=
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.continuousEffect (.expired id spec?)) =>
      let eff? := spec?.orElse fun _ =>
        events.findSomeRev? (fun ev =>
          match ev.change with
          | .rules (.continuousEffect (.created cid eff)) =>
            if cid == id then some eff else none
          | _ => none)
      match eff? with
      | some eff => acc.push (id, eff)
      | none => acc
    | _ => acc) #[]

/-- All continuous effects that expired in `events`, in chronological order (CR 611). -/
def expiredEffects (events : Array GameEvent) : Array ContinuousEffectSpec :=
  (expiredEffectsWithId events).map (·.2)

end GameEvent

end Mtg.Engine
