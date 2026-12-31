import Mtg.Engine.Card.Counter
import Mtg.Engine.Card.TriggerPattern
import Mtg.Engine.Game.Stack
import Mtg.Engine.Turn
import Mtg.Engine.TypeLine
import Mtg.Engine.Zone

/-!
# Continuous-Effect, Replacement, Prevention & Shared Event Specs (`Game.Event.Specs`)

Core mutation enums (`ObjectChange`, `PlayerChange`, `ProposalChange`), replacement/
prevention specs, continuous-effect specs (`EffectDuration`, `ObjectScope`,
`LayerEffect`, `PlayerRule`, `GameRule`, `ContinuousEffectSpec`), and shared leaf
event enums (`CounterTarget`, `CounterDelta`, `CastWay`, `AdditionalCostChoice`,
`ActivationKind`) imported in parallel by `Event.Rules` and `Event.InterpFrames`.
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
  | chosenX (v : Option Nat)
  | castTimeMaxPower (v : Option Int)
  | castTimeControlledSubtypes (v : Array CardSubtype)
  | chosenName (v : Option String)
  | chosenCreatureType (v : Option CardSubtype)
  | chosenPlaneswalkerType (v : Option CardSubtype)
  | secretChooser (v : Option PlayerId)
  | spellCopyEnterMods (v : Option EnterMods)
  | bestowed (v : Bool)
  | faceDown (v : Bool)
  | clearFaceDownStatus
  | foretoldTurn (v : Option Nat)
  | foretoldBy (v : Option PlayerId)
  | blocking (attackers : Array ObjectId)
  | blocked (v : Bool)
  | warpedTurn (v : Option Nat)
  | plottedTurn (v : Option Nat)
  | chosenPlayer (v : Option PlayerId)
  | secondChosenPlayer (v : Option PlayerId)
  | meldCards (v : Option (CardDef × CardDef))
  | abilityCantBeCopied (v : Bool)
  | splicedEffects (v : Array Effect)
  | disturbedCast (v : Bool)
  | hostedAt (v : Option ObjectId)
  | chosenDigits (v : Array (Nat × Bool))
  | removedCleaveBrackets (v : Array Nat)
  | bandingGroup (v : Option Nat)
  | printed (v : CardDef)
  | unprototypedCard (v : Option CardDef)
  | encodedOn (v : Option ObjectId)
  | hauntingId (v : Option ObjectId)
  | mergedUnder (v : Array MergedComponent)
  | enlistedThisCombat (v : Bool)
  | addNotedCreatureType (sub : CardSubtype)
  | worldSupertypeSince (v : Option (Nat × Nat))
  | faceDownCyberman (v : Bool)
  | phasedOutUntilSourceLeaves (src? : Option ObjectId)
  | phasedOutUntilPlaneswalk (v : Bool)
  | phasedOutPermanently (v : Bool)
  | addChosenName (name : String)
deriving Inhabited, BEq

/-- One pregame or format-setup change on a `Player` (CR 102 / 103). -/
inductive PlayerChange where
  | mulligansTaken (v : Nat)
  | keptOpeningHand (v : Bool)
  | sideboard (v : Array CardDef)
  | skippedTurns (v : Nat)
  | addParadigmResolvedName (name : String)
  | companionUsed (v : Bool)
  | skipAllCombatNextTurn (v : Bool)
  | skipAllCombatThisTurn (v : Bool)
  | addBuddyListType (sub : CardSubtype)
  | hasTheBall (v : Bool)
  | lastChosenAnchor (v : Option String)
  | addCommanderColorIdentity (c : Color)
deriving Inhabited, BEq

/-- One change to a `ProposedSpell` (CR 601.2f–h / 602.2b). -/
inductive ProposalChange where
  | cost (v : ManaCost)
  | reduceCostBy (c : ManaCost)
  | tapped (v : Array ObjectId)
  | pushTapped (id : ObjectId)
  | needsSacrificeOther (v : Bool)
  | needsDiscardCard (v : Bool)
  | needsJumpStartDiscard (v : Bool)
  | chosenAltCast (v : Option AlternativeCastChoice)
  | morphAnnounced (v : Bool)
  | impendingAnnounced (v : Bool)
  | altCostAnnounced (v : Bool)
  | altCostSpec (v : Option CostSpec)
  | gyCastAnnounced (v : Bool)
  | flashbackCostAnnounced (v : Bool)
  | flashbackCostSpec (v : Option CostSpec)
  | harmonizeCostAnnounced (v : Bool)
  | harmonizeCostSpec (v : Option CostSpec)
  | harmonizeTapDone (v : Bool)
  | harmonizeTapId (v : Option ObjectId)
  | flashExtraCost (v : Option CostSpec)
  | additionalSacrificeAnnounced (v : Bool)
  | additionalSacrificeIds (ids : Array ObjectId)
  | optionalBeholdAnnounced (v : Bool)
  | escalateAnnounced (v : Bool)
  | escalateTapIds (ids : Array ObjectId)
  | kicked (v : Bool)
  | kickerAnnounced (v : Bool)
  | kickerNextIdx (n : Nat)
  | kickedCosts (cs : Array ManaCost)
  | timesKicked (n : Nat)
  | asPrototyped (v : Bool)
  | timesSquad (n : Nat)
  | squadAnnounced (v : Bool)
  | timesReplicate (n : Nat)
  | replicateAnnounced (v : Bool)
  | timesCasualty (n : Nat)
  | casualtyAnnounced (v : Bool)
  | casualtyPendingIdx (n : Nat)
  | casualtySacrificeIds (ids : Array ObjectId)
  | bargained (v : Bool)
  | bargainAnnounced (v : Bool)
  | bargainSacrificeId (v : Option ObjectId)
  | offeringAnnounced (v : Bool)
  | offeringPaid (v : Bool)
  | offeringSacrificeId (v : Option ObjectId)
  | offeringManaReduction (v : Option ManaCost)
  | offeringRequiredForFlash (v : Bool)
  | timesConspire (n : Nat)
  | conspireAnnounced (v : Bool)
  | conspirePendingIdx (n : Nat)
  | conspireTapIds (ids : Array ObjectId)
  | needsBlight (n : Nat)
  | optionalBlightAnnounced (v : Bool)
  | needsBeholdCount (n : Nat)
  | needsBeholdExile (v : Bool)
  | needsBeholdChosen (ids : Array ObjectId)
  | needsChooseTypeBehold (n : Nat)
  | optionalChooseTypeBeholdAnnounced (v : Bool)
  | giftTo (v : Option PlayerId)
  | giftAnnounced (v : Bool)
  | teamworkPaid (v : Bool)
  | teamworkAnnounced (v : Bool)
  | teamworkCreatures (v : Array ObjectId)
  | teamworkNeed (v : Option Nat)
  | additionalGeneric (n : Nat)
  | needsBehold (v : Option CardSubtype)
  | optionalCollectEvidenceAnnounced (v : Bool)
  | needsCollectEvidence (v : Option Nat)
  | payLife (n : Nat)
  | alternativeCost (v : Bool)
  | origPerm (v : Option PlayPermission)
  | loyaltyPaid (v : Bool)
  | untapSourcePaid (v : Bool)
  | choiceCostPaid (v : Bool)
  | assistAnnounced (v : Bool)
  | assistPaymentDone (v : Bool)
  | assistPaidGeneric (n : Nat)
  | assistedBy (v : Option PlayerId)
  | overloadAnnounced (v : Bool)
  | overloaded (v : Bool)
  | cleaveAnnounced (v : Bool)
  | cleaved (v : Bool)
  | delveDone (v : Bool)
  | delveExiled (n : Nat)
  | altCostSourceId (v : Option ObjectId)
  | freeColorlessAnnounced (v : Bool)
  | webSlingingAnnounced (v : Bool)
  | entwineAnnounced (v : Bool)
  | entwined (v : Bool)
  | entwineNextIdx (n : Nat)
  | entwineCostSpecs (v : Array CostSpec)
  | entwinePendingCostSpec (v : Option CostSpec)
  | entwinePayLife (n : Nat)
  | announcedUnattachId (id : Option ObjectId)
  | bestowAnnounced (v : Bool)
  | grantDieExileGainLife (v : Option Nat)
  | discardCardPred (v : Option ObjectPred)
  | staticGyOnceSourceId (v : Option ObjectId)
  | staticEnterCounter (v : Option CounterKind)
  | staticEnterAddSubtype (v : Option CardSubtype)
  | consumedGyRuleEffectId (v : Option EffectId)
  | gyCastChoseNormalStatic (v : Bool)
  | sneakCostAnnounced (v : Bool)
  | sneakCost (v : Option ManaCost)
  | muldrothaSlot (v : Option (ObjectId × CardType))
  | muldrothaSlotAnnounced (v : Bool)
  | muldrothaCandidates (v : Array (ObjectId × CardType))
  | augurySlot (v : Option ObjectId)
  | augurySlotAnnounced (v : Bool)
  | auguryCandidates (v : Array (ObjectId × CardType))
  | waterbendGenericCap (n : Nat)
  | waterbendActive (v : Bool)
  | waterbendTapIds (ids : Array ObjectId)
  | waterbendDone (v : Bool)
  | optionalWaterbendAnnounced (v : Bool)
  | optionalWaterbendPaid (v : Bool)
  | castAnyTypeMana (v : Bool)
  | chosenTargetChooser (v : Option PlayerId)
  | warpAnnounced (v : Bool)
  | warpCost (v : Option CostSpec)
  | warpCostOptions (opts : Array CostSpec)
  | staticAltCostOptions (opts : Array StaticAltCostOption)
  | clearActivationNonManaCosts
  | blitzAnnounced (v : Bool)
  | blitzCost (v : Option CostSpec)
  | blitzCostOptions (opts : Array CostSpec)
  | dashAnnounced (v : Bool)
  | dashCostOptions (opts : Array CostSpec)
  | spectacleAnnounced (v : Bool)
  | spectacleCostOptions (opts : Array CostSpec)
  | freerunningAnnounced (v : Bool)
  | freerunningCostOptions (opts : Array CostSpec)
  | surgeAnnounced (v : Bool)
  | surgeCostOptions (opts : Array CostSpec)
  | prowlAnnounced (v : Bool)
  | prowlCostOptions (opts : Array CostSpec)
  | lifeSubCursor (n : Nat)
  | grantCreatureHasteAndEndStepSacrifice (v : Bool)
  | permEntersTapped (v : Bool)
  | staticGrantHaste (v : Bool)
  | chosenCostObjects (ids : Array ObjectId)
  | chooseObjectCostDone (v : Bool)
  | emergeAnnounced (v : Bool)
  | emergeCost (v : Option EmergeOption)
  | emergeCostOptions (opts : Array EmergeOption)
  | emergeSacrificeId (v : Option ObjectId)
  | disturbCost (v : Option CostSpec)
  | castingDisturb (v : Bool)
  | moreThanMeetsTheEyeAnnounced (v : Bool)
  | moreThanMeetsTheEyeCostOptions (opts : Array CostSpec)
  | allowConverted (v : Bool)
  | mustCastConverted (v : Bool)
  | spliceAnnounced (v : Bool)
  | splicedCardIds (ids : Array ObjectId)
  | splicedCostSpecs (cs : Array CostSpec)
  | escalateDiscardIds (ids : Array ObjectId)
  | escalateCostSpecs (v : Array CostSpec)
  | escalatePendingCostSpec (v : Option CostSpec)
  | escalatePayLife (n : Nat)
  | madnessCast (v : Bool)
  | lateChooseX (v : Bool)
  | timesOffspring (n : Nat)
  | offspringAnnounced (v : Bool)
  | offspringPendingIdx (n : Nat)
  | offspringPaidSpecs (specs : Array CostSpec)
  | additionalChoiceMana (mc : ManaCost)
  | needsForage (v : Bool)
  | sacrificeOtherPred (pred : Option ObjectPred)
  | additionalChoiceCostSpec (cs : Option CostSpec)
  | buybackAnnounced (v : Bool)
  | buybackPaid (v : Bool)
  | buybackNextIdx (n : Nat)
  | buybackCostSpecs (v : Array CostSpec)
  | buybackPendingCostSpec (v : Option CostSpec)
  | buybackPayLife (n : Nat)
  | mutateAnnounced (v : Bool)
  | mutateCost (v : Option CostSpec)
  | mutateCostOptions (opts : Array CostSpec)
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
  /-- CR 616.1e / 614.1c / 614.12: Choose two distinct colors as `object` enters (Seal of the Guildpact). -/
  | asEntersChooseTwoColors (object : ObjectId) (color1 color2 : Color)
  | asEntersBuddyList (object : ObjectId) (subtype : CardSubtype)
  /-- CR 616.1e / 614.1c / 614.12: Choose creature `subtype` as `object` enters. -/
  | asEntersChooseCreatureType (object : ObjectId) (subtype : CardSubtype)
  /-- CR 616.1e / 614.1c / 614.12: Choose planeswalker `subtype` as `object` enters (Deification). -/
  | asEntersChoosePlaneswalkerType (object : ObjectId) (subtype : CardSubtype)
  /-- CR 616.1e / 614.1c / 614.12: Choose odd (`true`) or even (`false`) as `object` enters. -/
  | asEntersChooseOdd (object : ObjectId) (odd : Bool)
  /-- CR 616.1e / 614.1c / 614.12: Name nonland card `name` as `object` enters. -/
  | asEntersChooseCardName (object : ObjectId) (name : String)
  /-- CR 616.1e / 614.1c / 614.12: Choose `cardType` as `object` enters. -/
  | asEntersChooseCardType (object : ObjectId) (cardType : CardType)
  /-- CR 616.1e / 614.1c / 614.12: Choose basic land `subtype` as `object` enters (Multiversal Passage). -/
  | asEntersChooseBasicLandType (object : ObjectId) (subtype : CardSubtype)
  /-- CR 616.1e / 614.1c / 614.12: Choose `anchor` as `object` enters. -/
  | asEntersChooseAnchor (object : ObjectId) (anchor : String)
  /-- CR 616.1e / 614.1c / 614.12: Choose number `n` as `object` enters. -/
  | asEntersChooseNumber (object : ObjectId) (n : Int)
  /-- CR 616.1e / 614.1c / 614.12: Pay `amount` life as `object` enters (Phyrexian Processor). -/
  | asEntersPayLife (object : ObjectId) (amount : Nat)
  /-- CR 616.1e / 614.1c: Permanent enters with `kws` (e.g. Voidpouncer kicked). -/
  | entersWithKeywords (object : ObjectId) (kws : Array KeywordAbility)
  /-- CR 616.1e / 614.1c: Corrupted Shapeshifter enters as chosen `power`/`toughness` with `kw`. -/
  | asEntersChoosePtAndKeyword (object : ObjectId) (power toughness : Int) (kw : KeywordAbility)
  /-- CR 616.1e / 614.1c: Causes `object` to enter untapped. -/
  | entersUntapped (object : Option ObjectId)
  /-- CR 616.1e / 614.1c / 508.4: Causes `object` to enter tapped and attacking `target?`. -/
  | entersTappedAndAttacking (object : Option ObjectId) (target? : Option AttackTarget := none)
  /-- CR 616.1e / 614.1a: Removes a `kind` counter from `object` instead of destroying it. -/
  | saveFromDestroyRemoveCounters (object : ObjectId) (kind : CounterKind)
  /-- CR 616.1e / 614.1c / 614.12: Intrinsic enters-with-counters replacement on `object`. -/
  | entersWithCountersSelf (object : ObjectId) (kind : CounterKind) (amount : Nat)
  /-- CR 702.138c / 616.1e / 614.1c: Controller chooses one of several counter options as `object` enters/escapes (e.g. Tizerus Charger). -/
  | entersWithChosenCounter (object : ObjectId) (instIdx : Nat) (kind : CounterKind) (amount : Nat) (isEscape : Bool := false)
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
  /-- CR 616.1e / 122.6: Modifies the number of counters put on `object` (`count * mult + add`).
  When `effectOnly` is true (e.g. Doubling Season), skips counters placed as a cost or turn-based action. -/
  | modifyCountersPut (object : Option ObjectId) (kind : Option CounterKind) (add : Nat := 0) (mult : Nat := 1) (scope? : Option ObjectFilter := none) (byPlayer? : Option PlayerFilter := none) (effectOnly : Bool := false) (includePlayers : Bool := false)
  /-- CR 616.1e / 702.34a: Exiles `object` when leaving the stack instead of going elsewhere. -/
  | exileInsteadOfStackLeave (object : Option ObjectId)
  /-- CR 616.1e / 702.88a: Rebound exiles `object` as it resolves from stack and creates a next-upkeep cast delayed trigger for `controller`. -/
  | reboundExile (object : ObjectId) (controller : PlayerId)
  /-- CR 616.1e / 702.27a: Buyback puts `object` into its owner's hand instead of into that player's graveyard as it resolves. -/
  | buybackReturnToHand (object : ObjectId)
  /-- CR 616.1e / 716.3d: Adventure exiles `object` instead of putting it into its owner's graveyard as it resolves and grants a cast-from-exile permission to `controller`. -/
  | adventureExile (object : ObjectId) (controller : PlayerId)
  /-- CR 616.1e / 721.3d: Omen shuffles `object` into its owner's library instead of putting it into its owner's graveyard as it resolves. -/
  | omenShuffle (object : ObjectId)
  /-- CR 616.1e / 614.1a: Exiles `object` instead of putting it into a graveyard (optionally queueing a reflexive Wolf trigger, putting a `withCounter?` counter on the exiled card, or restricting to `ownerOnly` / non-tokens). -/
  | exileInsteadOfGraveyard (object : Option ObjectId) (createsWolf : Bool := false)
      (withCounter? : Option CounterKind := none)
      (ownerOnly : Option PlayerId := none) (includeTokens : Bool := true)
  /-- CR 616.1e / 614.1a: Exiles spell `object` as it resolves instead of putting it into its owner's graveyard (Goliath Daydreamer; Lilah sets `becomesPlotted := true`; Forger's Foundry sets `linkToSource?`; Gandalf of the Secret Fire sets `counterCount := 3`, `grantSuspend := true`; does not apply if countered). -/
  | exileSpellOnResolve (object : ObjectId) (withCounter? : Option CounterKind := none)
      (becomesPlotted : Bool := false) (linkToSource? : Option ObjectId := none)
      (counterCount : Nat := 1) (grantSuspend : Bool := false)
  /-- CR 616.1c / 707.5 (The Mimeoplasm): As `object` enters, exile `copyId` and `powerId` from graveyards; `object` enters as a copy of `copyCard` with `extraCounters` additional `+1/+1` counters. -/
  | mimeoplasmExileCopy (object copyId powerId : ObjectId) (copyCard : CardDef) (extraCounters : Nat)
  /-- CR 616.1e / 122.1c: Removes a shield counter from `object` instead of destroying it. -/
  | shieldCounterDestroy (object : ObjectId)
  /-- CR 616.1e / 121.2: Replaces a card draw by `player` with `factor` card draws. -/
  | replaceDraw (player : PlayerId) (factor : Nat := 2) (exceptFirstDrawStep : Bool := true)
  /-- CR 616.1e / 121.2: Replaces drawing one or more cards by `player` with drawing that many plus `add` (Quantum Riddler). -/
  | batchExtraDraw (player : PlayerId) (add : Nat := 1)
  /-- CR 616.1e / 121.6: Replaces a card draw by `player` with choosing land/nonland and revealing until one is found. -/
  | replaceDrawWithRevealUntil (player : PlayerId) (optional : Bool := true)
  /-- CR 616.1e / 701.50: Replaces connive by `player`'s creature with drawing `n` cards, then conniving. -/
  | extraDrawOnConnive (player : PlayerId) (n : Nat := 1)
  /-- CR 616.1e / 614.1a: Adds `bonus` to noncombat damage dealt by `source`. -/
  | addNoncombatDamage (source : Option ObjectId) (bonus : Nat)
  /-- CR 616.1e / 614.1a: Multiplies damage dealt by `source` by `factor`. -/
  | multiplyDamage (source : Option ObjectId) (factor : Nat := 2)
  /-- CR 616.1e / 614.1a (Ojer Axonil): Replaces noncombat damage less than `minAmount` with `minAmount`. -/
  | setMinDamage (source : Option ObjectId) (minAmount : Nat)
  /-- CR 616.1e / 119: Modifies life gained by `player` (`amount * mult + add`). -/
  | modifyLifeGain (player : PlayerId) (add : Nat := 0) (mult : Nat := 1)
  /-- CR 616.1e / 119.3: Modifies life lost by `player` (`amount * mult + add`). -/
  | modifyLifeLoss (player : PlayerId) (add : Nat := 0) (mult : Nat := 2)
  /-- CR 616.1e / 701.17: Modifies cards milled by `player` (`count * mult + add`). -/
  | modifyMill (player : PlayerId) (add : Nat := 0) (mult : Nat := 1)
  /-- CR 616.1e / 614.6 / 111: Creates `extraCount` extra `extraToken`s alongside tokens
  created by `player` — once per token-creation event when `triggerPred == .anyObject`
  (`"If you would create one or more tokens, instead create those tokens plus an additional ..."`),
  or once per matching token for typed predicates (`"If you would create a Food token, ..."`). -/
  | createExtraTokenWithFood (player : PlayerId) (extraToken : CardDef)
      (extraCount : Nat := 1) (triggerPred : ObjectPred := .hasSubtype (.literal .food))
      (perEvent : Bool := false)
  /-- CR 616.1e / 111: Replaces tokens matching `fromPred` created under `player`'s control with `newToken`. -/
  | artifactTokensBecome (player : PlayerId) (newToken : CardDef) (fromPred : ObjectPred := .hasType .artifact)
  /-- CR 616.1e / 111: Replaces each token matching `fromPred` created under `player`'s control with one of each token in `replacements` (Academy Manufactor). -/
  | replaceTokensWithSet (player : PlayerId) (fromPred : ObjectPred) (replacements : Array CardDef)
  /-- CR 616.1e / 111: Decline optional token replacement (e.g. Flitwing, Lyev Detective). -/
  | declineReplaceTokens (player : PlayerId)
  /-- CR 616.1e / 111: Multiplies the number of matching tokens created under `player`'s control by `factor`. -/
  | multiplyTokenCreation (player : PlayerId) (factor : Nat := 2) (tokenPred? : Option ObjectPred := none)
  /-- CR 616.1e / 122.1d: Removes a stun counter from `object` instead of untapping it. -/
  | stunCounterUntap (object : ObjectId)
  /-- CR 616.1e / 614.1a: If `object` would untap during its controller's untap step, remove
  a `kind` counter from it instead; if you do, untap it (*Bewitching Leechcraft*). Each
  separate instance is keyed by `(sourceTs, occ)` so multiple Auras apply separately. -/
  | untapStepRemoveCounterInstead (object : ObjectId) (sourceTs : Nat × Nat) (occ : Nat) (kind : CounterKind)
  /-- CR 616.1e / 121.6: Redirects `player`'s card draw to `receiver` instead (Notion Thief). -/
  | redirectDraw (player receiver : PlayerId) (exceptFirstDrawStep : Bool := true)
  /-- CR 616.1e / 614.1a: Reveals `object` and shuffles it into its owner's library instead of putting it into a graveyard (Nexus of Fate). -/
  | shuffleIntoLibraryInsteadOfGraveyard (object : ObjectId) (reveal : Bool := true)
  /-- CR 616.1e / 614.1a: Puts discarded `object` on top of its owner's library instead of into a graveyard (Library of Leng). -/
  | discardToLibraryTop (object : ObjectId)
  /-- CR 616.1e / 614.1a: Declines optional Library of Leng replacement, putting discarded `object` into graveyard. -/
  | discardToGraveyardDeclineLeng (object : ObjectId)
  /-- CR 616.1e / 614.1a: Puts discarded `object` onto the battlefield (optionally with
  `withCounters?` counters, e.g. Dodecapod) instead of into its owner's graveyard when discarded
  by an opponent's spell or ability (Obstinate Baloth). -/
  | discardSelfToBattlefield (object : ObjectId) (withCounters? : Option (CounterKind × Nat) := none)
  /-- CR 106.12b / 614.1a: Multiply mana produced when tapping a permanent for mana (Nyxbloom Ancient, Virtue of Strength). -/
  | multiplyTappedMana (factor : Nat)
  /-- CR 106.12b / 614.1a: Replace mana produced when tapping a permanent for at least `minAmount` mana with one `replacement` (Contamination, Damping Sphere). -/
  | replaceTappedMana (replacement : ManaType) (minAmount : Nat := 1)
  /-- CR 616.1e / 104.2b: Replaces drawing from an empty library with winning the game (Laboratory Maniac). -/
  | winOnEmptyLibraryDraw (player : PlayerId)
  /-- CR 616.1e / 121.4: Skips drawing a card while the player's library is empty (Living Conundrum). -/
  | skipEmptyLibraryDraw (player : PlayerId)
  /-- CR 616.1e / 702.52a: Replaces drawing a card with milling `n` cards and returning `cardId` from graveyard to hand (Dredge). -/
  | dredgeDraw (player : PlayerId) (cardId : ObjectId) (n : Nat)
  /-- CR 616.1e / 702.52a: Declines optional Dredge replacement on this draw. -/
  | declineDredgeDraw (player : PlayerId)
  /-- CR 614.9: Redirects damage dealt to `fromRec` (or pinned `fromObject?`) to `toObject` instead,
  optionally bounded by `remaining?` damage shield (Heroic Sacrifice, Carom). -/
  | redirectDamageToPermanent (fromRec : RecipientFilter) (toObject : ObjectId) (controller : PlayerId)
      (fromObject? : Option ObjectId := none) (remaining? : Option Nat := none)
  /-- CR 614.9 (`Goblin Psychopath`): Redirects combat (or any) damage dealt by `srcId` to `toPlayer` instead. -/
  | redirectDamageFromSource (srcId : ObjectId) (toPlayer : PlayerId)
      (combatOnly : Bool := true) (nextTimeOnly : Bool := true)
  /-- CR 614.1a: Replaces damage that would be dealt to `object` with putting that many `kind` counters on it (Phytohydra). -/
  | replaceDamageWithCounters (object : ObjectId) (kind : CounterKind)
  /-- CR 702.84a: If `object` would leave the battlefield to a zone other than exile, exile it instead (Unearth). -/
  | exileIfLeavesBattlefield (object : ObjectId)
  /-- CR 701.19a: Regeneration replacement shield saves `object` from destruction. -/
  | regenerateDestroy (object : ObjectId)
  /-- CR 702.89a: Umbra armor on `aura` saves enchanted `object` from destruction,
  removing all damage marked on `object` and destroying `aura` instead. -/
  | umbraArmorDestroy (object : ObjectId) (aura : ObjectId)
  /-- CR 702.82a / 113.2c: Sacrifice `sacId` as `object` enters for Devour instance `instIdx`. -/
  | devourSacrifice (object : ObjectId) (instIdx : Nat) (sacId : ObjectId)
  /-- CR 702.82a / 113.2c: Finish Devour instance `instIdx` on `object` and enter with `devourN * count` `+1/+1` counters. -/
  | devourDone (object : ObjectId) (instIdx devourN : Nat)
  /-- CR 702.136a / 113.2c: Choose a `+1/+1` counter for Riot instance `instIdx` on `object`. -/
  | riotPlusOneCounter (object : ObjectId) (instIdx : Nat)
  /-- CR 702.136a / 113.2c: Choose haste for Riot instance `instIdx` on `object`. -/
  | riotHaste (object : ObjectId) (instIdx : Nat)
  /-- CR 702.98a / 113.2c: Choose to have `object` enter with a `+1/+1` counter for Unleash instance `instIdx`. -/
  | unleashPlusOneCounter (object : ObjectId) (instIdx : Nat)
  /-- CR 702.98a / 113.2c: Decline putting a `+1/+1` counter on `object` for Unleash instance `instIdx`. -/
  | unleashDecline (object : ObjectId) (instIdx : Nat)
  /-- CR 702.38a–b / 113.2c: Reveal `cardId` from hand as `object` enters for Amplify instance `instIdx`. -/
  | amplifyReveal (object : ObjectId) (instIdx : Nat) (cardId : ObjectId)
  /-- CR 702.38a–b / 113.2c: Finish Amplify instance `instIdx` on `object` and enter with `amplifyN * count` `+1/+1` counters. -/
  | amplifyDone (object : ObjectId) (instIdx amplifyN : Nat)
  /-- CR 614.1a: Put `object` on the bottom of its owner's library instead of into a graveyard (Quintorius, Loremaster). -/
  | bottomOfLibraryInsteadOfGraveyard (object : ObjectId)
  /-- CR 614.1c: As `object` enters, remove all counters from `chosen` matching `scope` and enter with `multiplier * removed` counters of `addKind` (Sin, Unending Cataclysm). -/
  | entersRemovingAllCounters (object : ObjectId) (scope : ObjectFilter)
      (addKind : CounterKind) (multiplier : Nat) (chosen : Array ObjectId)
  /-- CR 614.1c: As `object` enters, exile `chosen` cards and enter with `perCard * count` counters of `addKind` (Mimeoplasm, Revered One). -/
  | entersExilingCardsForCounters (object : ObjectId) (addKind : CounterKind)
      (perCard : Nat) (linkToSource : Bool) (chosen : Array ObjectId)
  /-- CR 614.1c: As `object` enters, discard `chosen` cards and enter with one counter of each kind in `keywordCounters` matching a keyword on a discarded card (Indominus Rex, Alpha). -/
  | entersDiscardingForKeywordCounters (object : ObjectId) (keywordCounters : Array CounterKind)
      (chosen : Array ObjectId)
  /-- CR 702.35a Madness: discard `object` into exile instead of graveyard and queue madness cast trigger. -/
  | madnessDiscard (object : ObjectId)
  /-- CR 310.9a / 310.12a Battle: choose `protector` as `object` enters the battlefield. -/
  | asEntersChooseProtector (object : ObjectId) (protector : PlayerId)
  | asEntersChoosePlayer (object : ObjectId) (player : PlayerId)
  /-- CR 614.12 (Sower of Discord): choose two distinct players as `object` enters the battlefield. -/
  | asEntersChooseTwoPlayers (object : ObjectId) (p1 p2 : PlayerId)
  /-- CR 121.2 / 614.1a (Alms Collector): when `player` would draw `minCards` or more cards in one
  draw event, instead `controller` and `player` each draw one card. -/
  | replaceMultiDraw (player controller : PlayerId) (minCards : Nat := 2)
  /-- CR 701.32 / 614.1a (Plots That Span Centuries): next time `player` would set a scheme in
  motion, set `count` schemes in motion instead. -/
  | setSchemeMultiple (player : PlayerId) (count : Nat)
  /-- CR 614.1c (Mariposa Military Base): accept optional enters-tapped and get `count` `kind` counters. -/
  | mayEnterTappedGetCounters (object : ObjectId) (kind : CounterKind) (count : Nat)
  /-- CR 614.1c (Mariposa Military Base): decline optional enters-tapped. -/
  | declineMayEnterTappedGetCounters (object : ObjectId)
  /-- CR 614.1c (Master Biomancer, Displaced Dinosaurs): `object` enters with additional `subtypes`
  (and `addTypes`, with base P/T `basePT?`) in addition to its other types, optionally bundled with
  entering counters as a single replacement effect. -/
  | entersWithAddedSubtypes (object : ObjectId) (subtypes : Array CardSubtype)
      (counters? : Option (CounterKind × Nat) := none)
      (addTypes : Array CardType := #[])
      (basePT? : Option (Int × Int) := none)
  /-- CR 614.1c (Don't Blink): shuffle `object` into its owner's library instead of entering from exile. -/
  | shuffleInsteadOfEnteringFromExile (object : ObjectId)
  /-- CR 614.1c (Rescuer Sphinx): bounce `bounceId` as `object` enters to enter with `count` `kind` counters. -/
  | asEntersBounceForCounters (object : ObjectId) (bounceId : ObjectId) (kind : CounterKind) (count : Nat)
  /-- CR 614.1c (Rescuer Sphinx): decline optional as-enters bounce for counters. -/
  | declineAsEntersBounceForCounters (object : ObjectId)
  /-- CR 121.6 / 614.1a (Underrealm Lich, Hullbreacher): replace a draw by `player` with executing `repl`. -/
  | replaceDrawInstr (player : PlayerId) (sourceId : ObjectId) (controller : PlayerId) (repl : Instruction)
  /-- CR 614.1a / 111: replace tokens created under `player`'s control with copies of creature `targetId`. -/
  | replaceTokensWithChosenCreatureCopy (player : PlayerId) (targetId : ObjectId)
  /-- CR 614.1a / 616.1 (Melira, the Living Cure): cap counters of `kind` put on a player at `cap`
  once per turn (non-commuting with counter multipliers/adders/dividers). -/
  | capPlayerCountersOncePerTurn (kind : CounterKind) (cap : Nat)
  /-- CR 614.1a / 616.1 (Vorinclex, Monstrous Raider): divide counters put by `divFactor` rounded
  down (non-commuting with counter adders/multipliers/caps). -/
  | divideCountersPut (kind? : Option CounterKind) (divFactor : Nat)
deriving Inhabited, BEq

/-- Priority tier of a `ReplacementKind` under CR 616.1a–e. -/
def ReplacementKind.tier : ReplacementKind → ReplacementTier
  | .entersUnderControl .. => .control
  | .entersAsCopy .. => .copy
  | .entersAsCopyCreatureUntilEot .. => .copy
  | .mimeoplasmExileCopy .. => .copy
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
  /-- CR 615: Prevent all damage (or all combat damage when `combatOnly`) that would be dealt to `target`. -/
  | preventAllDamageToPermanent (target : ObjectId) (combatOnly : Bool := false)
  /-- CR 615: Prevent all damage (or all combat damage when `combatOnly`) that would be dealt by `source`. -/
  | preventAllDamageFromSource (source : ObjectId) (combatOnly : Bool := false)
  /-- CR 702.16e: Protection on `protectedObject` prevents all damage from `damageSource`. -/
  | protectionPreventDamage (protectedObject : ObjectId) (damageSource : ObjectId)
  /-- CR 702.16j: Protection from everything on `player` prevents all damage to `player`. -/
  | protectionFromEverythingPlayer (player : PlayerId)
  /-- CR 615: Prevent all damage (or all noncombat damage when `noncombatOnly`) that would be dealt to `player`. -/
  | preventAllDamageToPlayer (player : PlayerId) (noncombatOnly : Bool := false)
  /-- CR 122.1c: Shield counter on `object` prevents damage that would be dealt to it and removes a shield counter. -/
  | shieldCounterPreventDamage (object : ObjectId)
  /-- CR 615.7: Prevent the next `amount` damage that would be dealt to `target`. -/
  | preventNextDamageToPermanent (target : ObjectId) (amount : Nat)
  /-- CR 615.7: Prevent the next `amount` damage that would be dealt to `player`. -/
  | preventNextDamageToPlayer (player : PlayerId) (amount : Nat)
  /-- CR 615: Prevent all combat damage that would be dealt to any permanent or player (Darkness, Arachnogenesis). -/
  | preventAllCombatDamage (sourcePred? : Option ObjectPred := none) (controller? : Option PlayerId := none)
  /-- CR 615: Prevent all but `keep` damage that would be dealt to `target` (Hyperion, Supreme Hero). -/
  | preventAllButDamageToPermanent (target : ObjectId) (keep : Nat)
  /-- CR 615: Prevent all but `keep` damage that would be dealt to `player` (Hyperion, Supreme Hero). -/
  | preventAllButDamageToPlayer (player : PlayerId) (keep : Nat)
  /-- CR 615: Prevent all damage that would be dealt to `target` and put that many `kind` counters on it (Panther Habit). -/
  | preventDamagePutCounters (target : ObjectId) (kind : CounterKind)
  /-- CR 615 / 615.12: If damage would be dealt to `target` while it has a `kind` counter on it,
  prevent that damage and remove one `kind` counter (or `min(dmg, counters)` when `perDamage`),
  optionally giving each player a `giveEachPlayerKind?` counter for each counter removed (Undergrowth Champion, Bloatfly Swarm). -/
  | preventDamageRemoveCounter (target : ObjectId) (kind : CounterKind)
      (perDamage : Bool := false) (giveEachPlayerKind? : Option CounterKind := none)
      (unconditional : Bool := false)
  /-- CR 615: Prevent damage to `player` from matching sources (or a specific chosen source), optionally dealing back to source/controller (Comeuppance) or strictly to controller (Deflecting Palm), or putting a counter on the effect's source (Nine Lives). -/
  | preventDamageToPlayerWith (player : PlayerId) (sourcePred? : Option ObjectPred := none)
      (dealBack : Bool := false) (putCounterOnSource? : Option CounterKind := none)
      (chosenSourceId? : Option ObjectId := none)
      (nextTimeOnly : Bool := false) (controllerOnly : Bool := false)
      (noncombatOnly : Bool := false)
  /-- CR 615: Prevent damage (or combat damage when `combatOnly`) to battlefield permanents matching `targetFilter` from matching sources, optionally dealing back to source/controller (Comeuppance). -/
  | preventDamageToMatchingDealBack (targetFilter : ObjectFilter) (sourcePred? : Option ObjectPred := none)
      (controller : PlayerId) (dealBack : Bool := true) (combatOnly : Bool := false)
  /-- CR 615: Prevent all damage (or combat damage) that would be dealt to `player?` (`none` = any
  player, optionally restricted to damage from `sourceId?`, and one-shot when `nextTimeOnly`) and
  create that many `token`s under `controller`'s control (Inkshield, Ria Ivor, Bane of Bladehold). -/
  | preventDamageToPlayerCreateTokens (player? : Option PlayerId) (combatOnly : Bool := true)
      (controller : PlayerId) (token : CardDef)
      (sourceId? : Option ObjectId := none) (nextTimeOnly : Bool := false)
  /-- CR 615 / 603.12: Prevent all damage that would be dealt to permanent `target` and queue
  reflexive `reflexiveEffect` when prevented (Phyrexian Vindicator). -/
  | preventDamageToPermanentReflexive (target : ObjectId) (controller : PlayerId)
      (reflexiveEffect : Effect)
  /-- CR 615.10 / 702.64a–c: Static partial damage prevention on `target` (such as Absorb `amount`):
  prevents up to `amount` damage from a single source in this damage event without consuming a finite shield. -/
  | preventStaticDamageToPermanent (target : ObjectId) (amount : Nat)
  /-- CR 615 / 603.12: Prevent matching damage to `player` and queue reflexive `reflexiveEffect` when prevented (Judgment of Alexander, New Way Forward). -/
  | preventDamageToPlayerReflexive (player : PlayerId) (sourcePred? : Option ObjectPred := none)
      (combatOnly : Bool := false) (nextTimeOnly : Bool := false)
      (controller : PlayerId) (reflexiveEffect : Effect)
      (chosenSourceId? : Option ObjectId := none)
  /-- CR 615: Prevent damage to `player` and each opponent of `controller` mills that many cards (The Mindskinner). -/
  | preventDamageMillEachOpponent (player : PlayerId) (controller : PlayerId)
  /-- CR 615 / 615.12: Prevent combat damage from `sourceId` to `damagedPlayer`; `sourceController` and `damagedPlayer` each draw half that many cards, rounded down (Sokrates, Athenian Teacher). -/
  | preventCombatDamageToPlayerDrawHalf (sourceId : ObjectId) (sourceController : PlayerId) (damagedPlayer : PlayerId)
  /-- CR 615: Prevent half the damage (rounded up when `roundUp`, down otherwise) that would be dealt
  to matching `recipient`. -/
  | preventHalfDamage (source : ObjectId) (recipient : RecipientFilter := .any) (roundUp : Bool := true)
  /-- CR 615 (Weeping Angel): Prevent combat damage from `source` to creature `target` and shuffle `target` into its owner's library. -/
  | preventCombatDamageToCreatureShuffle (source : ObjectId) (target : ObjectId)
  /-- CR 615 (Chant of Vitu-Ghazi): Prevent all damage (or combat damage when `combatOnly`) that
  would be dealt by sources matching `sourcePred`; when `gainLifeController := true`, `controller`
  gains life equal to the damage prevented this way. -/
  | preventAllDamageFromPred (sourcePred : ObjectPred) (combatOnly : Bool := false)
      (controller : PlayerId) (gainLifeController : Bool := false)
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
  /-- Active only during combat phase number `targetCombat` of `turn` (Illusionist's Gambit,
  CR 611.2a / BLC ruling 9520); expires at the end of that combat phase or at cleanup of `turn`. -/
  | duringNextCombat (turn : Nat) (targetCombat : Nat)
  /-- Ends at the end of step or phase `s` (CR 500.5). -/
  | untilEndOfStepOrPhase (s : StepOrPhase)
  /-- Expires as step or phase `s` begins (CR 500.4). -/
  | untilStepOrPhase (s : StepOrPhase)
  /-- Expires as `p`'s next turn begins (CR 611.2a). -/
  | untilNextTurnOf (p : PlayerId)
  /-- Expires as `step` begins on `p`'s next turn (or later this turn if `p`'s turn
  and `step` hasn't begun yet, CR 611.2a). -/
  | untilNextStepOf (p : PlayerId) (step : Step)
  /-- Ends after `obj`'s current controller's next untap step (CR 611.2a; Lorthos, Tangle). -/
  | untilControllersNextUntap (obj : ObjectId)
  /-- Ends in cleanup of `p`'s first turn that began after creation (CR 611.2a). -/
  | untilEndOfNextTurnOf (p : PlayerId)
  /-- Ends at the end of step or phase `s` on `p`'s next turn (CR 611.2a, e.g. Brazen Cannonade:
  "Until end of combat on your next turn"). -/
  | untilEndOfStepOnNextTurnOf (p : PlayerId) (s : StepOrPhase)
  /-- Active only during `p`'s next turn strictly after `createdTurn` (Gideon Jura +2, CR 611.2a);
  expires in cleanup of that turn (or if `p` leaves the game). -/
  | duringNextTurnOf (p : PlayerId) (createdTurn : Nat)
  /-- Expires when `src` exiles another card (Superior Foes of Spider-Man, CR 611.2a / 400.7). -/
  | untilAnotherExiledWith (src : ObjectId)
  /-- Lasts for as long as `src` remains on the battlefield (CR 611.2b / 702.26f). -/
  | whileSourceOnBattlefield (src : ObjectId)
  /-- Lasts for as long as `src` remains tapped on the battlefield (CR 611.2b). -/
  | whileTapped (src : ObjectId)
  /-- Lasts for as long as `src` remains face up (CR 611.2b / The Doctor's Childhood Barn). -/
  | whileFaceUp (src : ObjectId)
  /-- Lasts until a player planeswalks away from a Plane card (not a Phenomenon; CR 901.11 / Chaotic Aether). -/
  | untilPlaneswalkAwayFromPlane (createdEventIdx : Nat)
  /-- Lasts until `src` leaves the battlefield (CR 611.2a / 702.26d). Unlike
  `.whileSourceOnBattlefield`, phasing `src` out does not end or suppress it. -/
  | untilSourceLeaves (src : ObjectId)
  /-- Lasts for as long as `src` has at least one `k` counter (CR 611.2b). -/
  | whileSourceHasCounter (src : ObjectId) (k : CounterKind)
  /-- Lasts for as long as `player` has at least one `k` counter (CR 611.2b, Miss Highwater). -/
  | whilePlayerHasCounter (player : PlayerId) (k : CounterKind)
  /-- Lasts for as long as `player` is the monarch (CR 611.2b / 726, Palace Jailer). -/
  | whilePlayerIsMonarch (player : PlayerId)
  /-- Lasts for as long as `controller` controls `src` on the battlefield (CR 611.2b). -/
  | whileControlledBy (src : ObjectId) (controller : PlayerId)
  /-- Lasts for as long as `attachment` remains attached to `host` on the battlefield (CR 611.2b, Eriette / Assimilation Aegis). -/
  | whileAttached (attachment host : ObjectId)
  /-- Lasts for as long as `obj` remains in `z` (CR 611.2b / 400.7). -/
  | whileInZone (obj : ObjectId) (z : Zone)
  /-- Lasts until `obj` leaves its owner's hand or a step or phase that isn't
  an upkeep step begins, whichever comes first (CR 702.57b Forecast). -/
  | untilLeaveHandOrNonUpkeep (obj : ObjectId)
  /-- Lasts for as long as exiled card `exiledCard` remains encoded on battlefield creature `creature` (CR 702.99a Cipher). -/
  | whileEncoded (exiledCard creature : ObjectId)
  /-- Lasts indefinitely (until the affected object leaves its zone, CR 400.7 / 611.2a). -/
  | indefinite
  /-- Lasts perpetually across all zone changes until the end of the game (Alchemy / MBA). -/
  | perpetual
deriving DecidableEq, Inhabited, BEq

/-- Whether this duration is a resolving-effect timed or `untilSourceLeaves`
duration whose affected set is locked in when created (CR 611.2b–c / 702.26b,d,e). -/
def EffectDuration.isTimedResolvingDuration : EffectDuration → Bool
  | .untilEndOfTurn | .untilEndOfCombat | .duringNextCombat _ _ | .untilEndOfStepOrPhase _ | .untilStepOrPhase _
  | .untilNextTurnOf _ | .untilNextStepOf _ _ | .untilControllersNextUntap _ | .untilEndOfNextTurnOf _
  | .untilEndOfStepOnNextTurnOf _ _ | .duringNextTurnOf _ _
  | .untilSourceLeaves _ | .untilAnotherExiledWith _ | .untilPlaneswalkAwayFromPlane _ => true
  | .whileSourceOnBattlefield _ | .whileTapped _ | .whileSourceHasCounter _ _
  | .whilePlayerHasCounter _ _ | .whilePlayerIsMonarch _
  | .whileControlledBy _ _ | .whileAttached _ _ | .whileInZone _ _ | .untilLeaveHandOrNonUpkeep _ | .whileEncoded _ _ | .whileFaceUp _ | .indefinite | .perpetual => false

/-- Whether this duration ends in the cleanup step of the current turn (CR 514.2). -/
@[inline] def EffectDuration.endsAtCleanup : EffectDuration → Bool
  | .untilEndOfTurn | .duringNextCombat _ _ => true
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
  /-- Commanders owned by `p` with `RulebreakerSpec.chooseCommanderColor`
  (Clara Oswald, CR 105.4 / 903.4b): applies in all zones across zone changes. -/
  | chooseColorCommander (p : PlayerId)
deriving Inhabited, BEq

/-- Abilities added by a Layer 6 effect (CR 613.1f). -/
structure AbilitySet where
  keywords : Array KeywordAbility := #[]
  firstStrikeOnYourTurn : Bool := false
  staticAbilities : Array StaticAbility := #[]
  triggeredAbilities : Array TriggeredAbility := #[]
  activatedAbilities : Array ActivatedAbility := #[]
  ironFistTapGrants : Nat := 0
  /-- Lexical `stepEnv` captured when triggered/activated abilities were granted
  inside a bound step (e.g. Massimo, the Magician linking the exiled card). -/
  boundStepEnv : Array (VarId × StepOutcome) := #[]
  /-- Layer-6 override of an Aura's enchant restriction (Animate Dead, CR 303.4 / 613.1f). -/
  enchantRestrictionOverride? : Option TargetSlot := none
  /-- Source Aura ID exempted from protection granted by this `AbilitySet` (Flickering Ward, CR 702.16c). -/
  keepSourceAuraId? : Option ObjectId := none
  /-- Permanent that granted the activated/triggered abilities in this `AbilitySet` (Trusty Boomerang). -/
  grantorId? : Option ObjectId := none
  /-- Source permanent and spell caster for a CR 400.7b static spell-keyword grant
  (`StaticPlayRule.grantKeywordToSpells`), keeping the transferred effect dependent on the source
  retaining that static ability and matching `caster` (CR 611.3a–b). -/
  staticGrantSource? : Option (ObjectId × PlayerId) := none
  /-- Explicit CR 613.7 timestamp carried across CR 400.7a–b stack-to-battlefield effect transfers. -/
  timestampOverride? : Option (Nat × Nat) := none
  /-- Original `EffectId` carried across CR 400.7a stack-to-battlefield effect transfers
  (including materialized `nextSpellHasKeyword` grants) for CR 702.175b Offspring identity. -/
  sourceEffectId? : Option EffectId := none
  /-- Per-source Offspring occurrence index for a CR 400.7b static spell-keyword grant (CR 702.175b). -/
  staticGrantIdx : Nat := 0
  /-- True for `gainAsYouCast` static spell-keyword grants (e.g. Zinnia, Valley's Voice,
  BLC ruling 9668) that remain on the spell/permanent even if `staticGrantSource?` leaves
  the battlefield or loses abilities before resolution. -/
  staticGrantPersist : Bool := false
deriving Inhabited, BEq

/-- Abilities removed by a Layer 6 effect (CR 613.1f). -/
inductive AbilityRemoval where
  | none
  | all
  | loseIndestructible
  | loseKeywords (ks : Array KeywordAbility)
deriving Inhabited, BEq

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
  | setName (name : String)                                            -- Layer 3 name change (CR 613.1c, Honest Work)
  | types (mode : SetOrAdd) (types : Array CardType)
      (subtypes : Array CardSubtype) (supertypes : Array Supertype)
      (removeTypes : Array CardType := #[])
      (removeSubtypes : Array CardSubtype := #[])
      (removeSupertypes : Array Supertype := #[])
      (removeAllCreatureTypes : Bool := false)                         -- Layer 4 (CR 613.1d)
      (removeAllLandTypes : Bool := false)                             -- Layer 4 (CR 305.7 / 613.1d)
  | colors (mode : SetOrAdd) (colors : ColorSet)
      (removeColors : ColorSet := ColorSet.empty)                      -- Layer 5 (CR 613.1e)
  | abilities (add : AbilitySet) (remove : AbilityRemoval)             -- Layer 6 (CR 613.1f)
  | ptCda (cda : PtCda)                                                -- Layer 7a–7c dynamic P/T (CR 613.4a–c)
  | ptSet (power toughness : Int)                                      -- Layer 7b (CR 613.4b)
  | powerSet (power : Int)                                             -- Layer 7b power-only (CR 613.4b, Turtle-Duck)
  | toughnessSet (toughness : Int)                                     -- Layer 7b toughness-only (CR 613.4b / 701.10g, Tree of Perdition)
  | ptModify (power toughness : Int)                                   -- Layer 7c (CR 613.4c)
  | ptSwitch                                                           -- Layer 7d (CR 613.4d)
deriving Inhabited, BEq

/-- Continuous rule or cost/restriction effect affecting a player (CR 611.2c / 613.11). -/
inductive PlayerRule where
  | additionalLands (n : Nat := 1)
  | protectionFromEverything
  | lifeCantChange
  | lifeLocked
  | cantGainLife
  | cantLoseLife
  | cantCastSpells
  /-- This player can't cast spells matching `pred` (evaluated with `controller` / `sourceId?`, e.g. Ranger-Captain of Eos, CR 101.2 / 601.2). -/
  | cantCastMatchingSpells (pred : ObjectPred) (controller : PlayerId) (sourceId? : Option ObjectId := none)
  | cantPlayLands
  | typeSpellCostLess (cardType : CardType) (n : Nat)
  | supertypeSpellCostLess (supertype : Supertype) (n : Nat)
  | spellsCostLess (pred : ObjectPred) (n : Nat)
  | jaceLoyaltyAtInstantSpeed
  | legendRuleOff
  | mountainExtraRed (n : Nat := 1)
  | nextSpellCantBeCountered
  | nextSpellHasKeyword (filter : ObjectPred) (kw : KeywordAbility)
  | nextSpellHasFlash (filter : ObjectPred)
  | nextSpellCostLess (filter : ObjectPred) (n : Nat)
  | nextSpellFree (filter : ObjectPred)
  | nextSpellPayLifeEqualManaValue (filter : ObjectPred)
  | cantAttackJaces (jaceController : PlayerId)
  | cantAttackPlayer (target : Option PlayerId := none)
  | assignCombatDamageEqualToughness
  | pendingFreeRGCreature
  | controlsPlayer (controlled : PlayerId) (onNextTurn : Bool := false) (combatOnly : Bool := false)
      (extraTurnAfter : Bool := false)
  | protectionFrom (quality : ProtectionQuality) (sourceId? : Option ObjectId := none)
      (controller? : Option PlayerId := none)
  | hexproof (from? : Option QualityFilter := none) (sourceId? : Option ObjectId := none)
      (controller? : Option PlayerId := none)
  | maxHandSize (limit? : Option Nat)
  | maxLifeTotal (limit : Nat)
  | maxDrawsPerTurn (limit : Nat)
  | cantActivateAbilities
  | handRevealed
  | mayPlayFromHandOf (owner : PlayerId) (landsAllowed : Bool := true)
  | maxBlockersPerPlayer (maxBlockers : Nat)
  | spendManaAsAnyColor (fromColor? : Option Color := none) (forSource? : Option ObjectId := none)
      (spellPred? : Option ObjectPred := none) (anyType : Bool := false)
      (abilitySourcePred? : Option ObjectPred := none)
  /-- Any time this player could activate a mana ability, they may pay 1 life to add `{C}` (Channel). -/
  | payLifeForColorlessAsManaAbility
  /-- Spells this player casts cost `{n}` more to cast (CR 601.2f, e.g. Tax Collector). -/
  | spellCostMore (n : Nat)
  /-- This player can't lose the game (e.g. Angel's Grace, CR 104.3). -/
  | cantLoseGame
  /-- This player can't win the game (e.g. Angel's Grace, CR 104.2). -/
  | cantWinGame
  /-- Damage that would reduce this player's life total to less than 1 reduces it to 1 instead (Angel's Grace, CR 120.4c / 614.1a). -/
  | damageReducesLifeToAtLeastOne
  /-- Spells matching `pred` (evaluated with this player as controller) can't be countered (Veil of Summer, CR 101.2 / 701.6a). -/
  | spellsCantBeCountered (pred : ObjectPred := .anyObject)
  /-- This player can't draw cards (Mornsong Aria, CR 101.2 / 121). -/
  | cantDrawCards
  /-- This player can't cast spells from zones other than `zone` (Avatar's Wrath, CR 101.2 / 601.2). -/
  | cantCastOutsideZone (zone : ZoneKind)
  /-- This player can't play cards matching `cardPred` (lands or spells) from `zone` (Memory Vessel, Tomik, CR 101.2 / 305.1 / 601.2). -/
  | cantPlayFromZone (zone : ZoneKind) (cardPred : ObjectPred := .anyObject)
  /-- This player doesn't lose unspent mana (or unspent mana of `color?`) as steps and phases end (The Last Agni Kai, CR 500.4). -/
  | dontLoseUnspentMana (color? : Option Color := none)
  /-- This player may look at the top card of their library any time (CR 401.5, e.g. Gwenom, Remorseless). -/
  | lookAtTopOfLibrary
  /-- This player may play cards (and lands when `landsAllowed`) from the top of their library
  (CR 601.3 / 305.1, e.g. Gwenom, Remorseless), optionally paying life equal to mana value instead of mana cost. -/
  | mayPlayFromTopLibrary (landsAllowed : Bool := true) (payLifeInsteadOfMana : Bool := false)
  /-- This player may cast spells (and play lands when `landsAllowed`) from their graveyard
  (CR 601.3 / 305.1, e.g. Forgotten Cellar). -/
  | mayPlayFromGraveyard (landsAllowed : Bool := false)
      (pred : ObjectPred := .anyObject)
      (extraCost? : Option CostSpec := none)
      (enterCounter? : Option CounterKind := none)
      (oneShot : Bool := false)
      (enterAddSubtype? : Option CardSubtype := none)
  /-- CR 729.1 / Strong, the Brutish Thespian: this player gains life rather than loses life from radiation. -/
  | gainLifeFromRadiation
  /-- CR 701.21a / Call for Aid: this player can't sacrifice any permanent whose `ObjectId` is in `ids`. -/
  | cantSacrificeObjects (ids : Array ObjectId)
  /-- CR 500.11 / 614.10 / 702.26m: this player skips `step` (e.g., extra turn skipping its untap step). -/
  | skipStep (step : Step)
  /-- River Song: this player draws cards from the bottom of their library rather than the top. -/
  | drawFromBottom
  /-- CR 701.38 / The Valeyard: while voting, this player may vote `extra` additional time(s). -/
  | extraVote (extra : Nat := 1) (optional : Bool := true)
  /-- The Master, Multiplied: triggered abilities this player controls can't cause them to sacrifice
  or exile permanents matching `pred`. -/
  | cantSacrificeOrExileFromOwnTriggers (pred : ObjectPred)
  /-- The Second Doctor: this player can't attack `protectedPlayer` or permanents they control. -/
  | cantAttackPlayerAndPermanents (protectedPlayer : PlayerId)
  /-- CR 702.143 / Singing Towers of Darillium: matching cards in hand without foretell have foretell
  for mana cost reduced by `reduceGeneric`. -/
  | grantForetell (cardPred : ObjectPred) (reduceGeneric : Nat := 2)
  /-- The Dining Car: activated abilities of matching permanents cost `{n}` less to activate. -/
  | abilityCostLess (scope : ObjectFilter) (n : Nat)
  /-- CR 606.3 (The Chain Veil, Oath of Teferi, Kaito, Dancing Shadow): allow `extra` additional
  activations per turn of `tag` abilities on permanents matching `scope` (non-stacking max
  `extra` when `setMaxPerTurn`, cumulative `+extra` otherwise). When `sourceId?` is set,
  `.sameAs .this` in `scope` refers to that specific object. -/
  | extraAbilityActivation (tag : ActivationMechanicTag) (scope : ObjectFilter)
      (extra : Nat := 1) (setMaxPerTurn : Bool := false)
      (sourceId? : Option ObjectId := none)
  /-- CR 122.1 / 101.2 (Melira, the Living Cure / Solemnity): this player can't get counters of
  `kind?` (`none` = any kind). -/
  | cantGetCounters (kind? : Option CounterKind := none)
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
  /-- CR 509.1b / 611.2c: `blocker` can't block creatures matching `attackerPred` (evaluated under `controller`). -/
  | cantBlockMatching (blocker : ObjectId) (controller : PlayerId) (attackerPred : ObjectPred)
  | cantActivateLoyaltyAbilities
  | uncounterable (object : ObjectId)
  | commandEmblem (object : ObjectId)
  | extraTrigger (object : ObjectId) (extra : Nat)
  | cantBeRegenerated (object : ObjectId)
  | returnOnOpponentMonarch (exiled : ObjectId) (exiler : PlayerId)
  | mustAttackPlayer (object : ObjectId) (target : PlayerId)
  | cantActivateAbilitiesOf (object : ObjectId) (unlessMana : Bool := false)
  | damageCantBePrevented (combatOnly : Bool := false) (sourceId? : Option ObjectId := none)
      (sourcePred? : Option (PlayerId × ObjectPred) := none)
  /-- CR 510.1a: `object` assigns no combat damage (Master of Cruelties). -/
  | assignsNoCombatDamage (object : ObjectId)
  /-- Permanents matching `(controller, scope)` can't have any of `keywords` (CR 101.2 / 613.1f, Arcane Lighthouse). -/
  | cantHaveKeywords (controller : PlayerId) (scope : ObjectFilter) (keywords : Array KeywordAbility)
  /-- All creatures able to block `object` must do so (CR 509.1c, Taunting Challenge). -/
  | mustBeBlockedByAll (object : ObjectId)
  | mustBlockIfAble (object : ObjectId)
  /-- `object` must attack or block this turn/combat if able (CR 508.1d / 509.1c, Hustle). -/
  | mustAttackOrBlockIfAble (object : ObjectId)
  /-- `object` can't become suspected (CR 701.60 / 101.2, Airtight Alibi). -/
  | cantBecomeSuspected (object : ObjectId)
  /-- `blocker` must block `attacker` this turn/combat if able (CR 509.1c, Maraleaf Rider). -/
  | mustBlockObject (blocker attacker : ObjectId)
  /-- Matching creatures must attack each combat if able and attack a player other than `excluded` if able
  without goading them (CR 508.1d, Maximum Carnage). -/
  | mustAttackOtherThan (controller : PlayerId) (scope : ObjectFilter) (excluded : PlayerId)
  /-- CR 701.27 / 101.2: `object` can't transform (Bound by Moonsilver). -/
  | cantTransform (object : ObjectId)
  /-- CR 508.1c / 611.2: `object` can't attack. -/
  | cantAttack (object : ObjectId)
  /-- CR 701.35a / 611.2: `object` is detained — it can't attack or block and its activated
  abilities (including mana and loyalty abilities) can't be activated. -/
  | detained (object : ObjectId)
  /-- CR 731.2a: `object` is a merged permanent whose under-components contribute their
  abilities in Layer 1a copiable values until it leaves the battlefield. -/
  | mergedPermanent (object : ObjectId)
  /-- CR 702.26 / The Pandorica, The Doctor's Childhood Barn: `object` can't phase in. -/
  | cantPhaseIn (object : ObjectId)
  /-- Ood Sphere: `object` can't become tapped unless being declared as an attacker. -/
  | cantBecomeTappedExceptAttacking (object : ObjectId)
  /-- CR 509.1b / Become the Pilot: `object` can't be blocked unless attacking its owner or a permanent its owner controls. -/
  | cantBeBlockedUnlessAttackingOwner (object : ObjectId)
  /-- CR 509.1c / Ace's Baseball Bat: `object` must be blocked by a creature matching `blockerPred` if able. -/
  | mustBeBlockedByMatching (object : ObjectId) (controller : PlayerId) (blockerPred : ObjectPred)
  /-- CR 901 / Fixed Point in Time: if a player would planeswalk from rolling the planar die, chaos ensues instead. -/
  | planeswalkBecomesChaos
  /-- CR 901.9 / Chaotic Aether: each blank roll of the planar die is a `{CHAOS}` roll. -/
  | blankPlanarDieIsChaos
  /-- CR 614.1c / Don't Blink: permanents matching `scope` entering from exile or cast from exile are shuffled into owners' libraries instead. -/
  | shuffleInsteadOfEnteringFromExile (controller : PlayerId) (scope : ObjectFilter)
  /-- CR 508.1d (Gideon Jura +2): creatures matching `(controller, scope)` attack planeswalker/battle
  `target` if able. -/
  | mustAttackObject (controller : PlayerId) (scope : ObjectFilter) (target : ObjectId)
  /-- CR 508.1d / 611.2c (The Brothers' War Ch II): creatures matching `(controller, scope)`
  attack `target` player each combat if able (dynamic scope evaluated each combat). -/
  | mustAttackPlayerScope (controller : PlayerId) (scope : ObjectFilter) (target : PlayerId)
  /-- CR 509.1 (Odric, Master Tactician): `chooser` chooses which creatures block and how they block. -/
  | youChooseBlockers (chooser : PlayerId)
  /-- CR 508.1c (Teyo, Geometric Tactician): each player may attack only the nearest living opponent
  in the last chosen direction (`directionRight = false` = left, `true` = right) and planeswalkers
  controlled by that opponent. -/
  | attackNearestOpponent (directionRight : Bool)
  /-- CR 702.57b (Forecast): `object` is played with revealed in its owner's hand
  until it leaves the hand or a non-upkeep step or phase begins. -/
  | cardRevealedInHand (object : ObjectId)
deriving Inhabited, BEq

/-- Continuous permission to play or cast an object or spend mana on it (CR 611.2 / 701.18). -/
inductive PlayPermissionSpec where
  | playFromExile (object : ObjectId) (perm : PlayPermission)
  | flashback (object : ObjectId) (cost? : Option CostSpec := none)
  | harmonize (object : ObjectId)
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

/-- CR 701.35a: `object` is detained until `player`'s next turn. -/
@[inline] def detainedUntilNextTurnOf (object : ObjectId) (player : PlayerId) : ContinuousEffectSpec :=
  .gameRule (.detained object) (.untilNextTurnOf player)

/-- `object` gains `{T}: Add {C}{C}` until `card` is cast from exile (CR 611.2, ruling 729). -/
@[inline] def colorlessGrantUntilCast (object : ObjectId) (card : ObjectId) : ContinuousEffectSpec :=
  .permission none (.colorlessGrant object card) .indefinite

/-- `object` gains flashback until end of turn (CR 611.2 / 702.34a). When `cost? = none`,
the flashback cost equals its mana cost; when `cost? = some cs` (e.g. Archmage's Newt saddled
flashback `{0}`), `cs` is the granted flashback cost. -/
@[inline] def flashbackUntilEot (object : ObjectId) (cost? : Option CostSpec := none) : ContinuousEffectSpec :=
  .permission none (.flashback object cost?) .untilEndOfTurn

/-- `object` gains harmonize until end of turn (CR 611.2 / 702.180a, e.g. Songcrafter Mage). -/
@[inline] def harmonizeUntilEot (object : ObjectId) : ContinuousEffectSpec :=
  .permission none (.harmonize object) .untilEndOfTurn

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

/-- `controller` controls `controlled` during their turn or next combat phase (CR 611.2, 724). -/
@[inline] def playerControl (controller controlled : PlayerId) (onNextTurn : Bool := false)
    (combatOnly : Bool := false) (extraTurnAfter : Bool := false) : ContinuousEffectSpec :=
  .playerRule controller (.controlsPlayer controlled onNextTurn combatOnly extraTurnAfter)
    (if onNextTurn then .indefinite else if combatOnly then .untilEndOfCombat else .untilEndOfTurn)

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

/-- How a spell was proposed to be cast (CR 601.2a). -/
inductive CastWay where
  | normal
  | alternative (name : String)          -- flashback, sneak, impending, prepare, miracle, cascade, free copy, etc.
deriving DecidableEq, Inhabited, BEq

/-- An additional or alternative cost choice recorded during announcement (CR 601.2b). -/
inductive AdditionalCostChoice where
  | kicker
  | kickerCost (cost : ManaCost)
  | multikicker (times : Nat)
  | squad (times : Nat)
  | offspring (times : Nat) (origin : OffspringOrigin)
  | replicate (times : Nat)
  | casualty (times : Nat)
  | bargain (sacrificed : ObjectId)
  | conspire (times : Nat)
  | blight (amount : Nat)
  | chooseTypeAndBehold (sub : CardSubtype) (chosen : Array ObjectId)
  | morph
  | gift (recipient : PlayerId)
  | teamwork (tapped : Array ObjectId)
  | behold (chosen : ObjectId)
  | sacrifice (sacrificed : ObjectId)
  | discard (discarded : ObjectId)
  | impending (timeCounters : Nat)
  | sneak (returned : ObjectId) (attackTarget : Option AttackTarget := none)
  | beamMeUp (returned : ObjectId)
  | evoke
  | flashback
  | harmonize
  | escape
  | genericMana (amount : Nat)
  | overload
  | cleave
  | delve (exiled : Array ObjectId)
  | staticAltCostSource (source : ObjectId)
  | webSlinging
  | mayhem
  | collectEvidence (amount : Nat)
  | bestow
  | phyrexianLife
  | foretell
  | warp
  | blitz
  | dash
  | spectacle
  | freerunning
  | surge
  | prowl
  | selfAltCost
  | chosenObject (chosen : ObjectId)
  | waterbend (amount : Nat) (tapped : Array ObjectId := #[])
  | entwine
  | emerge (sacrificed : ObjectId)
  | disturb
  | moreThanMeetsTheEye
  | madness
  | splice (splicedCards : Array ObjectId)
  | jumpStart
  | disguise
  | buyback
  | mutate
  | flashSacrificeAtCleanup
deriving DecidableEq, Inhabited, BEq

/-- Whether an activated ability is a non-mana or mana ability (CR 602.2b / 605.3b). -/
inductive ActivationKind where
  | nonMana (loyalty : Option Int) (equip : Bool) (powerUp : Bool) (boast : Bool)
      (abilityIdx : Option Nat := none) (exhaust : Bool := false)
      (hasXInManaCost : Bool := false)
  | mana (abilityIdx : Option Nat := none) (powerUp : Bool := false) (exhaust : Bool := false)
      (tapped : Bool := false)
deriving DecidableEq, Inhabited, BEq

def ActivationKind.abilityIdx? : ActivationKind → Option Nat
  | .nonMana _ _ _ _ idx _ _ => idx
  | .mana idx _ _ _ => idx

end Mtg.Engine
