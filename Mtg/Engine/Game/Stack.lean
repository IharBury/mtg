import Mtg.Engine.Game.Object

/-!
# Stack entries and proposed casts (CR 405 / 601)

`Target` (CR 115), `StackEntry` — a spell or ability on the stack — and
`ProposalKind` / `ProposedSpell`, the snapshot of a spell or activated
ability whose total cost is being determined and paid
(CR 601.2f–h / 602.2b), kept so an illegal proposal can be reversed
(CR 734.1).
-/

namespace Mtg.Engine

/-- A spell or ability on the stack (CR 405). Last array element is the top. -/
structure StackEntry where
  objectId : ObjectId
  controller : PlayerId
  targets : Array Target
  /-- Damage assigned to each target of a “divided as you choose” effect
  (CR 601.2d). Parallel to `targets`. -/
  dividedDamage : Array Nat := #[]
  /-- Set once targets (including choosing zero) have been announced
  (CR 603.3d / 601.2c). -/
  targetsAnnounced : Bool := false
  /-- Chosen mode index for a modal spell (CR 700.2). -/
  chosenMode : Option Nat := none
  /-- Further modes chosen with `chosenMode` (“choose one or both”). -/
  extraModes : Array Nat := #[]
  /-- Optional “up to one” slot indices that were skipped while announcing
  (CR 115.1c / 601.2c). -/
  skippedOptionalSlots : Array Nat := #[]
  /-- Delayed trigger payload when this stack entry is a CR 603.7 delayed triggered ability. -/
  delayedTrigger : Option (DelayedTriggerKind × EventCause) := none
  /-- Lexical `stepEnv` propagated from a fired CR 603.7 `DelayedTrigger`. -/
  delayedStepEnv : Array (VarId × StepOutcome) := #[]
  /-- LKI snapshots captured when a trigger fired (e.g. losing player's battlefield permanents). -/
  triggerLkiObjects : Array (ObjectId × EventObject) := #[]
  /-- Trigger or activation parameter / last-known power carried by this stack entry (CR 113.7a / 608.2h). -/
  lastKnownPower : Option Int := none
  /-- Trigger parameter / last-known toughness carried by this stack entry (CR 113.7a / 608.2h). -/
  lastKnownToughness : Option Int := none
  /-- True when this spell was cast for its Overload alternative cost (CR 702.96a). -/
  overloaded : Bool := false
  /-- Specific attachment object ID carried from a `becomesAttached` trigger (`ObjectExpr.triggerAttachment`). -/
  triggerAttachmentId? : Option ObjectId := none
deriving Inhabited, BEq

/-- Whether a proposed payment is for a spell (CR 601), an activated ability (CR 602),
or turning a face-down permanent face up via morph (CR 116.2b / 702.37e). -/
inductive ProposalKind where
  | spell
  | activatedAbility
  | turnFaceUp
  | unlockDoor (rightDoor : Bool)
deriving DecidableEq, Inhabited, BEq

@[inline] def ProposalKind.isUnlockDoor : ProposalKind → Bool
  | .unlockDoor _ => true
  | _ => false

@[inline] def ProposalKind.isSpecialAction : ProposalKind → Bool
  | .turnFaceUp | .unlockDoor _ => true
  | _ => false

/-- Alternative casting cost choice offered during CR 601.2b (distinct from
optional additional costs such as Kicker, CR 118.9a / 702.37a / 702.176a). -/
inductive AlternativeCastChoice where
  | morph
  | impending
  | evoke
  | escape
  | costSpec
  | overload
  | cleave
  | freeColorless
  | webSlinging
  | mayhem
  | bestow
  | warp
  | blitz
  | dash
  | spectacle
  | freerunning
  | surge
  | prowl
  | emerge
  | disturb
  | moreThanMeetsTheEye
  | mutate
deriving DecidableEq, Inhabited, BEq

/-- One legal graveyard permission/cost way to cast a spell from a graveyard when
multiple permissions apply (CR 601.2b / 118.9a / SPG ruling 1998). -/
inductive GyCastOption where
  /-- Cast via a static graveyard play permission (`controlsStaticPlayFromZone`),
  paying the spell's mana cost (or another compatible alternative cost). -/
  | normalStatic
  /-- Cast via an active one-shot graveyard cast permission (e.g. The Tomb of Aclazotz:
  optional entry counter, optional added subtype, consuming `effectId` on completion). -/
  | oneShotStatic (effectId : EffectId) (enterCounter? : Option CounterKind)
      (enterAddSubtype? : Option CardSubtype)
  /-- Cast via Flashback for `cost` (CR 702.34a; exiled on leaving the stack). -/
  | flashback (cost : CostSpec)
  /-- Cast via Harmonize for `cost` (CR 702.180a; optional tap creature to reduce generic mana; exiled on leaving the stack). -/
  | harmonize (cost : CostSpec)
  /-- Cast via Escape for `cost` (CR 702.138a). -/
  | escape (cost : CostSpec)
  /-- Cast via Mayhem for `cost` if discarded this turn (CR 702.187b). -/
  | mayhem (cost : CostSpec)
  /-- Cast via a self-static graveyard play permission with extra additional cost
  (e.g. Alien Symbiosis, Dragon Man, Retrace). -/
  | selfGraveyardExtra (cost : CostSpec)
  /-- Cast via a self-static graveyard play permission with an alternative cost (e.g. Raffine's Guidance). -/
  | selfGraveyardAlt (cost : CostSpec)
  /-- Cast from graveyard via a card's own graveyard static permission (e.g. Timeline Culler:
  "You may cast this card from your graveyard using its warp ability"), paying its
  CR 702.185a warp cost under CR 601.2b. -/
  | warp (cost : CostSpec)
  /-- Cast from graveyard via a card's own graveyard static permission (e.g. Sabin, Master Monk:
  "You may cast this card from your graveyard using its blitz ability"), paying its
  CR 702.152a blitz cost under CR 601.2b. -/
  | blitz (cost : CostSpec)
  /-- Cast from graveyard via a card's own graveyard static permission (e.g. Detective's Phoenix:
  "You may cast this card from your graveyard using its bestow ability"), paying its
  CR 702.103a bestow cost under CR 601.2b. -/
  | bestow (cost : CostSpec)
  /-- Cast transformed from graveyard via Disturb for `cost` (CR 702.146a). -/
  | disturb (cost : CostSpec)
  /-- Cast from graveyard via Jump-start by discarding a card as an additional cost
  (CR 702.133a; exiled instead of going anywhere else when leaving the stack). -/
  | jumpStart
deriving Inhabited, BEq

/-- True for non-alternative-cost static/one-shot graveyard cast permissions (`.normalStatic`
or `.oneShotStatic`). -/
def GyCastOption.isStaticPermission : GyCastOption → Bool
  | .normalStatic | .oneShotStatic .. => true
  | _ => false

/-- One applicable static alternative cost on a spell: a `.thisSpell (.alternativeCost ...)`
ability on the spell itself (`isSelfAlt = true`), a peer battlefield/command `.alternativeFree` /
`.alternativeCost` ability (with optional `onceSourceId?`), or an active player rule such as
`nextSpellPayLifeEqualManaValue` / `nextSpellFree` (CR 118.9a). -/
structure StaticAltCostOption where
  cost : CostSpec
  onceSourceId? : Option ObjectId := none
  isSelfAlt : Bool := false
  deriving Inhabited, BEq

/-- Snapshot of a spell or activated ability whose total cost is being paid
(CR 601.2f–h / 602.2b). Used to reverse an illegal action (CR 734.1). -/
structure ProposedSpell where
  caster : PlayerId
  cost : ManaCost
  spellId : ObjectId
  original : GameObject
  /-- Layer-evaluated LKI snapshot of `original` captured via `Game.snapshot`
  when this proposal began, before cost payment can move the source (CR 602.2b / 113.7a). -/
  originalSnapshot : EventObject := {}
  tapped : Array ObjectId := #[]
  kind : ProposalKind := .spell
  /-- Source permanent of an activated ability; unused for spells. -/
  sourceId : Option ObjectId := none
  tapSource : Bool := false
  /-- Untap the source permanent (`{Q}`) as part of an activation cost (CR 107.6 / 602.5a). -/
  untapSource : Bool := false
  sacrificeSource : Bool := false
  /-- After mana is paid, the player must sacrifice an artifact or creature
  (another, when this is an activated ability). -/
  needsSacrificeOther : Bool := false
  /-- After mana is paid, the player must discard a card as an additional
  cost (e.g. Titania). -/
  needsDiscardCard : Bool := false
  /-- After mana is paid (and any `needsDiscardCard` cost), the player must discard a card
  as the additional cost of casting this spell using its jump-start ability (CR 702.133a). -/
  needsJumpStartDiscard : Bool := false
  /-- Life paid as part of the activation cost (CR 118.3b / 119.4). -/
  payLife : Nat := 0
  /-- Discard the source from hand as part of the activation cost (CR 702.29). -/
  discardSource : Bool := false
  /-- Equipment chosen at CR 601.2b to unattach when an ability's divided damage
  depends on that Equipment's mana value (Captain America, First Avenger). -/
  announcedUnattachId : Option ObjectId := none
  /-- Modes of a modal activated ability, announced at CR 601.2b. -/
  abilityModes : Array Effect := #[]
  /-- Override the announced targeting specification (e.g. Equip Human). -/
  targetSpecOverride : Option TargetSpec := none
  /-- Alternative cast choice chosen during CR 601.2b (Morph, Impending, or static `CostSpec`). -/
  chosenAltCast : Option AlternativeCastChoice := none
  /-- Morph face-down choice has been announced (chosen or declined). -/
  morphAnnounced : Bool := false
  /-- True when this `.turnFaceUp` proposal is paying a CR 702.37b megamorph cost (adds a +1/+1 counter). -/
  isMegamorphTurnUp : Bool := false
  /-- Impending alternative cost has been announced (chosen or declined). -/
  impendingAnnounced : Bool := false
  /-- Static `CostModification.alternativeCost` choice has been announced (chosen or declined). -/
  altCostAnnounced : Bool := false
  /-- Chosen non-mana/mana `CostSpec` alternative cost to pay at CR 601.2h (e.g. Flare of Fortitude). -/
  altCostSpec? : Option CostSpec := none
  /-- Graveyard cast permission choice has been announced when multiple graveyard
  permissions apply (e.g. Escape + Flashback, Escape + static graveyard permission,
  or multiple Escape costs; CR 601.2b / 118.9a). -/
  gyCastAnnounced : Bool := true
  /-- Legal graveyard cast options offered at CR 601.2b while `!gyCastAnnounced`. -/
  gyCastOptions : Array GyCastOption := #[]
  /-- Whether the card had an active `flashbackUntilEot` grant when moved from graveyard
  to stack, so `.flashbackUntilEot spellId` is installed only if Flashback is chosen. -/
  hadFlashbackPerm : Bool := false
  /-- Flashback cost choice has been announced when multiple flashback abilities exist (CR 702.34a). -/
  flashbackCostAnnounced : Bool := false
  /-- Chosen flashback `CostSpec` when casting via flashback (CR 702.34a). -/
  flashbackCostSpec? : Option CostSpec := none
  /-- Whether the card had an active `harmonizeUntilEot` grant when moved from graveyard
  to stack, so `.harmonizeUntilEot spellId` is installed only if Harmonize is chosen. -/
  hadHarmonizePerm : Bool := false
  /-- Harmonize cost choice has been announced when multiple harmonize abilities exist (CR 702.180a). -/
  harmonizeCostAnnounced : Bool := false
  /-- Chosen harmonize `CostSpec` when casting via harmonize (CR 702.180a). -/
  harmonizeCostSpec? : Option CostSpec := none
  /-- Whether the CR 702.180a optional tap-a-creature cost reduction step has completed. -/
  harmonizeTapDone : Bool := false
  /-- Creature tapped to reduce generic mana while casting via Harmonize (CR 702.180a). -/
  harmonizeTapId? : Option ObjectId := none
  /-- Optional extra cost required because this spell was cast at instant speed via a
  conditional-flash rule like Molten Exhale ("as though it had flash if you behold a Dragon"). -/
  flashExtraCost? : Option CostSpec := none
  /-- Optional "sacrifice any number" additional cost has been announced (e.g. Dargo, CR 601.2b). -/
  additionalSacrificeAnnounced : Bool := false
  /-- Permanents chosen to sacrifice as an optional additional cost (paid at CR 601.2h). -/
  additionalSacrificeIds : Array ObjectId := #[]
  /-- Whether an optional behold additional cost has been announced (CR 601.2b, Hulk's Thunderclap). -/
  optionalBeholdAnnounced : Bool := false
  /-- Whether an escalate tap cost has been announced (CR 702.120a, Collective Effort). -/
  escalateAnnounced : Bool := false
  /-- Permanents chosen to tap for Escalate at CR 601.2h. -/
  escalateTapIds : Array ObjectId := #[]
  /-- The proposed spell will be kicked if this is true. -/
  kicked : Bool := false
  /-- Kicker has been announced (paid or declined). -/
  kickerAnnounced : Bool := false
  /-- Next distinct `.kicker` cost index being announced on multi-kicker cards (CR 702.33b, e.g. Wastescape Battlemage). -/
  kickerNextIdx : Nat := 0
  /-- Distinct kicker mana costs announced as paid on this spell (CR 702.33b). -/
  kickedCosts : Array ManaCost := #[]
  /-- Number of times multikicker was announced on this spell (CR 702.33c). -/
  timesKicked : Nat := 0
  /-- True when this spell is being cast as a prototyped spell (CR 702.160 / 719.3). -/
  asPrototyped : Bool := false
  /-- Number of times squad was announced on this spell (CR 702.157a). -/
  timesSquad : Nat := 0
  /-- Squad has been announced (CR 702.157a). -/
  squadAnnounced : Bool := false
  /-- Number of times replicate was announced on this spell (CR 702.56a). -/
  timesReplicate : Nat := 0
  /-- Replicate has been announced (CR 702.56a). -/
  replicateAnnounced : Bool := false
  /-- Number of casualty instances announced & paid on this spell (CR 702.153a). -/
  timesCasualty : Nat := 0
  /-- All casualty instances on this spell have been announced (CR 702.153a). -/
  casualtyAnnounced : Bool := false
  /-- Next casualty instance index being announced (when multiple instances exist). -/
  casualtyPendingIdx : Nat := 0
  /-- Creatures chosen at CR 601.2b to sacrifice for casualty at CR 601.2h. -/
  casualtySacrificeIds : Array ObjectId := #[]
  /-- True when Bargain was announced on this spell (CR 702.166a). -/
  bargained : Bool := false
  /-- Bargain choice has been announced (paid or declined, CR 702.166a). -/
  bargainAnnounced : Bool := false
  /-- Artifact, enchantment, or token chosen at CR 601.2b to sacrifice for bargain at CR 601.2h. -/
  bargainSacrificeId : Option ObjectId := none
  /-- Offering (CR 702.48) choice has been announced (chosen or declined at CR 601.2b). -/
  offeringAnnounced : Bool := false
  /-- True when Offering was announced on this spell (CR 702.48a–b). -/
  offeringPaid : Bool := false
  /-- Matching permanent chosen at CR 601.2b to sacrifice for Offering at CR 601.2h (CR 702.48b). -/
  offeringSacrificeId? : Option ObjectId := none
  /-- Mana cost of the permanent chosen for Offering, reducing total cost at CR 601.2f (CR 702.48b–c). -/
  offeringManaReduction? : Option ManaCost := none
  /-- True when casting this spell at instant speed relied on Offering's flash permission (CR 702.48a). -/
  offeringRequiredForFlash : Bool := false
  /-- Number of conspire instances announced & paid on this spell (CR 702.78a). -/
  timesConspire : Nat := 0
  /-- All conspire instances on this spell have been announced (CR 702.78a). -/
  conspireAnnounced : Bool := false
  /-- Next conspire instance index being announced (when multiple instances exist). -/
  conspirePendingIdx : Nat := 0
  /-- Untapped creatures chosen at CR 601.2b to tap for conspire at CR 601.2h (2 per instance). -/
  conspireTapIds : Array ObjectId := #[]
  /-- Deferred blight N announced at CR 601.2b and paid at CR 601.2h (CR 701.68). -/
  needsBlight : Nat := 0
  /-- Whether an optional blight additional cost has been announced (CR 601.2b). -/
  optionalBlightAnnounced : Bool := false
  /-- Number of distinct objects to behold for deferred `needsBehold` (default 1; e.g. 3 for Kindle the Inner Flame). -/
  needsBeholdCount : Nat := 1
  /-- Whether the deferred `needsBehold` also exiles the beheld card/permanent linked to the spell/permanent (Champion cycle). -/
  needsBeholdExile : Bool := false
  /-- Objects already beheld during a multi-behold cost payment. -/
  needsBeholdChosen : Array ObjectId := #[]
  /-- Deferred "choose a creature type and behold N creatures of that type" count (Celestial Reunion). -/
  needsChooseTypeBehold : Nat := 0
  /-- Whether an optional choose-type-and-behold additional cost has been announced. -/
  optionalChooseTypeBeholdAnnounced : Bool := false
  /-- Opponent chosen for a promised gift, if any. -/
  giftTo : Option PlayerId := none
  /-- Gift has been announced (promised or declined). -/
  giftAnnounced : Bool := false
  /-- The proposed spell will be cast using teamwork if this is true. -/
  teamworkPaid : Bool := false
  /-- Teamwork has been announced (paid or declined). -/
  teamworkAnnounced : Bool := false
  /-- Creatures reserved during cost choice to tap for teamwork at CR 601.2h. -/
  teamworkCreatures : Array ObjectId := #[]
  /-- Required total power locked in when teamwork creatures were chosen (CR 601.2h). -/
  teamworkNeed : Option Nat := none
  /-- Activated ability being paid, for extra costs. -/
  activation : Option ActivatedAbility := none
  /-- The ability's cost is −X loyalty; X is announced before targets and
  the loyalty is paid then (CR 107.3 / 606.4). -/
  loyaltyX : Bool := false
  /-- X is the number of +1/+1 counters removed from the source as part of
  the cost (The Astonishing Ant-Man). -/
  removePlusOneX : Bool := false
  /-- The spell is cast for its sneak cost; this unblocked attacker returns
  to hand as the cost is paid (MSH/TMT sneak). -/
  sneakAttacker : Option ObjectId := none
  /-- Chosen sneak mana cost when casting via sneak (printed or granted, e.g. Ninja Teen). -/
  sneakCost? : Option ManaCost := none
  /-- Whether the sneak cost choice has been announced when multiple sneak costs apply. -/
  sneakCostAnnounced : Bool := true
  /-- Available sneak mana costs when multiple sneak abilities apply (e.g. Ninja Teen). -/
  sneakCostOptions : Array ManaCost := #[]
  /-- The spell is cast for its beam me up cost; this creature returns to its
  owner's hand as the cost is paid (CR 702.196a). -/
  beamMeUpCreature : Option ObjectId := none
  /-- Cast for an alternative cost such as "without paying its mana cost" (CR 118.9a). -/
  alternativeCost : Bool := false
  /-- Cast as part of a resolving spell or ability (CR 608.2g). -/
  resolutionCast : Bool := false
  /-- Whether a resolution cast ignores normal timing restrictions (CR 608.2g);
  `false` when `castAsPartOfResolution` was explicitly passed `ignoreTiming := false`. -/
  resolutionIgnoreTiming : Bool := true
  /-- Whether casting this spell face down via Morph/Disguise is allowed by the
  resolution cast filter (`false` for non-creature-type filters like instant/sorcery/artifact). -/
  allowFaceDown : Bool := true
  /-- Whether a resolution cast filter matched ONLY the face-down 2/2 morph/disguise
  characteristics (not the printed front face), so declining morph to cast face up is illegal. -/
  mustCastFaceDown : Bool := false
  /-- Whether casting this spell converted via More Than Meets the Eye (CR 702.162a) is allowed. -/
  allowConverted : Bool := true
  /-- Whether only the converted back face is legal to cast (e.g. front creature face forbidden
  by a static rule), so declining More Than Meets the Eye to cast the front face is illegal. -/
  mustCastConverted : Bool := false
  /-- Whether More Than Meets the Eye (CR 702.162a) has been announced (chosen or declined). -/
  moreThanMeetsTheEyeAnnounced : Bool := false
  /-- Available More Than Meets the Eye costs when multiple instances apply (CR 702.162a). -/
  moreThanMeetsTheEyeCostOptions : Array CostSpec := #[]
  /-- Pre-debit remaining mana-value budget for a `.multiFreeCopies` cast so
  `becomeCast` debits the finalized stack spell's actual mana value (e.g. `0` for
  a morph/disguise face-down cast or printed + `X` for `{X}` spells). -/
  freeCopiesBudget? : Option Nat := none
  /-- Whether a resolution cast relies exclusively on an existing explicit `PlayPermission`
  rather than granting its own origin-zone cast permission. -/
  resolutionOnlyExplicitPerm : Bool := false
  /-- If cast as a creature spell (CR 702.62a Suspend), it gains haste until the
  caster loses control of the spell or the permanent it becomes. -/
  grantHasteWhileControlled : Bool := false
  /-- Active play permission captured on the pre-move card before `Movement.move`
  expires zone-scoped permissions on leaving its origin zone (CR 601.2a,f). -/
  origPerm : Option PlayPermission := none
  /-- Generic mana chosen for an optional/alternative additional cost at CR 601.2b
  so CR 601.2f cost recomputations apply reductions after increases. -/
  additionalGeneric : Nat := 0
  /-- Deferred behold subtype announced at CR 601.2b and performed at CR 601.2h
  cost payment (e.g. Countersculpt). -/
  needsBehold : Option CardSubtype := none
  /-- Whether an optional collect-evidence additional cost has been announced (CR 601.2b / 701.59). -/
  optionalCollectEvidenceAnnounced : Bool := false
  /-- Deferred collect-evidence minimum mana value announced at CR 601.2b (optional) or computed at
  CR 601.2h (mandatory) and paid during cost payment (CR 701.59). -/
  needsCollectEvidence : Option Nat := none
  /-- Index of the activated ability on `sourceId` when activation was announced
  (CR 602.2a / 602.5b), preserved even if Layer 3/6 abilities change during cost payment. -/
  abilityIdx : Option Nat := none
  /-- Whether this activation's loyalty cost has already been paid (including `+0`,
  CR 602.2b / 606.4). -/
  loyaltyPaid : Bool := false
  /-- Whether this activation's `{Q}` untap-self cost has already been paid (or initiated
  across a CR 616.1 stun replacement pause, distinct from `CostItem.untapObjects` picks on
  the source; CR 107.6 / 701.26b / 122.1d / 601.2h). -/
  untapSourcePaid : Bool := false
  /-- Whether this activation's initial `.crew` or `.zemoBoast` choice has already
  been paid (including `Crew 0`, CR 602.2b / 702.122a / 702.142). -/
  choiceCostPaid : Bool := false
  /-- Upper bound on the resulting spell's mana value (CR 701.57a / 702.85a). -/
  maxCastManaValue? : Option Nat := none
  /-- Whether Assist (CR 702.132a) player selection has been completed for this spell. -/
  assistAnnounced : Bool := false
  /-- Whether the chosen assisting player's CR 702.132a generic-mana payment step has finished. -/
  assistPaymentDone : Bool := false
  /-- Generic mana paid by an assisting player via Assist (CR 702.132). -/
  assistPaidGeneric : Nat := 0
  /-- Assisting player who helped pay for this spell via Assist (CR 702.132). -/
  assistedBy? : Option PlayerId := none
  /-- Overload alternative cost has been announced (chosen or declined, CR 702.96a). -/
  overloadAnnounced : Bool := false
  /-- True when casting this spell for its Overload alternative cost (CR 702.96a). -/
  overloaded : Bool := false
  /-- Cleave alternative cost has been announced (chosen or declined, CR 702.148a). -/
  cleaveAnnounced : Bool := false
  /-- True when casting this spell for its Cleave alternative cost (CR 702.148a). -/
  cleaved : Bool := false
  /-- Whether CR 702.66a Delve graveyard exiling has been completed for this spell. -/
  delveDone : Bool := false
  /-- Number of cards exiled from graveyard via Delve (CR 702.66a). -/
  delveExiled : Nat := 0
  /-- Source permanent of a once-each-turn static alternative cost (e.g. Darksteel Monolith). -/
  altCostSourceId? : Option ObjectId := none
  /-- Static free-colorless alternative cost choice has been announced (Darksteel Monolith). -/
  freeColorlessAnnounced : Bool := false
  /-- Web-slinging alternative cost choice has been announced (CR 702.188a). -/
  webSlingingAnnounced : Bool := false
  /-- Entwine optional additional cost choice has been announced (CR 702.42a). -/
  entwineAnnounced : Bool := false
  /-- True when casting this modal spell with at least one Entwine cost paid (CR 702.42a). -/
  entwined : Bool := false
  /-- Index of the next Entwine instance to prompt during CR 601.2b (each Entwine instance is
  an independent optional additional cost per CR 113.2c / 601.2b / 702.42a). -/
  entwineNextIdx : Nat := 0
  /-- Every Entwine `CostSpec` the caster announced paying for this spell (CR 702.42a / 601.2f).
  Preserved across CR 601.2b–h so cost recalculation and `{X}` announcements sum every chosen cost. -/
  entwineCostSpecs : Array CostSpec := #[]
  /-- Remaining unpaid non-mana Entwine cost items still to execute at CR 601.2h. -/
  entwinePendingCostSpec? : Option CostSpec := none
  /-- Life payment committed by Entwine into `payLife` (preserved if an alternative cost
  replaces base life payment, CR 118.9d / 702.42a). -/
  entwinePayLife : Nat := 0
  /-- Bestow alternative cost choice has been announced (CR 702.103a). -/
  bestowAnnounced : Bool := false
  /-- If `some n`, this spell was cast via a `StaticPlayRule.mayPlayFrom` permission that grants
  "When this permanent is put into a graveyard from the battlefield, exile it and you gain n life" (Serra Paragon). -/
  grantDieExileGainLife? : Option Nat := none
  /-- Optional filter on the mandatory discard additional cost (e.g. Retrace requires discarding a land card). -/
  discardCardPred? : Option ObjectPred := none
  /-- Source permanent of a once-each-turn static graveyard play permission (e.g. Serra Paragon). -/
  staticGyOnceSourceId? : Option ObjectId := none
  /-- If `some ck`, this spell was cast via a static `.mayPlayFrom` permission that causes the
  resulting permanent to enter with a `ck` counter (e.g. Leonardo, Sewer Samurai; Mikey & Don). -/
  staticEnterCounter? : Option CounterKind := none
  /-- If `some sub`, this spell was cast via a graveyard permission that makes the spell and resulting
  permanent `sub` in addition to its other types (e.g. The Tomb of Aclazotz). -/
  staticEnterAddSubtype? : Option CardSubtype := none
  /-- EffectId of a one-shot active `PlayerRule.mayPlayFromGraveyard` permission consumed by casting this spell. -/
  consumedGyRuleEffectId? : Option EffectId := none
  /-- True when the caster explicitly chose `.normalStatic` (non-one-shot static permission,
  e.g. Muldrotha) rather than `.oneShotStatic` (The Tomb of Aclazotz), so face-down / Morph
  re-evaluation preserves the chosen non-one-shot permission. -/
  gyCastChoseNormalStatic : Bool := false
  /-- Chosen `(muldrothaId, cardType)` slot when casting a permanent spell from graveyard via
  a per-permanent-type permission (`Muldrotha, the Gravetide`). -/
  muldrothaSlot? : Option (ObjectId × CardType) := none
  /-- Whether the per-permanent-type graveyard slot choice has been announced (`Muldrotha`). -/
  muldrothaSlotAnnounced : Bool := true
  /-- Available `(muldrothaId, cardType)` slots captured at proposal entry when casting via Muldrotha. -/
  muldrothaCandidates : Array (ObjectId × CardType) := #[]
  /-- Chosen `(slotId)` when casting a spell via a one-per-nonland-card-type permission
  (`Aminatou's Augury`, Gatherer ruling 9024). -/
  augurySlot? : Option ObjectId := none
  /-- Whether the one-per-nonland-card-type slot choice has been announced (`Aminatou's Augury`). -/
  augurySlotAnnounced : Bool := true
  /-- Available `(slotId, cardType)` slots captured at proposal entry when casting via
  a one-per-nonland-card-type permission (`Aminatou's Augury`). -/
  auguryCandidates : Array (ObjectId × CardType) := #[]
  /-- Maximum generic mana in the total cost payable by tapping artifacts/creatures via Waterbend (CR 701.67a). -/
  waterbendGenericCap : Nat := 0
  /-- True when a waterbend cost is part of this spell or ability's total cost (so paying emits `.bent .waterbend`). -/
  waterbendActive : Bool := false
  /-- Artifacts and creatures tapped to help pay the waterbend component (CR 701.67a). -/
  waterbendTapIds : Array ObjectId := #[]
  /-- Whether the CR 701.67a waterbend tapping step has completed for this proposal. -/
  waterbendDone : Bool := false
  /-- Whether an optional waterbend additional cost has been announced (CR 601.2b). -/
  optionalWaterbendAnnounced : Bool := false
  /-- True when the caster announced paying an optional waterbend additional cost. -/
  optionalWaterbendPaid : Bool := false
  /-- True when mana of any type can be spent to cast this spell via a static play permission (Azula, Cunning Usurper). -/
  castAnyTypeMana : Bool := false
  /-- Permanent that granted this activated ability to `sourceId` (e.g. Trusty Boomerang). -/
  grantorId? : Option ObjectId := none
  /-- Opponent explicitly chosen to pick a `TargetSlot.chooser?` target during CR 601.2c (e.g. Diaochan, Artful Beauty). -/
  chosenTargetChooser? : Option PlayerId := none
  /-- Warp alternative cost has been announced (chosen or declined, CR 702.185a). -/
  warpAnnounced : Bool := false
  /-- Chosen Warp `CostSpec` when casting via Warp (CR 702.185a). -/
  warpCost? : Option CostSpec := none
  /-- Available Warp `CostSpec` options when multiple warp abilities apply (e.g. printed + Tannuk). -/
  warpCostOptions : Array CostSpec := #[]
  /-- Available static alternative cost options when multiple static alternatives apply (CR 118.9a / 601.2b). -/
  staticAltCostOptions : Array StaticAltCostOption := #[]
  /-- Blitz alternative cost has been announced (chosen or declined, CR 702.152a). -/
  blitzAnnounced : Bool := false
  /-- Chosen Blitz `CostSpec` when casting via Blitz (CR 702.152a). -/
  blitzCost? : Option CostSpec := none
  /-- Available Blitz `CostSpec` options when multiple blitz abilities apply. -/
  blitzCostOptions : Array CostSpec := #[]
  /-- Dash alternative cost has been announced (chosen or declined, CR 702.109a). -/
  dashAnnounced : Bool := false
  /-- Available Dash `CostSpec` options when multiple dash abilities apply (CR 702.109a / 601.2b). -/
  dashCostOptions : Array CostSpec := #[]
  /-- Spectacle alternative cost has been announced (chosen or declined, CR 702.137a). -/
  spectacleAnnounced : Bool := false
  /-- Available Spectacle `CostSpec` options when multiple spectacle abilities apply (CR 702.137a / 601.2b). -/
  spectacleCostOptions : Array CostSpec := #[]
  /-- Freerunning alternative cost has been announced (chosen or declined, CR 702.173a). -/
  freerunningAnnounced : Bool := false
  /-- Available Freerunning `CostSpec` options when multiple freerunning abilities apply (CR 702.173a / 601.2b). -/
  freerunningCostOptions : Array CostSpec := #[]
  /-- Surge alternative cost has been announced (chosen or declined, CR 702.117a). -/
  surgeAnnounced : Bool := false
  /-- Available Surge `CostSpec` options when multiple surge abilities apply (CR 702.117a / 601.2b). -/
  surgeCostOptions : Array CostSpec := #[]
  /-- Prowl alternative cost has been announced (chosen or declined, CR 702.76a). -/
  prowlAnnounced : Bool := false
  /-- Available Prowl `CostSpec` options when multiple prowl abilities apply (CR 702.76a / 601.2b). -/
  prowlCostOptions : Array CostSpec := #[]
  /-- Next symbol index in `cost.symbols` to inspect for colored-mana life substitution (e.g. K'rrik, Son of Yawgmoth). -/
  lifeSubCursor : Nat := 0
  /-- If this cast becomes a creature entering the battlefield, grant haste and an end-step sacrifice trigger (Strago and Relm). -/
  grantCreatureHasteAndEndStepSacrifice : Bool := false
  /-- If this cast becomes a permanent entering the battlefield, it enters tapped (Edgar, Master Machinist). -/
  permEntersTapped : Bool := false
  /-- If this cast is a creature spell via a static `.mayPlayFrom ... (grantHaste := true)` permission,
  it gains haste until end of turn (Thundermane Dragon). -/
  staticGrantHaste : Bool := false
  /-- Objects chosen to pay a `CostItem.chooseObject` additional cost (e.g. Close Encounter). -/
  chosenCostObjects : Array ObjectId := #[]
  /-- Whether a `CostItem.chooseObject` cost item has completed during cost payment. -/
  chooseObjectCostDone : Bool := false
  /-- Emerge alternative cost has been announced (chosen or declined, CR 702.119a–b). -/
  emergeAnnounced : Bool := false
  /-- Chosen Emerge `(cost, fromQuality?)` option when casting via Emerge (CR 702.119a–b). -/
  emergeCost? : Option EmergeOption := none
  /-- Available Emerge `(cost, fromQuality?)` options when multiple emerge abilities apply (CR 702.119a–b / 601.2b). -/
  emergeCostOptions : Array EmergeOption := #[]
  /-- Permanent chosen at CR 601.2b to sacrifice for Emerge at CR 601.2h (reduces generic mana by its mana value, CR 702.119c). -/
  emergeSacrificeId? : Option ObjectId := none
  /-- Chosen Disturb `CostSpec` when casting transformed from graveyard (CR 702.146a). -/
  disturbCost? : Option CostSpec := none
  /-- True when casting this spell transformed via Disturb (CR 702.146a). -/
  castingDisturb : Bool := false
  /-- Splice card selection has been announced (CR 702.47a / 601.2b). -/
  spliceAnnounced : Bool := false
  /-- Cards in hand revealed to splice onto this spell (CR 702.47a). -/
  splicedCardIds : Array ObjectId := #[]
  /-- Splice additional `CostSpec`s accumulated from `splicedCardIds` (CR 702.47a / 601.2f). -/
  splicedCostSpecs : Array CostSpec := #[]
  /-- Cards chosen in hand to discard for a non-mana Escalate cost (CR 702.120a, Collective Brutality). -/
  escalateDiscardIds : Array ObjectId := #[]
  /-- Every repeated Escalate `CostSpec` locked in after modes are chosen (`extra = chosenModes - 1`
  copies of every Escalate instance, preserving multiplicity per CR 113.2c / 702.120a / 601.2f). -/
  escalateCostSpecs : Array CostSpec := #[]
  /-- Remaining unpaid non-mana Escalate cost items still to execute at CR 601.2h. -/
  escalatePendingCostSpec? : Option CostSpec := none
  /-- Life payment committed by Escalate into `payLife` (preserved if an alternative cost
  replaces base life payment, CR 118.9d / 702.120a). -/
  escalatePayLife : Nat := 0
  /-- True when casting this spell for a Madness alternative cost (CR 702.35a). -/
  madnessCast : Bool := false
  /-- True when the current `.chooseX` prompt was opened from the late post-additional/alternative-cost
  proposal check (rank 4, e.g. `Kicker {X}` or in-window `Warp {X}`), so `announceX` resumes at
  `.afterAdditionalCost` instead of `.afterX` (CR 601.2b / 107.3a). -/
  lateChooseX : Bool := false
  /-- Number of offspring instances announced & paid on this spell (CR 702.175a–b). -/
  timesOffspring : Nat := 0
  /-- All offspring instances on this spell have been announced (CR 702.175a–b). -/
  offspringAnnounced : Bool := false
  /-- Next offspring instance index being announced (when multiple instances exist, CR 702.175b). -/
  offspringPendingIdx : Nat := 0
  /-- Additional `CostSpec`s paid for announced offspring instances (CR 702.175a / 601.2f). -/
  offspringPaidSpecs : Array CostSpec := #[]
  /-- Colored/general mana announced for a choice additional cost (e.g. Feed the Cycle `{B}`). -/
  additionalChoiceMana : ManaCost := ManaCost.empty
  /-- Deferred forage additional cost announced at CR 601.2b and paid at CR 601.2h (e.g. Feed the Cycle). -/
  needsForage : Bool := false
  /-- Predicate for the chosen additional-cost sacrifice branch (e.g. Lethal Throwdown's
  `"sacrifice a modified creature"`, Demand Answers' `"sacrifice an artifact"`, CR 601.2b,h). -/
  sacrificeOtherPred? : Option ObjectPred := none
  /-- Deferred non-mana additional-cost branch announced at CR 601.2b and paid at CR 601.2h
  (e.g. exile, reveal, choose-object branches such as Soaring Stoneglider, Thunderherd Migration,
  and Monstrous Emergence). -/
  additionalChoiceCostSpec? : Option CostSpec := none
  /-- All Buyback instances on this spell have been announced (CR 702.27a / 113.2c). -/
  buybackAnnounced : Bool := false
  /-- True when at least one Buyback optional additional cost was announced (CR 702.27a). -/
  buybackPaid : Bool := false
  /-- Next Buyback instance index being announced (CR 702.27a / 113.2c). -/
  buybackNextIdx : Nat := 0
  /-- Every Buyback `CostSpec` announced for this spell (preserving multiplicity per CR 113.2c / 702.27a). -/
  buybackCostSpecs : Array CostSpec := #[]
  /-- Remaining unpaid non-mana Buyback cost items still to execute at CR 601.2h. -/
  buybackPendingCostSpec? : Option CostSpec := none
  /-- Life payment committed by Buyback into `payLife` (preserved if an alternative cost
  replaces base life payment, CR 118.9d / 702.27a). -/
  buybackPayLife : Nat := 0
  /-- CR 702.140a Mutate: alternative mutate cost choice has been announced (chosen or declined). -/
  mutateAnnounced : Bool := false
  /-- CR 702.140a Mutate: chosen mutate cost when casting for mutate. -/
  mutateCost? : Option CostSpec := none
  /-- CR 702.140a Mutate: available mutate costs when multiple mutate instances exist. -/
  mutateCostOptions : Array CostSpec := #[]
deriving Inhabited, BEq

namespace ProposedSpell

/-- Total life payment already committed by Entwine, Escalate, and Buyback additional costs
(preserved when an alternative cost replaces base life payment, CR 118.9d / 702.42a / 702.120a / 702.27a). -/
@[inline] def additionalPayLife (prop : ProposedSpell) : Nat :=
  prop.entwinePayLife + prop.escalatePayLife + prop.buybackPayLife

/-- True when an already-announced additional cost on `prop` (mandatory additional costs,
announced Entwine costs, announced Escalate costs, or announced Buyback costs) contains `{X}` AND the spell's printed
mana cost has no `{X}`, so an alternative cost without `{X}` keeps the CR 107.3a announced
value of `X` rather than forcing `X = 0` under CR 107.3b.
When `rawFace.manaCost.containsX` is true, CR 107.3b forces `X = 0` whenever neither the printed
mana cost nor an alternative cost containing `{X}` is paid (with no additional-cost exception). -/
def additionalCostPreservesX (prop : ProposedSpell) (rawFace : CardDef) : Bool :=
  !rawFace.manaCost.containsX &&
    (rawFace.additionalCosts.any (fun ac => !ac.optional && ac.cost.containsX) ||
      prop.entwineCostSpecs.any CostSpec.containsX ||
      prop.escalateCostSpecs.any CostSpec.containsX ||
      prop.buybackCostSpecs.any CostSpec.containsX)

/-- True when the alternative cost currently active on `prop` includes `{X}` (CR 107.3b). -/
def activeAltCostHasX (prop : ProposedSpell) (kwFace : CardDef) : Bool :=
  prop.altCostSpec?.any CostSpec.containsX ||
    prop.flashbackCostSpec?.any CostSpec.containsX ||
    prop.harmonizeCostSpec?.any CostSpec.containsX ||
    prop.emergeCost?.any (fun o => o.cost.containsX) ||
    prop.warpCost?.any CostSpec.containsX ||
    prop.blitzCost?.any CostSpec.containsX ||
    prop.disturbCost?.any CostSpec.containsX ||
    prop.mutateCost?.any CostSpec.containsX ||
    prop.sneakCost?.any ManaCost.containsX ||
    (prop.beamMeUpCreature.isSome &&
      kwFace.keywords.any (fun | .beamMeUp cs => cs.containsX | _ => false)) ||
    (prop.madnessCast &&
      kwFace.keywords.any (fun | .madness cs => cs.containsX | _ => false)) ||
    (prop.chosenAltCast == some .impending &&
      kwFace.impending.any (fun (_, mc) => mc.containsX)) ||
    prop.origPerm.any (fun pm =>
      pm.foretellCost?.any CostSpec.containsX || pm.altCost?.any CostSpec.containsX)

/-- CR 107.3b: True when a spell's printed mana cost contains `{X}` and it is being cast
while paying neither its mana cost nor an alternative cost that includes `{X}`, so the only
legal choice for `X` is `0` (with no additional-cost exception). -/
def forcesZeroX (prop : ProposedSpell) (rawFace kwFace : CardDef) : Bool :=
  prop.kind == .spell && rawFace.manaCost.containsX && prop.alternativeCost &&
    !prop.activeAltCostHasX kwFace

end ProposedSpell

/-- Exact instance identity for an Offspring ability (CR 702.175b).
Distinguishes printed occurrences, own continuous static abilities, CR 400.7b static
spell-keyword grants (by source permanent and per-source index), peer continuous static
grants, and CR 400.7a active layered / one-shot next-spell grants (by effect ID and index),
so distinct Offspring instances never share payments even when their costs are identical. -/
inductive OffspringOrigin where
  /-- The `idx`-th printed `.offspring` keyword on the object's base face. -/
  | printed (idx : Nat)
  /-- The `kwIdx`-th `.offspring` keyword from the object's own `abIdx`-th continuous static ability. -/
  | selfStatic (abIdx : Nat) (kwIdx : Nat)
  /-- The `idx`-th `.offspring` keyword granted by `srcId`'s `StaticPlayRule.grantKeywordToSpells` (CR 400.7b). -/
  | staticSpellGrant (srcId : ObjectId) (idx : Nat)
  /-- The `kwIdx`-th `.offspring` keyword granted by `srcId`'s `abIdx`-th continuous static ability. -/
  | staticContinuousGrant (srcId : ObjectId) (abIdx : Nat) (kwIdx : Nat)
  /-- The `idx`-th `.offspring` keyword granted by active effect `eid` (layered or next-spell, CR 400.7a). -/
  | effectGrant (eid : EffectId) (idx : Nat)
deriving DecidableEq, Inhabited, BEq

end Mtg.Engine
