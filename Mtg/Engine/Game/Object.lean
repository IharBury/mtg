import Mtg.Engine.Game.Status

/-!
# Game objects (CR 109)

`PlayPermission` (playing cards from exile, CR 701.18 / 716.3d),
`GameObject` — an object in the game with printed characteristics, status,
and stack metadata — `CreatureCombatAssignment` (CR 510.1),
current-characteristic helpers, and `WaitingTrigger` snapshots of
triggered abilities waiting to go on the stack (CR 603.3).
-/

namespace Mtg.Engine

/-- Sentinel `ObjectId` used only for source-less waiting triggers (such as
delayed triggers created by game rules or player actions without a source
object) outside the object allocation range (CR 603.7). -/
def noSourceSentinelId : ObjectId := ⟨1000000000⟩

/-- A single player's recorded choice during a voting event (CR 701.38): either a
named choice label (e.g. `"fellowship"` / `"aid"`), a player (`Círdan`), or a
permanent/object (`Trap the Trespassers`, `Council's Judgment`). -/
inductive VoteChoice where
  | label (name : String)
  | player (id : PlayerId)
  | object (id : ObjectId)
deriving DecidableEq, Inhabited, BEq

/-- Post-replacement outcome summary of a single bound instruction step
(CR 608.2c / 614.6). Stored in `ContinuationFrame.stepEnv` and `DelayedTrigger.stepEnv`
and queried by `EvalExpr` via `VarId` bindings. -/
structure StepOutcome where
  objects : Array ObjectId := #[]
  players : Array PlayerId := #[]
  /-- Number of objects/permanents moved or affected in this step (CR 713.8e: 1 for a melded permanent). -/
  movedCount : Nat := 0
  /-- Number of physical cards that changed zones in this step (`some 0` when only tokens/copies
  moved; `some 2` for a split melded permanent per CR 713.8e; `none` when an override does not
  specify a card count so merging preserves the summarized count). -/
  movedCardsCount? : Option Nat := none
  /-- Count of cards revealed in this step (e.g. Audacious Reshapers). -/
  revealedCount : Nat := 0
  createdCount : Nat := 0
  damageDealt : Nat := 0
  excessDamage : Nat := 0
  lifeChanged : Int := 0
  countersChanged : Int := 0
  sumPower : Int := 0
  chosenNumber : Int := 0
  dieResult : Nat := 0
  chosenSubtype? : Option CardSubtype := none
  chosenCardType? : Option CardType := none
  chosenColor? : Option Color := none
  chosenName? : Option String := none
  chosenParity? : Option Bool := none
  chosenKeywords : Array KeywordAbility := #[]
  succeeded : Bool := false
  /-- Maximum number of objects moved by any single player in this step (Windfall). -/
  maxMovedPerPlayer : Nat := 0
  /-- Count of odd / even die results rolled in this step (Clown Car). -/
  oddCount : Nat := 0
  evenCount : Nat := 0
  /-- Count of heads results from coin flips in this step (Ral Zarek, Guest Lecturer). -/
  headsCount : Nat := 0
  /-- Secondary player group captured by a step (e.g. Wheel of Misfortune non-lowest bidders). -/
  secondaryPlayers : Array PlayerId := #[]
  /-- True when the controller won a CR 701.30 clash during this step (`Hoarder's Greed`). -/
  clashWon : Bool := false
  /-- Net life lost by the resolving effect's controller in this step (e.g. Mister Negative life-total exchange). -/
  controllerLifeLost : Int := 0
  /-- Count of 6s rolled in this die-roll step (Luck Bobblehead). -/
  rolledSixCount : Nat := 0
  /-- Count of revealed cards sharing a mana value with another revealed card in this step (Vault 21: House Gambit). -/
  matchingManaValueCount : Nat := 0
  /-- Count of physical cards moved from a hand in this step (Deadly Cover-Up). -/
  movedFromHandCount : Nat := 0
  /-- Count of physical cards put into a graveyard in this step (Intrude on the Mind). -/
  movedToGraveyardCount : Nat := 0
  /-- Count of cards put on top of library during a surveil/scry step (Starving Revenant). -/
  putOnTopCount : Nat := 0
  /-- Count of votes for option A / option B in a `PlayerOp.secretVoteCount` step (Truth or Consequences). -/
  optACount : Nat := 0
  optBCount : Nat := 0
  /-- Creature types chosen across all players in a step (`PlayerOp.eachPlayerChoosesCreatureType`, Harsh Mercy). -/
  chosenSubtypes : Array CardSubtype := #[]
  /-- Land (`some true`) vs nonland (`some false`) choice made in this step (Abundant Harvest). -/
  chosenLandOrNonland? : Option Bool := none
  /-- Direction chosen in this step (`some false` = left, `some true` = right; Teyo, Geometric Tactician). -/
  chosenDirectionRight? : Option Bool := none
deriving Inhabited, BEq

/-- One card merged underneath the top component of a mutated permanent (CR 702.140 / 731). -/
structure MergedComponent where
  card : CardDef
  owner : PlayerId
  isToken : Bool := false
  isCommander : Bool := false
  /-- Whether this merged component is currently face down (CR 708.9 / 731.2e–f). -/
  faceDown : Bool := false
deriving Inhabited, BEq

/-- A target chosen while casting a spell or putting an ability on the stack
(CR 115). -/
inductive Target where
  | player (id : PlayerId)
  | permanent (id : ObjectId)
  /-- A card in a graveyard or a spell on the stack (CR 404 / 115.1). -/
  | card (id : ObjectId)
deriving DecidableEq, Hashable, Inhabited, BEq

/-- Permission to play a card from exile (CR 701.18 / 716.3d).
Duration (`untilEndOfTurn`, `untilEndOfNextTurnOf`, or `whileInZone`) is stored
on the enclosing `ContinuousEffectSpec.permission`. -/
structure PlayPermission where
  /-- The player who may play the card. -/
  player : PlayerId
  /-- CR 716.3d permission from resolving an Adventure: lasts while the card
  remains exiled, and the card cannot be recast as an Adventure this way. -/
  fromAdventure : Bool := false
  /-- Permission lasts while the card remains exiled (e.g. Shadow of the Enemy). -/
  whileExiled : Bool := false
  /-- Mana of any type can be spent to cast this card (CR 118.14). -/
  anyMana : Bool := false
  /-- The card may be cast without paying its mana cost. -/
  withoutManaCost : Bool := false
  /-- You may play this only while you control a permanent of this subtype
  (Flameshape). Checked as you begin to cast, not as the spell resolves. -/
  requireSubtype : Option CardSubtype := none
  /-- General condition required to play or cast this card under this permission
  (paired with the originating source object ID, if any). -/
  requireCondition? : Option (Condition × Option ObjectId) := none
  /-- Timing restrictions based on card type are ignored (cast-as-it-resolves
  effects such as Glamdring, Gríma, and Gandalf). -/
  ignoreTiming : Bool := false
  /-- The card is exiled face down (Flameshape, Riddles in the Dark). -/
  faceDown : Bool := false
  /-- Casting this exiled copy unprepares `prepareSource`. -/
  prepareSource : Option ObjectId := none
  /-- Cast by paying life equal to mana value instead of the mana cost. -/
  payLifeEqualManaValue : Bool := false
  /-- Whether playing a land is permitted (CR 305.9: "You may play" allows lands,
  "You may cast" sets this to `false`). -/
  landsAllowed : Bool := true
  /-- Whether playing a land is explicitly allowed even when `withoutManaCost` is set
  (e.g. "you may play cards exiled this way without paying their mana costs", Sifa Grent). -/
  allowLandsWithoutManaCost : Bool := false
  /-- Additional generic mana required when casting this exiled card (CR 601.2f). -/
  extraGenericCost : Nat := 0
  /-- If a spell cast via this permission would be put into a graveyard, put it on the bottom of its
  owner's library instead (Quintorius, Loremaster). -/
  bottomOfLibraryOnGraveyard : Bool := false
  /-- Extra cost required in addition to other costs when casting via this permission (e.g. Dawnhand Dissident). -/
  extraCost? : Option CostSpec := none
  /-- Source permanent ID enforcing a once-each-turn cap on this permission (e.g. Maralen, Fae Ascendant). -/
  onceSourceId? : Option ObjectId := none
  /-- CR 702.143a: Foretell alternative cost when casting this face-down foretold card from exile on a later turn. -/
  foretellCost? : Option CostSpec := none
  /-- Cast from exile by waterbending `{X}`, where `X` is the card's mana value (Hama, the Bloodbender). -/
  waterbendManaValue : Bool := false
  /-- Restrict this play permission to the beneficiary's own turn (Hama, the Bloodbender). -/
  duringYourTurnOnly : Bool := false
  /-- May cast the card as though it had flash (Azula, Cunning Usurper). -/
  asFlash : Bool := false
  /-- Explicit alternative cost replacing the spell's mana cost (e.g. Airbend `{2}`, CR 701.65a). -/
  altCost? : Option CostSpec := none
  /-- Lands played via this permission enter tapped (e.g. Lightstall Inquisitor). -/
  landEntersTapped : Bool := false
  /-- Permission becomes usable only on turns strictly after this turn number (CR 702.185a Warp). -/
  afterTurn : Option Nat := none
  /-- CR 702.185a permission granted by a resolving Warp delayed trigger. -/
  fromWarp : Bool := false
  /-- CR 702.170d: This permission may only be used any time the player could cast a sorcery
  (even if the card is an instant or has flash, e.g. a plotted card). -/
  sorcerySpeedOnly : Bool := false
  /-- Optional inclusive mana-value cap (`mv ≤ cap`) enforced per cast face
  (CR 601.2 / 709.3 / 712.8 / 715.3 / 721.3, e.g. `GrantPlayPermSpec.maxTotalManaValue?`). -/
  maxManaValue? : Option Nat := none
  /-- Triple Triad: optional mana-value cap (`mv < cap`, strictly less than the controller's own exiled card). -/
  maxManaValueExclusive? : Option Nat := none
  /-- Only the Adventure face may be cast via this permission (Hildibrand Manderville). -/
  asAdventureOnly : Bool := false
  /-- Generic mana cost reduction when casting a spell via this permission (Urianger Augurelt). -/
  reduceGenericCost : Nat := 0
  /-- If a creature spell cast via this permission enters the battlefield, it gains haste and
  "At the beginning of the next end step, sacrifice it" (Strago and Relm). -/
  grantCreatureHasteAndEndStepSacrifice : Bool := false
  /-- Permanents cast via this permission enter tapped (Edgar, Master Machinist). -/
  entersTapped : Bool := false
  /-- Permission grants playing or casting this card from a graveyard (e.g. Locke, Treasure Hunter;
  Hildibrand Manderville). Exile-only permissions leave this `false` so they never authorize
  graveyard casts (PR #726 Comment 4). -/
  fromGraveyard : Bool := false
  /-- Optional card predicate restricting which spells may be cast via this permission (e.g. Arvinox permanent spells). -/
  filter? : Option ObjectPred := none
  /-- Optional predicate for spells cast via this permission that may optionally be cast without paying their mana cost (Nahiri, Forged in Fury). -/
  optionalFreeCastFilter? : Option ObjectPred := none
  /-- Shared resolution group ID when at most one spell per nonland card type may be cast across the group (Aminatou's Augury). -/
  onePerNonlandCardTypeGroup? : Option Nat := none
  /-- Beneficiary may look at this face-down exiled card (CR 406.3, e.g. Arvinox, the Mind Flail). -/
  mayLookAt : Bool := false
  /-- When > 0, playing or casting this card via this permission triggers `dealDamageSourceId?`
  to deal this much damage to each player (*Fires of Mount Doom*, LTR ruling 12908). -/
  dealDamageToEachPlayerOnPlay : Nat := 0
  /-- Source permanent ID for `dealDamageToEachPlayerOnPlay`. -/
  dealDamageSourceId? : Option ObjectId := none
  /-- When a land is played or spell is cast via this permission, queue a trigger for the card's owner to draw a card (Apple of Eden, Isu Relic). -/
  ownerDrawsOnPlay : Bool := false
  /-- If `some ck`, a permanent spell cast via this permission enters with a `ck` counter on it (e.g. Intrepid Paleontologist finality counter). -/
  enterCounter? : Option CounterKind := none
  /-- When true alongside `onceSourceId?`, track the once-per-turn cap per `(player, sourceId)`
  rather than globally per `sourceId` (CR 810 shared team turns, e.g. Ian Malcolm, Chaotician). -/
  oncePerPlayer : Bool := false
  /-- Keywords granted to spells cast via this permission (CR 601.2f / 702.41a,
  e.g. Chiss-Goria, Forge Tyrant granting affinity for artifacts). -/
  grantKeywords : Array KeywordAbility := #[]
deriving Inhabited, BEq

/-- Frozen Layer-6 ability-retention and evaluated ability/count snapshot carried
on transient `isLkiSnapshot` `GameObject`s (CR 113.7a / 608.2h / 613.1f). -/
structure LkiLayer6 where
  retainsPrintedAbilities : Bool := true
  prowessCount : Nat := 0
  ironFistTapGrants : Nat := 0
  wardCosts : Array CostSpec := #[]
  activatedAbilities : Array ActivatedAbility := #[]
  ringBearer : Bool := false
  attackingAlone : Bool := false
  attacking : Bool := false
  goaded : Bool := false
deriving Inhabited, BEq

/-- An object currently in the game (CR 109). -/
structure GameObject where
  id : ObjectId
  printed : CardDef
  owner : PlayerId
  controller : Option PlayerId := none
  /-- Player under whose control this object entered the battlefield
  (CR 110.2). Used when a control-changing effect ends (CR 800.4a / 800.4c). -/
  defaultController : Option PlayerId := none
  zone : Zone
  status : Status := {}
  timestamp : Nat := 0
  /-- Present when this object is an activated ability on the stack (CR 602.2a). -/
  abilityEffect : Option Effect := none
  /-- Present when this object is a triggered ability on the stack (CR 603.3). -/
  triggeredAbility : Option TriggeredAbility := none
  /-- True when this stack ability is a CR 603.12 reflexive triggered ability
  (whose payload lives in `abilityEffect` and skips intervening-if recheck). -/
  isReflexive : Bool := false
  /-- True when this activated ability on the stack explicitly says it can't be
  copied (e.g. Gogo, Master of Mimicry, CR 101.2). -/
  abilityCantBeCopied : Bool := false
  /-- Source of an activated or triggered ability on the stack (CR 113.7). -/
  sourceId : Option ObjectId := none
  /-- Permanent that granted this activated or triggered ability to `sourceId`
  (e.g. Trusty Boomerang: `ObjectExpr.grantor`). -/
  grantorId? : Option ObjectId := none
  /-- Object this Aura or Equipment is attached to (CR 303.4 / 301.5). -/
  attachedTo : Option ObjectId := none
  /-- Player this Aura is attached to (CR 303.4d, e.g. Selenia's Curse). -/
  attachedToPlayer : Option PlayerId := none
  /-- Normal characteristics of an adventurer card, set while the spell is on
  the stack as an Adventure (CR 716.3b). -/
  adventurerCard : Option CardDef := none
  /-- Normal characteristics of a prototype card, set while the spell/permanent is on
  the stack or battlefield as a prototyped object (CR 719.3b–c). Restored on leaving. -/
  unprototypedCard : Option CardDef := none
  /-- Cards this permanent exiled that return when it leaves (CR 610.3). -/
  linkedExile : Array ObjectId := #[]
  /-- Zone a linked-exiled card returns to when the source leaves
  (Cloak and Dagger; MSH 234). `none` means the battlefield. -/
  returnToZone : Option Zone := none
  /-- Cards this permanent exiled that a leave trigger may return (Fiend
  Hunter). Unlike `linkedExile`, these do not return automatically. -/
  leaveTriggerExile : Array ObjectId := #[]
  /-- Objects linked to this permanent by a CR 607 linked ability (e.g.
  The Best of Both Worlds assimilated permanents). -/
  linkedObjects : Array ObjectId := #[]
  /-- For a triggered ability on the stack: the object whose event caused it,
  that object's controller, and its power as the ability triggered. -/
  triggerCauseId : Option ObjectId := none
  triggerCauseController : Option PlayerId := none
  triggerCausePower : Option Int := none
  /-- The causing object's status (its counters) as it last existed. -/
  triggerCauseStatus : Option Status := none
  /-- Counters put in the triggering event (Captain Marvel, Apex Avenger). -/
  triggerCauseCounters : CounterBag := #[]
  /-- All causing object IDs when a batch-level trigger tracks multiple causing
  objects (e.g. Tamiyo, Upriser Crowned's combat-damage stun trigger). -/
  triggerCauseIds : Array ObjectId := #[]
  /-- Specific attachment object ID from a `becomesAttached` trigger (`ObjectExpr.triggerAttachment`, Eriette). -/
  triggerCauseAttachmentId? : Option ObjectId := none
  /-- All causing/damaged players for a batch-level trigger (e.g. Malcolm, Breeches). -/
  triggerCausePlayers : Array PlayerId := #[]
  /-- Votes recorded in the triggering `PlayerEvent.finishedVoting` event (Erestor, Model of Unity). -/
  triggerCauseVotes : Array (PlayerId × VoteChoice) := #[]
  /-- The permanent that exiled this card, for permissions tied to it (Null
  Summoner). -/
  exiledBy : Option ObjectId := none
  /-- The battlefield creature this exiled card is encoded on via Cipher (CR 702.99a). -/
  encodedOn? : Option ObjectId := none
  /-- Play-from-exile permissions that were active on this card as it departed
  exile (e.g. moving onto the stack to be cast, CR 601.2 / 701.18). -/
  exilePlayPermissions : Option (Array PlayPermission) := none
  /-- This object is a copy (CR 707 / 707.10). Copies of spells are not cast. -/
  isCopy : Bool := false
  /-- Optional enter-the-battlefield modifiers carried by a permanent spell copy on the stack
  (CR 707.10f, e.g. Choreographed Sparks granting haste and an end-step sacrifice trigger). -/
  spellCopyEnterMods? : Option EnterMods := none
  /-- This object is a commander (CR 903.3). Persists across zone changes. -/
  isCommander : Bool := false
  /-- Value chosen for `{X}` while this spell is on the stack (CR 107.3a).
  Off the stack, `{X}` is 0. -/
  chosenX : Option Nat := none
  /-- Greatest power among creatures the caster controlled as this spell was cast (Lifestream's Blessing, CR 601.2). -/
  castTimeMaxPower : Option Int := none
  /-- Subtypes among permanents the caster controlled as this spell was cast (Steer Clear, CR 601.2). -/
  castTimeControlledSubtypes : Array CardSubtype := #[]
  /-- Transient marker set only on synthetic `GameObject`s reconstructed from an
  `EventObject` snapshot (`damageSourceObjectFromLki` / `lkiEventObjectAsGameObject`)
  so Layer 1–7 evaluators return the frozen snapshot characteristics without
  re-applying post-departure continuous effects or counter deltas (CR 113.7a / 608.2h). -/
  isLkiSnapshot : Bool := false
  /-- Frozen Layer-6 ability-retention and evaluated ability/count snapshot on
  `isLkiSnapshot` objects (CR 113.7a / 613.1f). -/
  lkiLayer6 : Option LkiLayer6 := none
  /-- Index in `Game.events` when this object entered its current zone or was
  created/materialized (CR 613.7d), enabling $O(1)$ `objectEntryTimestamp`. -/
  entryEventIdx : Option Nat := none
  /-- `(hostId, eventIdx)` when this permanent most recently became attached to
  `hostId` (CR 613.7e), enabling $O(1)$ `attachmentTimestamp`. -/
  attachedEventIdx : Option (ObjectId × Nat) := none
  /-- Latest `Game.events` index per `CounterKind` currently present on this
  object (count > 0, CR 613.7c), enabling $O(1)$ `counterTimestamp`. -/
  counterEventIdx : Array (CounterKind × Nat) := #[]
  /-- Number of times this permanent has transformed since entering the battlefield
  (CR 701.27g: prevents an activated or triggered ability of a permanent from
  transforming it if it has already transformed since the ability was put onto
  the stack — or since a delayed triggered ability was created). -/
  transformCount : Nat := 0
  /-- For a triggered or activated ability on the stack: the `transformCount` of its
  source permanent at stack-entry time (or at creation time for a delayed triggered
  ability) for CR 701.27g. -/
  sourceTransformCount? : Option Nat := none
  /-- CR 701.42 / 713: When this permanent is a melded permanent on the battlefield,
  the two physical front-face cards that combined to form it (split back when leaving per CR 713.8). -/
  meldCards : Option (CardDef × CardDef) := none
  /-- CR 702.47a Splice: additional spell effects spliced onto this stack spell. -/
  splicedEffects : Array Effect := #[]
  /-- CR 702.146a Disturb: true while this spell/permanent was cast transformed via disturb. -/
  disturbedCast : Bool := false
  /-- CR 702.140 / 731 Mutate: cards merged underneath the top component of this permanent. -/
  mergedUnder : Array MergedComponent := #[]
deriving Inhabited, BEq

/-- How one attacking or blocking creature assigns its combat damage (CR 510.1). -/
structure CreatureCombatAssignment where
  source : ObjectId
  /-- Damage assigned to creatures blocking it (CR 510.1c) or that it is
  blocking (CR 510.1d). -/
  toCreatures : Array (ObjectId × Int) := #[]
  /-- Remaining damage assigned to the defending player (unblocked or trample). -/
  toPlayer : Int := 0
deriving Inhabited, BEq

namespace GameObject

/-- Build initial `counterEventIdx` entries for every nonzero counter kind in `bag`. -/
def initCounterEventIdx (bag : CounterBag) (evIdx : Nat) : Array (CounterKind × Nat) :=
  bag.foldl (fun acc (k, n) =>
    if n > 0 then
      match h : acc.findIdx? (·.1 == k) with
      | some i => acc.set i (k, evIdx) (Array.findIdx?_eq_some_iff_getElem.mp h).1
      | none => acc.push (k, evIdx)
    else acc) #[]

/-- Upsert `(k, evIdx)` into `o.counterEventIdx` (CR 613.7c). -/
def setCounterEventIdx (o : GameObject) (k : CounterKind) (evIdx : Nat) : GameObject :=
  match h : o.counterEventIdx.findIdx? (·.1 == k) with
  | some i =>
    { o with counterEventIdx := o.counterEventIdx.set i (k, evIdx) (Array.findIdx?_eq_some_iff_getElem.mp h).1 }
  | none => { o with counterEventIdx := o.counterEventIdx.push (k, evIdx) }

/-- Remove `k` from `o.counterEventIdx` when its count reaches 0 (CR 613.7c). -/
def eraseCounterEventIdx (o : GameObject) (k : CounterKind) : GameObject :=
  if o.counterEventIdx.any (·.1 == k) then
    { o with counterEventIdx := o.counterEventIdx.filter (·.1 != k) }
  else o

def name (o : GameObject) : String := o.printed.name

/-- Name for the console and logs. A token is marked so it is not mistaken
for a card of the same name (CR 111). -/
def nameWithToken (o : GameObject) : String :=
  if o.printed.isToken then s!"{o.name} (token)" else o.name

def isOnBattlefield (o : GameObject) : Bool :=
  o.zone == .battlefield && !o.status.phasedOut

/-- Still in the battlefield zone, including while phased out (CR 702.26d). -/
def isBattlefieldObject (o : GameObject) : Bool :=
  o.zone == .battlefield

/-- True while this object is on the stack as an Adventure spell (CR 716.3).
Split cards also store their full printed `CardDef` in `adventurerCard` so it is
restored upon leaving the stack, without treating them as Adventures. -/
def isAdventureSpell (o : GameObject) : Bool :=
  o.adventurerCard.any CardDef.hasAdventure

/-- True while this object is on the stack as an Omen spell (CR 721.3). -/
def isOmenSpell (o : GameObject) : Bool :=
  o.adventurerCard.any CardDef.hasOmen

end GameObject

/-- A game rule that causes an event directly (CR 103.5, 303.4h, 304.2, 307.2, 602.2b, 603.3, 603.3c, 608.3, 700.2b, 701.3d, 702.176, 716.3d, 734.1, 800.4a). -/
inductive GameRuleKind where
  | openingHandDraw
  | mulligan
  | instantOrSorceryFinishedResolving
  | permanentSpellResolved
  | adventureSpellResolved
  | omenSpellResolved
  | abilityFinishedResolving
  | unattachOnHostLeave
  | playerLeftGame
  | gameEnded             -- 104 / 702.143f / 708.9
  | stepAdvance
  | spellCast
  | abilityActivated
  | triggeredAbility      -- 603.3
  | staticAbility
  | continuousEffect
  | leavingZone
  | impending             -- 702.176
  | noLegalMode           -- 603.3c / 700.2b
  | speedIncrease         -- 702.179d inherent triggered ability
  | radiation             -- 729.1 inherent rad counter triggered ability
  | enlist                -- 702.154a enlist attack trigger
  | mutate                -- 702.140 / 731 mutating creature spell merge
  | faceDownReveal        -- 708.9 face-down reveal on zone move / player leave / game end
deriving DecidableEq, Inhabited, BEq

/-- A turn-based action (CR 703.4). -/
inductive TurnBasedAction where
  | phaseInOut          -- 502.1 / 703.4a
  | dayNightCheck       -- 502.2 / 703.4b
  | untapAll            -- 502.3 / 703.4c
  | drawStepDraw        -- 504.1 / 703.4d
  | sagaLoreOnMain      -- 715.3c / 703.4f
  | chooseDefendingPlayer -- 507.1 / 703.4h
  | declareAttackers    -- 508.1 / 703.4i
  | declareBlockers     -- 509.1 / 703.4j
  | assignCombatDamage (firstStrike : Bool)  -- 510.1 / 510.4 / 703.4k
  | dealCombatDamage   (firstStrike : Bool)  -- 510.2 / 510.4 / 703.4m
  | removeFromCombatAtEndOfCombat            -- 511.3
  | cleanupDiscard      -- 514.1 / 703.4n
  | cleanupClear        -- 514.2 / 703.4p (damage + until-EOT effects)
  | emptyManaPools      -- 500.5 / 703.4q
  | expireAtStepBegin   -- 500.4 / 611.2a
  | expireAtStepEnd     -- 500.5 / 611.2a
deriving DecidableEq, Inhabited, BEq

/-- A state-based action (CR 704.5 / 704.6). -/
inductive StateBasedAction where
  | lifeZeroOrLess      -- 704.5a
  | drewFromEmpty       -- 704.5b
  | tenPoison           -- 704.5c
  | tokenOutsideBattlefield  -- 704.5d
  | copyOutsideStackOrBf     -- 704.5e
  | zeroOrLessToughness -- 704.5f
  | lethalDamage        -- 704.5g
  | deathtouchDamage    -- 704.5h
  | zeroLoyalty         -- 704.5i
  | legendRule          -- 704.5j
  | worldRule           -- 704.5k
  | illegalAura         -- 704.5m
  | illegalEquipmentOrFortification  -- 704.5n
  | illegalCreatureAttachment        -- 704.5p
  | counterAnnihilation -- 704.5q (+1/+1 and -1/-1)
  | counterLimit        -- 704.5r
  | sagaFinalChapter    -- 704.5s / 715.4
  | dungeonCompleted    -- 704.5t
  | spaceSculptor       -- 704.5u
  | zeroDefenseBattle   -- 704.5w / 310.8
  | illegalBattleProtector -- 704.5x–y / 310.11
  | siegeCompleted      -- 704.5v / 310.7
  | roleLimit           -- 704.5z
  | startYourEngines    -- 702.179a / 704.5aa
  | phenomenonDeparture -- 704.6f / 312.7
deriving DecidableEq, Inhabited, BEq

/-- A special action (CR 116.2). -/
inductive SpecialActionKind where
  | playLand            -- 116.2a / 305.1
  | turnFaceUp          -- 116.2b / 702.37e
  | suspend             -- 116.2f / 702.62a
  | companionToHand     -- 116.2g / 702.139a
  | foretell            -- 116.2h / 702.143a
  | plot                -- 116.2k / 702.170a
  | unlockDoor          -- 116.2m / 709.5
deriving DecidableEq, Inhabited, BEq

/-- The rule or effect kind that a `ReplacementId` identifies (CR 614 / 615). -/
inductive ReplacementEffectKind where
  | entersTappedSelf                     -- 616.1e / 614.1c / 614.12
  | entersUntappedPayLife (life : Nat)   -- 616.1e / 614.1c / 614.12
  | entersTappedDeclinePayLife           -- 616.1e / 614.1c / 614.12
  | entersUntappedBehold (beholdId : ObjectId) (subtype : CardSubtype) -- 616.1e / 614.1c / 614.12
  | entersTappedDeclineBehold            -- 616.1e / 614.1c / 614.12
  | entersUntappedRevealHand (revealId : ObjectId) -- 616.1e / 614.1c / 614.12
  | entersTappedDeclineRevealHand        -- 616.1e / 614.1c / 614.12
  | asEntersChooseColor (color : Color)  -- 616.1e / 614.1c / 614.12
  | asEntersChooseTwoColors (color1 color2 : Color) -- 616.1e / 614.1c / 614.12 (Seal of the Guildpact)
  | asEntersBuddyList (subtype : CardSubtype) -- 616.1e / 614.1c (MB2 playtest Buddy list)
  | asEntersChooseCreatureTypePrompt     -- 616.1e / 614.1c / 614.12
  | asEntersChooseCreatureType (subtype : CardSubtype) -- 616.1e / 614.1c / 614.12
  | asEntersChoosePlaneswalkerTypePrompt -- 616.1e / 614.1c / 614.12 (Deification)
  | asEntersChoosePlaneswalkerType (subtype : CardSubtype) -- 616.1e / 614.1c / 614.12 (Deification)
  | asEntersChooseOdd (odd : Bool)       -- 616.1e / 614.1c / 614.12
  | asEntersChooseCardNamePrompt         -- 616.1e / 614.1c / 614.12
  | asEntersChooseAnyCardNamePrompt      -- 616.1e / 614.1c / 614.12 (Sorcerous Spyglass)
  | asEntersChooseCardName (name : String) -- 616.1e / 614.1c / 614.12
  | asEntersPayLifePrompt                 -- 616.1e / 614.1c / 614.12 (Phyrexian Processor)
  | asEntersPayLife (amount : Nat)        -- 616.1e / 614.1c / 614.12 (Phyrexian Processor)
  | asEntersChooseCardType (cardType : CardType) -- 616.1e / 614.1c / 614.12
  | asEntersChooseBasicLandType (subtype : CardSubtype) -- 616.1e / 614.1c / 614.12 (Multiversal Passage)
  | entersWithKeywords -- 616.1e / 614.1c (Voidpouncer: enters with haste)
  | asEntersChoosePtAndKeyword (idx : Nat) -- 616.1e / 614.1c (Corrupted Shapeshifter)
  | asEntersChooseAnchor (anchor : String) -- 616.1e / 614.1c / 614.12
  | asEntersChooseNumber (n : Int)        -- 616.1e / 614.1c / 614.12
  | entersUntapped                        -- 616.1e / 614.1c
  | entersTappedAndAttacking (target? : Option AttackTarget := none) -- 616.1e / 614.1c / 508.4
  | saveFromDestroyRemoveCounters (kind : CounterKind) -- 616.1e / 614.1a
  | preventAllDamageToPlayer              -- 615
  | beamMeUpExile                         -- 616.1e / 702.196a
  | sunburstCounters                      -- 616.1e / 702.44
  | entersWithLoyalty                    -- 306.5b / 616.1e / 614.1c / 614.12
  | entersWithDefense                    -- 310.4b / 616.1e / 614.1c / 614.12
  | entersWithGraftCounters              -- 702.58a / 616.1e / 614.1c / 614.12
  | entersWithModularCounters            -- 702.43a / 616.1e / 614.1c / 614.12
  | entersWithFadingCounters             -- 702.32a / 616.1e / 614.1c / 614.12
  | entersWithBloodthirstCounters        -- 702.54a–c / 616.1e / 614.1c / 614.12
  | entersWithRavenousCounters           -- 702.156a / 107.3m / 616.1e / 614.1c / 614.12
  | entersWithPlusOneCounters            -- 616.1e / 614.1c / 614.12
  | escapesWithCounters (idx : Nat := 0) -- 702.138c / 616.1e / 614.1c
  | entersWithChosenCounter (instIdx : Nat := 0) (kind : CounterKind) (isEscape : Bool := false) -- 702.138c / 616.1e / 614.1c (Tizerus Charger)
  | entersWithXPlusOne                   -- 616.1e / 614.1c / 614.12
  | entersWithIndestructibleCounter      -- 616.1e / 614.1c / 614.12
  | entersWithShield                     -- 616.1e / 614.1c / 614.12
  | entersWithHopePerCreature            -- 616.1e / 614.1c / 614.12
  | entersWithSagaLore                   -- 715.3a / 616.1e / 614.1c / 614.12
  | entersWithSagaLoreChoice (chapters : Nat) -- 702.155a / 715.3a / 616.1e / 614.1c (read ahead)
  | entersUnderControl                   -- 616.1b
  | entersAsCopy                         -- 616.1c / 707.5
  | mimeoplasmExileCopy (copyId powerId : ObjectId) -- 616.1c / 707.5 (The Mimeoplasm)
  | entersAsCopyCreatureUntilEot (targetId : ObjectId) -- 616.1c / 614.1c / 614.12
  | declineEntersAsCopy                  -- 616.1c / 614.1c / 614.12
  | entersBackFaceUp                     -- 616.1d / 702.145b / 712.11
  | asEntersAttachAura (hostId : ObjectId) -- 303.4f–g / 614.12
  | entersWithExtraCounters              -- 616.1e
  | othersEnterWithPlusOneEqualToughness -- 616.1e (Arwen, Weaver of Hope)
  | extraCounterOnPermanents             -- 122.6 / 614.1a (Doc Samson)
  | extraPlusOneCounter                  -- 122.6 / 614.1a (The Golden Gear)
  | multiplyCountersPut                  -- 122.6 / 614.1a
  | foodAlsoCreatesTreasure              -- 111 / 614.1a (Bilbo, Fellow Conspirator)
  | artifactTokensBecomeDragons          -- 111 / 614.1a (Draconic Visitor)
  | artifactTokensBecome                 -- 111 / 614.1a
  | academyManufactor                    -- 111 / 614.1a (Academy Manufactor)
  | declineReplaceTokens                 -- 111 / 614.1a (Flitwing optional replacement)
  | tokenDoubling                        -- 111 / 614.1a (Bard, King of Dale)
  | multiplyTokenCreation                -- 111 / 614.1a
  | flashbackExile                       -- 616.1e / 702.34a
  | harmonizeExile                       -- 616.1e / 702.180a
  | aftermathExile                       -- 616.1e / 702.127a
  | jumpStartExile                       -- 616.1e / 702.133a
  | reboundExile                         -- 616.1e / 702.88a
  | buybackReturnToHand                  -- 616.1e / 702.27a
  | adventureExile                       -- 616.1e / 716.3d
  | omenShuffle                          -- 616.1e / 721.3d
  | exileInstantSorceryInstead           -- 614.1a (Bilbo, Thief in the Night)
  | exileSpellOnResolve                  -- 614.1a (Goliath Daydreamer)
  | untilEotExileIfDies                  -- 614.1a (Smite, etc.)
  | finalityCounterExile                 -- 122.1h
  | exileOppDeath                        -- 614.1a (Head of the Hunt, Kalitas, etc.)
  | drawTwoExceptFirstDrawStep           -- 121.2 / 614.11
  | replaceDraw                          -- 121.2 / 614.11
  | replaceDrawWithRevealUntil           -- 121.6 / 614.1a
  | extraDrawOnConnive                   -- 701.50 / 614.1a (Leader)
  | shieldCounterDestroy                 -- 122.1c
  | shieldCounterPreventDamage           -- 122.1c
  | preventDamageGrantedBy               -- 615
  | protectionPreventDamage              -- 702.16e
  | preventAllDamageToThis               -- 615
  | preventAllDamageToPermanent          -- 615
  | protectionFromEverythingPlayer       -- 702.16j
  | noncombatDamagePlusSourcePower       -- 614.1a (Hawkeye, Young Avenger)
  | noncombatDamagePlusOne               -- 614.1a (Tomik, Izzet Sparkmage)
  | equippedDealsDoubleDamage            -- 614.1a (Mjölnir)
  | addNoncombatDamage                   -- 614.1a
  | multiplyDamage                       -- 614.1a
  | setMinDamage                         -- 614.1a (Ojer Axonil, Deepest Might)
  | addLifeGain                          -- 119 / 614.1a
  | multiplyLifeGain                     -- 119 / 614.1a
  | modifyLifeLoss                       -- 119.3 / 614.1a (Selenia's Curse)
  | addMill                              -- 701.17 / 614.1a
  | multiplyMill                         -- 701.17 / 614.1a
  | stunCounterUntap                     -- 122.1d
  | untapStepRemoveCounterInstead (sourceTs : Nat × Nat) (occ : Nat) (kind : CounterKind) -- 614.1a (Bewitching Leechcraft)
  | redirectDraw                         -- 614.1a / 121.6 (Notion Thief)
  | shuffleIntoLibraryInsteadOfGraveyard -- 614.1a (Nexus of Fate)
  | exileAllGraveyard                    -- 614.1a (Necrodominance)
  | discardToLibraryTop                  -- 614.1a (Library of Leng)
  | discardToGraveyardDeclineLeng        -- 614.1a (Library of Leng decline)
  | discardSelfToBattlefield             -- 614.1a (Obstinate Baloth, Dodecapod)
  | multiplyTappedMana                   -- 106.12b / 614.1a (Nyxbloom Ancient, Virtue of Strength)
  | replaceTappedMana                    -- 106.12b / 614.1a (Contamination, Damping Sphere)
  | entersTappedGlobal                   -- 614.1c (Root Maze)
  | preventAllCombatDamage               -- 615 (Darkness)
  | winOnEmptyLibraryDraw                -- 104.2b / 614.1a (Laboratory Maniac)
  | skipEmptyLibraryDraw                 -- 121.4 / 614.1a (Living Conundrum)
  | dredgeDraw (cardId : ObjectId) (n : Nat) -- 702.52a (Dredge)
  | declineDredgeDraw                    -- 702.52a (decline optional Dredge)
  | preventAllButDamage                  -- 615 (Hyperion, Supreme Hero)
  | preventDamagePutCounters             -- 615 (Panther Habit)
  | preventDamageRemoveCounter           -- 615 (Undergrowth Champion)
  | redirectDamage                       -- 614.9 (Heroic Sacrifice, Carom)
  | replaceDamageWithCounters (kind : CounterKind) -- 614.1a (Phytohydra)
  | exileIfLeavesBattlefield             -- 702.84a (Unearth)
  | regenerateDestroy                    -- 701.19a (Regenerate)
  | umbraArmorDestroy                    -- 702.89a (Umbra armor)
  | devourSacrifice (instIdx : Nat) (sacId : ObjectId)   -- 702.82a / 113.2c (Devour)
  | devourDone (instIdx : Nat)                           -- 702.82a / 113.2c (Devour finish)
  | riotPlusOneCounter (instIdx : Nat)                   -- 702.136a / 113.2c (Riot +1/+1 counter)
  | riotHaste (instIdx : Nat)                            -- 702.136a / 113.2c (Riot haste)
  | unleashPlusOneCounter (instIdx : Nat)                -- 702.98a / 113.2c (Unleash +1/+1 counter)
  | unleashDecline (instIdx : Nat)                       -- 702.98a / 113.2c (Unleash decline)
  | amplifyReveal (instIdx : Nat) (cardId : ObjectId)    -- 702.38a–b / 113.2c (Amplify reveal card)
  | amplifyDone (instIdx : Nat)                          -- 702.38a–b / 113.2c (Amplify finish)
  | preventDamageDealBack                -- 615 (Comeuppance)
  | preventDamagePutCounterOnSource      -- 615 (Nine Lives)
  | preventDamageCreateTokens            -- 615 (Inkshield)
  | preventDamageMillEachOpponent        -- 615 (The Mindskinner)
  | preventCombatDamageToPlayerDrawHalf  -- 615 / 615.12 (Sokrates, Athenian Teacher)
  | preventCombatDamageToCreatureShuffle -- 615 / 615.12 (Weeping Angel)
  | shuffleInsteadOfEnteringFromExile    -- 614.1c (Don't Blink)
  | bottomOfLibraryInsteadOfGraveyard    -- 614.1a (Quintorius, Loremaster)
  | exileFoundWhileSearching             -- 614.1a (Opposition Agent)
  | compleatedMinusLoyalty               -- 702.150a (Compleated, Vraska)
  | batchExtraDraw                       -- 121.2 / 614.1a (Quantum Riddler)
  | absorbPreventDamage (instIdx : Nat) (amount : Nat) -- 702.64a–c (Absorb N)
  | preventStaticDamageAmount (instIdx : Nat) (amount : Nat) -- 615.10 (static "prevent N of that damage")
  | entersRemovingAllCounters (chosen : Array ObjectId) -- 614.1c (Sin, Unending Cataclysm)
  | entersExilingCardsForCounters (chosen : Array ObjectId) -- 614.1c (Mimeoplasm, Revered One)
  | entersDiscardingForKeywordCounters (chosen : Array ObjectId) -- 614.1c (Indominus Rex, Alpha)
  | preventDamageToPlayerReflexive -- 615 / 603.12 (Judgment of Alexander)
  | preventDamageToPermanentReflexive -- 615 / 603.12 (Phyrexian Vindicator)
  | capPlayerCountersOncePerTurn         -- 614.1a (Melira, the Living Cure)
  | madnessDiscard                       -- 702.35a (Madness discard-to-exile replacement)
  | exileSelfInsteadOfGraveyard          -- 702.146 / 614.1a (Disturb back-face self-exile replacement)
  | asEntersChooseProtector (protector : PlayerId) -- 310.9a / 310.12a / 614.1c (Battle protector choice)
  | asEntersChoosePlayer (player : PlayerId) -- 614.12 (Sawhorn Nemesis: "As ~ enters, choose a player.")
  | asEntersChooseTwoPlayers (p1 p2 : PlayerId) -- 614.12 (Sower of Discord: "As ~ enters, choose two players.")
  | replaceMultiDraw -- 121.2 / 614.1a (Alms Collector: opponent drawing two or more cards)
  | setSchemeMultiple                            -- 701.32 / 614.1a (Plots That Span Centuries)
  | mayEnterTappedGetCounters                    -- 614.1c (Mariposa Military Base accept)
  | declineMayEnterTappedGetCounters             -- 614.1c (Mariposa Military Base decline)
  | entersWithAddedSubtypes                      -- 614.1c (Master Biomancer)
  | asEntersBounceForCounters (bounceId : ObjectId) -- 614.1c (Rescuer Sphinx accept)
  | declineAsEntersBounceForCounters             -- 614.1c (Rescuer Sphinx decline)
  | replaceDrawInstr                             -- 121.6 / 614.1a (Underrealm Lich, Hullbreacher, Magus of the Chains)
  | preventHalfDamage                            -- 615 (prevent half damage, rounded up or down)
  | replaceTokensWithChosenCreatureCopy (targetId : ObjectId) -- 614.1a / 111 (replace tokens with copies of a chosen creature)
deriving DecidableEq, Inhabited, BEq

/-- Identifier for a replacement or prevention effect (CR 614 / 615). -/
structure ReplacementId where
  kind : ReplacementEffectKind
  object : Option ObjectId := none
  grantor : Option ObjectId := none
  player : Option PlayerId := none
  counterKind : Option CounterKind := none
  effectId : Option EffectId := none
  /-- Distinguishes multiple replacement abilities of the same kind on a single source
  permanent (e.g. Fisher's Talent Level 2 Fish→Shark and Level 3 Shark→Octopus). -/
  abilityIdx : Nat := 0
deriving DecidableEq, Inhabited, BEq

/-- Every rules event carries the CR mechanism that caused it (CR 603.2, 610.1,
703.1, 704.1, 116.1, 118.1, 614.1, 615.1). -/
inductive EventCause where
  /-- A rule of the game (e.g., 103.5 draw, 307.2 sorcery goes to graveyard). -/
  | gameRule (rule : GameRuleKind)
  /-- A turn-based action (703.4). -/
  | turnBased (action : TurnBasedAction)
  /-- A state-based action (704.5). -/
  | stateBased (sba : StateBasedAction)
  /-- A special action (116.2). -/
  | specialAction (kind : SpecialActionKind) (player : PlayerId)
  /-- Payment of a cost (118, 601.2h, 602.2b). -/
  | costPayment (kind : CostKind) (payer : PlayerId) (forObject : Option ObjectId := none)
  /-- Resolution of a one-shot effect (610.1) from a spell or ability. -/
  | oneShotEffect (id : Option EffectId := none) (source : Option ObjectId := none)
      (controller : Option PlayerId := none)
  /-- A replacement effect (614) or prevention effect (615) modified a prior
  proposed event. `original` is the cause of the event that was replaced. -/
  | replaced (replacement : ReplacementId) (original : EventCause)
deriving DecidableEq, Inhabited, BEq

/-- True when `eid` appears as a replacement effect in `EventCause.replaced` wrappers. -/
def EventCause.containsReplacementEffectId (eid : EffectId) : EventCause → Bool
  | .replaced rid inner => rid.effectId == some eid || inner.containsReplacementEffectId eid
  | _ => false

/-- Extract the `EffectId` if this cause is (or replaces) a one-shot effect (CR 610). -/
def EventCause.oneShotEffectId? : EventCause → Option EffectId
  | .oneShotEffect id _ _ => id
  | .replaced _ orig => orig.oneShotEffectId?
  | _ => none

/-- Extract the source `ObjectId` if this cause is (or replaces) a one-shot effect (CR 610). -/
def EventCause.oneShotSourceId? : EventCause → Option ObjectId
  | .oneShotEffect _ src _ => src
  | .replaced _ orig => orig.oneShotSourceId?
  | _ => none

/-- Strip outer `.replaced` wrappers from `EventCause` to recover the underlying
original cause (CR 614.6). -/
def EventCause.unreplaced : EventCause → EventCause
  | .replaced _ orig => orig.unreplaced
  | other => other

/-- Extract the acting player from a special action, cost payment, or one-shot effect cause. -/
def EventCause.actor? : EventCause → Option PlayerId
  | .specialAction _ p => some p
  | .costPayment _ p _ => some p
  | .oneShotEffect _ _ ctrl? => ctrl?
  | .replaced _ orig => orig.actor?
  | _ => none

/-- Lifetime of a generic delayed triggered ability (CR 603.7b). -/
inductive DelayedTriggerExpiry where
  | indefinite
  | untilEndOfTurn
  | untilNextTurnOf (player : PlayerId)
  | whilePlayerHasCounter (player : PlayerId) (kind : CounterKind)
  | whilePlayerIsMonarch (player : PlayerId)
deriving DecidableEq, Inhabited, BEq

/-- Delayed triggered ability kinds created by resolving effects (CR 603.7). -/
inductive DelayedTriggerKind where
  /-- Execute `effect` at the beginning of the next `step` (e.g. upkeep, end step, end of combat). -/
  | atNextStep (step : Step) (effect : Effect)
  /-- Whenever `controller` attacks this turn, trigger with `effect` (non-one-shot, expires at cleanup). -/
  | onAttackThisTurn (effect : Effect)
  /-- Return `objectId` from exile to the battlefield at the beginning of the next end step. -/
  | endStepReturn (objectId : ObjectId) (tapped : Bool := false)
      (underController : Option PlayerId := none) (tappedIfPred? : Option ObjectPred := none)
      (enterCounters : Array (CounterKind × Nat) := #[])
      (ifEnteredUnderYourControl? : Option (ObjectId × CounterKind × Nat) := none)
      (enterTransformed : Bool := false)
      (enterCountersIf : Array (ObjectPred × CounterKind × ValueExpr) := #[])
  /-- Return `objectId` from exile to the battlefield at the beginning of the next end step
  unless its owner pays `cost` (Koya, Death from Above). -/
  | endStepReturnUnlessPays (objectId : ObjectId) (cost : CostSpec) (tapped : Bool := false)
      (underController : Option PlayerId := none)
  /-- Exile `objectId` from the battlefield at the beginning of the next end step. -/
  | endStepExile (objectId : ObjectId)
  /-- CR 702.185a / 608.3g: Exile warped permanent `objectId` at the beginning of the next end step
  and allow its owner to cast it from exile on a later turn. -/
  | warpExile (objectId : ObjectId)
  /-- CR 702.109a / 608.3g: Return dashed permanent `objectId` from the battlefield to its owner's hand
  at the beginning of the next end step. -/
  | dashReturnToHand (objectId : ObjectId)
  /-- Destroy `objectId` at the beginning of the next end step (Old Hob, Alleycat Blues). -/
  | endStepDestroy (objectId : ObjectId)
  /-- Sacrifice `objectId` at the beginning of the next end step. -/
  | endStepSacrifice (objectId : ObjectId)
  /-- CR 514.3a / 603.7: The controller of permanent `objectId` sacrifices it at the beginning
  of the next cleanup step (e.g. Necromancy cast at instant speed via its own flash ability). -/
  | cleanupSacrifice (objectId : ObjectId)
  /-- Sacrifice `objectId` at the beginning of the next end step unless `cond` holds. -/
  | endStepSacrificeUnless (objectId : ObjectId) (cond : Condition)
  /-- Exile `objectId` at the beginning of the next end step unless `cond` holds (*Sauron, the Necromancer*). -/
  | endStepExileUnless (objectId : ObjectId) (cond : Condition) (sourceId? : Option ObjectId := none)
  /-- Exile `objectId` from the battlefield at the beginning of the end of combat step (CR 702.116a). -/
  | endOfCombatExile (objectId : ObjectId)
  /-- Sacrifice `objectId` at the beginning of the end of combat step (CR 702.147a / 511.2). -/
  | endOfCombatSacrifice (objectId : ObjectId)
  /-- Return `objectId` from its owner's graveyard to the battlefield under `underController`'s control at the beginning of the next end step. -/
  | endStepGraveReturn (objectId : ObjectId) (underController : PlayerId)
  /-- Return `objectId` from exile to the battlefield at the beginning of its owner's next declare attackers step (Noctis, Heir Apparent). -/
  | atOwnersNextDeclareAttackers (objectId : ObjectId) (tapped : Bool := true)
      (attacking : Bool := true) (cantBeBlockedThisCombat : Bool := false)
  /-- When `controller` casts their next instant or sorcery spell this turn (optionally with
  mana value at most the power of `sourceId` / `fallbackPower`), copy that spell; `controller`
  may choose new targets for the copy (CR 603.7). -/
  | copyNextInstantSorceryThisTurn (maxMvSource? : Option (Option ObjectId × Int) := none)
  /-- At the beginning of `controller`'s next upkeep, `controller` may cast `objectId` from exile without paying its mana cost (CR 702.88a Rebound). -/
  | reboundCast (objectId : ObjectId)
  /-- When the last time counter is removed from `objectId` in exile, `controller` may cast it without paying its mana cost; if it's a creature spell, it gains haste until `controller` loses control of the spell or the permanent it becomes (CR 702.62a Suspend). -/
  | suspendCast (objectId : ObjectId)
  /-- Miracle triggered ability (CR 702.94a): `controller` may cast `objectId` from hand for `cost`. -/
  | miracleCast (objectId : ObjectId) (cost : CostSpec)
  /-- Madness triggered ability (CR 702.35a): `controller` may cast `objectId` from exile for one of `costs`,
  or put it into its owner's graveyard. -/
  | madnessCast (objectId : ObjectId) (costs : Array CostSpec)
  /-- Intrinsic Siege defeated triggered ability (CR 310.12b): when the last defense counter is removed
  from `battleId`, exile it, then its controller may cast it transformed without paying its mana cost. -/
  | siegeDefeated (battleId : ObjectId)
  /-- Inherent Start your engines! speed-increase triggered ability (CR 702.179d). -/
  | speedIncrease (player : PlayerId)
  /-- Devourer of Destiny (MH3): at the beginning of `owner`'s first upkeep, look at the top
  `lookCount` cards of their library, may put `keepTopCount` back on top, exile the rest. -/
  | devourerFirstUpkeep (owner : PlayerId) (lookCount keepTopCount : Nat)
  /-- Recurring Paradigm delayed triggered ability (CR 702.192a): at the beginning of each of
  `controller`'s precombat main phases, create a copy of `snapshot` in exile and `controller`
  may cast it without paying its mana cost. -/
  | paradigmCast (cardName : String) (snapshot : CardDef)
  /-- General CR 603.7 delayed triggered ability matching `pattern`, optionally gated by
  `interveningIf?`, executing `effect` with frozen `capturedTargets`/`capturedTargetSlots`
  (and lexical `DelayedTrigger.stepEnv`). -/
  | generic (pattern : TriggerPattern) (grouping : BatchGrouping := .perOccurrence)
      (interveningIf? : Option Condition := none) (effect : Effect)
      (oneShot : Bool := true) (expiry : DelayedTriggerExpiry := .indefinite)
      (capturedTargets : Array Target := #[])
      (capturedTargetSlots : Array (Array Target) := #[])
deriving Inhabited, BEq

/-- Whether this delayed trigger fires at most once and is removed from `Game.delayedTriggers` when it triggers (CR 603.7b). -/
def DelayedTriggerKind.isOneShot : DelayedTriggerKind → Bool
  | .onAttackThisTurn _ => false
  | .paradigmCast _ _ => false
  | .generic _ _ _ _ oneShot _ _ _ => oneShot
  | _ => true

/-- A delayed triggered ability waiting for its trigger condition (CR 603.7). -/
structure DelayedTrigger where
  controller : PlayerId
  source : Option GameObject := none
  kind : DelayedTriggerKind
  cause : EventCause
  /-- Lexical `stepEnv` captured when this delayed trigger was installed inside `.bind`. -/
  stepEnv : Array (VarId × StepOutcome) := #[]
  /-- Optional unified Phase-8 `Instruction` payload for generic delayed triggers. -/
  instruction? : Option Instruction := none
  /-- Minimum `Game.turnNumber` on which this delayed trigger may fire (e.g. "on your next turn", Kav Landseeker). -/
  minTriggerTurn : Option Nat := none
  /-- Maximum `Game.turnNumber` on which this delayed trigger may fire (e.g. Final Fortune extra-turn end-step loss). -/
  maxTriggerTurn : Option Nat := none
deriving Inhabited, BEq

/-- The object a `GameEvent` is about, as it existed when the change happened
(CR 113.7a / 613.1). -/
structure EventObject where
  id                : Option ObjectId      := none
  controller        : Option PlayerId      := none
  defaultController : Option PlayerId      := none
  owner             : PlayerId             := ⟨0⟩
  -- characteristics (CR 109.3)
  name            : String               := ""
  colors          : ColorSet             := {}
  manaValue       : Nat                  := 0
  supertypes      : Array Supertype      := #[]
  types           : Array CardType       := #[]
  subtypes        : Array CardSubtype    := #[]
  power           : Option Int           := none
  toughness       : Option Int           := none
  basePower       : Option Int           := none
  baseToughness   : Option Int           := none
  loyalty         : Option Nat           := none
  keywords        : Array KeywordAbility := #[]
  toxic           : Nat                  := 0
  staticAbilities : Array StaticAbility  := #[]
  triggeredAbilities : Array TriggeredAbility := #[]
  -- status & designations (CR 110.5 / 110.5a / 903.3)
  zone            : Zone                 := .battlefield
  tapped          : Bool                 := false
  attacking       : Bool                 := false
  blocked         : Bool                 := false
  attackingAlone  : Bool                 := false
  blocking        : Bool                 := false
  blockingIds     : Array ObjectId       := #[]
  phasedOut       : Bool                 := false
  faceDown        : Bool                 := false
  manifested      : Bool                 := false
  /-- CR 708.2 / 305.6: Face-down permanent whose defining effect sets its copiable characteristics
  to a colorless Forest land with no name or other types/abilities (with intrinsic `{T}: Add {G}`
  per CR 305.6; e.g. Yedora, Grave Gardener). Contrast CR 708.2a for the default 2/2 creature mask
  when an effect specifies no characteristics. -/
  faceDownForest  : Bool                 := false
  faceDownCyberman : Bool                := false
  faceDownWard    : Bool                 := false
  transformed     : Bool                 := false
  prepared        : Bool                 := false
  harnessed       : Bool                 := false
  saddled         : Bool                 := false
  solved          : Bool                 := false
  suspected       : Bool                 := false
  monstrous       : Bool                 := false
  monstrosityX    : Option Nat           := none
  renowned        : Bool                 := false
  classLevel      : Nat                  := 1
  echoUnpaid      : Bool                 := false
  bestowed        : Bool                 := false
  escaped         : Bool                 := false
  escapeReplacementApplied : Bool        := false
  warpedTurn      : Option Nat           := none
  modified        : Bool                 := false
  goaded                : Bool                 := false
  goadedBy              : Array PlayerId       := #[]
  goadedUntilNextTurnOf : Array PlayerId       := #[]
  ringBearer            : Bool                 := false
  attachedTo      : Option ObjectId      := none
  attachedToPlayer : Option PlayerId     := none
  notedManaType   : Option ManaType      := none
  counters        : CounterBag           := #[]
  token              : Bool                        := false
  isCopy             : Bool                        := false
  isCommander        : Bool                        := false
  /-- True when this spell was cast during its controller's main phase (CR 601.2i, e.g. Return to Dust). -/
  castDuringMainPhase : Bool                       := false
  changeling         : Bool                        := false
  chosenOdd          : Option Bool                 := none
  chosenCreatureType : Option CardSubtype          := none
  chosenPlaneswalkerType : Option CardSubtype      := none
  notedCreatureTypes : Array CardSubtype           := #[]
  chosenColor        : Option Color                := none
  chosenColors       : ColorSet                    := ColorSet.empty
  hauntingId         : Option ObjectId             := none
  chosenName         : Option String               := none
  chosenCardType     : Option CardType             := none
  craftedWith        : Array ObjectId              := #[]
  chosenBasicLandType : Option CardSubtype         := none
  chosenAnchor       : Option String               := none
  chosenNumber       : Option Int                  := none
  etbLifePaid        : Option Nat                  := none
  chosenPlayer       : Option PlayerId             := none
  secondChosenPlayer : Option PlayerId             := none
  pairedWith         : Option ObjectId             := none
  protector          : Option PlayerId             := none
  leftDoorUnlocked   : Bool                        := false
  rightDoorUnlocked  : Bool                        := false
  -- Arrival status and printed/copiable card carried so `applyZoneEvent`
  -- reconstructs the `GameObject` and LKI copiable values without live state.
  summoningSick      : Bool                        := false
  attackingTarget    : Option AttackTarget         := none
  attackingDefendingPlayer? : Option PlayerId      := none
  printed            : Option CardDef              := none
  copiable           : Option CardDef              := none
  adventurerCard     : Option CardDef              := none
  chosenX            : Option Nat                  := none
  castTimeMaxPower   : Option Int                  := none
  castTimeControlledSubtypes : Array CardSubtype   := #[]
  -- Evaluated Layer-6 ability retention and effective abilities/counts (CR 613.1f).
  retainsPrintedAbilities : Option Bool            := none
  prowessCount       : Nat                         := 0
  ironFistTapGrants  : Nat                         := 0
  wardCosts          : Array CostSpec              := #[]
  activatedAbilities : Option (Array ActivatedAbility) := none
deriving Inhabited, BEq

/-- A triggered ability waiting to be put onto the stack the next time a
player would receive priority (CR 603.3 / 603.3b). `source` is a snapshot of
the permanent as it existed when the trigger event occurred. `lastKnownPower`
is last-known power for dies triggers (CR 113.7a) and the number of cards
looked at for “whenever you scry” (CR 701.22). `lastKnownToughness` is
last-known toughness for attack triggers that copy P/T (CR 113.7a). -/
structure WaitingTrigger where
  controller : PlayerId
  source : GameObject
  ability : TriggeredAbility
  /-- Pattern this ability is waiting to be put on the stack for. -/
  pattern : TriggerPattern := .thisDies
  lastKnownPower : Option Int := none
  lastKnownToughness : Option Int := none
  /-- Object that caused this trigger, if any (the entering Villain for
  Baron Strucker; MSH 422). -/
  causeId : Option ObjectId := none
  /-- All causing object IDs when a batch-level trigger tracks multiple causing
  objects (e.g. Tamiyo, Upriser Crowned). -/
  causeIds : Array ObjectId := #[]
  /-- The causing object as it was when the ability triggered. -/
  cause : Option GameObject := none
  /-- Explicit causing player override (e.g. the attacked opponent for
  `creaturesAttackYourOpponent`). -/
  causeController : Option PlayerId := none
  /-- All causing/damaged players for a batch-level trigger (e.g. Malcolm, Breeches). -/
  causePlayers : Array PlayerId := #[]
  /-- Votes recorded in the triggering `PlayerEvent.finishedVoting` event (Erestor, Model of Unity). -/
  causeVotes : Array (PlayerId × VoteChoice) := #[]
  /-- Counters put in the triggering event (Captain Marvel, Apex Avenger). -/
  causeCounters : CounterBag := #[]
  /-- Rules cause for putting this trigger onto the stack (CR 603.3). -/
  eventCause : Option EventCause := none
  /-- Delayed trigger payload when this waiting trigger came from a CR 603.7 delayed triggered ability. -/
  delayedTrigger : Option (DelayedTriggerKind × EventCause) := none
  /-- Lexical `stepEnv` propagated from a CR 603.7 `DelayedTrigger` into stack resolution. -/
  delayedStepEnv : Array (VarId × StepOutcome) := #[]
  /-- LKI snapshots captured when the trigger fired (e.g. losing player's battlefield permanents for Miss Highwater). -/
  triggerLkiObjects : Array (ObjectId × EventObject) := #[]
  /-- Explicit one-shot `Effect` payload for reflexive triggers (CR 603.12). -/
  abilityEffect : Option Effect := none
  /-- True when this waiting trigger is a CR 603.12 reflexive triggered ability. -/
  isReflexive : Bool := false
  /-- “Only once each turn” and extra trigger copies were already applied
  when this was queued. -/
  checked : Bool := false
  /-- True once the controller has chosen the relative stack order for this
  trigger in the current APNAP batch (CR 603.3b). -/
  ordered : Bool := false
  /-- CR 701.27g: `transformCount` of `source` captured when a delayed triggered
  ability was created (propagated to `StackTriggerSpec.sourceTransformCount?`). -/
  sourceTransformCount? : Option Nat := none
  /-- Permanent that granted this triggered ability to `source` (`ObjectExpr.grantor`). -/
  grantorId? : Option ObjectId := none
  /-- True when this triggered ability was caused by a creature attacking (Firebender Ascension). -/
  causedByAttack : Bool := false
  /-- Specific attachment object ID when `becomesAttached` triggers (`ObjectExpr.triggerAttachment`, Eriette). -/
  causeAttachmentId? : Option ObjectId := none
  /-- Monotonic queue identity stamped when a trigger is enqueued (`recordReflexiveTrigger`) so
  `waitingTriggerSame` can match an enqueued trigger instance without invoking recursive AST `BEq`. -/
  queueId? : Option (Nat × Nat) := none
deriving Inhabited, BEq

namespace EventObject

/-- Synthesize a `CardDef` from the characteristics in `e` (CR 109.3). -/
def toCardDef (e : EventObject) : CardDef :=
  match e.printed with
  | some p => p
  | none =>
    let kws := if e.changeling then KeywordAbility.merge e.keywords #[Keyword.changeling] else e.keywords
    let kws :=
      if e.toxic > 0 && KeywordAbility.toxicTotal kws == 0 then kws.push (.toxic e.toxic)
      else kws
    { name := e.name
      colorIndicator := if e.colors.isColorless then none else some e.colors
      lkiColors? := if !e.colors.isColorless && KeywordAbility.hasDevoid kws then some e.colors else none
      supertypes := e.supertypes
      types := e.types
      subtypes := e.subtypes
      power := e.power.map .fixed
      toughness := e.toughness.map .fixed
      loyalty := e.loyalty.map Int.ofNat
      keywords := kws
      staticAbilities := e.staticAbilities
      triggeredAbilities := e.triggeredAbilities
      isToken := e.token }

def hasSimpleKeyword (o : EventObject) (sk : SimpleKeyword) : Bool :=
  KeywordAbility.hasSimple o.keywords sk

def hasDeathtouch (o : EventObject) : Bool := o.hasSimpleKeyword .deathtouch
def hasLifelink (o : EventObject) : Bool := o.hasSimpleKeyword .lifelink
def hasFlying (o : EventObject) : Bool := o.hasSimpleKeyword .flying
def hasTrample (o : EventObject) : Bool := o.hasSimpleKeyword .trample
def hasHexproof (o : EventObject) : Bool := KeywordAbility.hasHexproof o.keywords

/-- `s` is one of this object's supertypes. -/
def hasSupertype (o : EventObject) (s : Supertype) : Bool :=
  o.supertypes.any (· == s)

def legendary (o : EventObject) : Bool :=
  o.hasSupertype .legendary

def basic (o : EventObject) : Bool :=
  o.hasSupertype .basic

/-- `t` is one of this object's card types. -/
def hasType (o : EventObject) (t : CardType) : Bool :=
  o.types.any (· == t)

def creature (o : EventObject) : Bool :=
  o.hasType .creature

def artifact (o : EventObject) : Bool :=
  o.hasType .artifact

def land (o : EventObject) : Bool :=
  o.hasType .land

def planeswalker (o : EventObject) : Bool :=
  o.hasType .planeswalker

def instantOrSorcery (o : EventObject) : Bool :=
  o.types.any CardType.isInstantOrSorcery

/-- True when `o` represents a permanent card: not a token (CR 108.2b / 111.6),
not a non-card spell or card copy (CR 108.2 / 707.10), and having at least one
permanent card type (CR 110.4a). -/
def isPermanentCard (o : EventObject) : Bool :=
  !o.token && !o.isCopy && o.types.any CardType.isPermanentType

/-- `s` is one of this object's types (CR 205.3; changeling creature types
are expanded into `subtypes` in Layer 4 per CR 613.3 / 702.73a). -/
def hasSubtype (o : EventObject) (s : CardSubtype) : Bool :=
  o.subtypes.any (· == s)

def equipment (o : EventObject) : Bool :=
  o.artifact && o.hasSubtype .equipment

/-- Villain. -/
def villain (o : EventObject) : Bool :=
  o.hasSubtype .villain

/-- Hero. -/
def hero (o : EventObject) : Bool :=
  o.hasSubtype .hero

/-- Elf. -/
def elf (o : EventObject) : Bool :=
  o.hasSubtype .elf

/-- Merfolk. -/
def merfolk (o : EventObject) : Bool :=
  o.hasSubtype .merfolk

/-- Forest. -/
def forest (o : EventObject) : Bool :=
  o.hasSubtype .forest

/-- Mountain. -/
def mountain (o : EventObject) : Bool :=
  o.hasSubtype .mountain

/-- All non-empty names had by `eo` (CR 201.2a / 708.2a / 709.4a / 709.5):
- Face-down permanents/spells and fully-locked battlefield Rooms have no names (`#[]`).
- Battlefield Rooms with one or both doors unlocked have their unlocked door name(s)
  (unless overridden by a Layer 3 `setName` effect).
- Split/Room cards off the battlefield (not on the stack) have both halves' names. -/
def effectiveNames (eo : EventObject) : Array String :=
  if eo.faceDown && (eo.zone == .battlefield || eo.zone == .stack) then #[]
  else
    match eo.copiable.orElse (fun _ => eo.printed) with
    | some c =>
      if eo.zone == .battlefield && c.isRoomCard then
        let activeDisplay := (c.roomActiveCardDef eo.leftDoorUnlocked eo.rightDoorUnlocked).name
        if !eo.name.isEmpty && eo.name != activeDisplay then #[eo.name]
        else c.roomUnlockedNames eo.leftDoorUnlocked eo.rightDoorUnlocked
      else if eo.zone != .stack && c.splitFace.isSome then
        if !eo.name.isEmpty && eo.name != c.name && eo.name != c.combinedName then #[eo.name]
        else
          let primary := c.name
          let extra :=
            match c.splitFace with
            | some sf => if sf.name.isEmpty then #[] else #[sf.name]
            | none => #[]
          if primary.isEmpty then extra else #[primary] ++ extra
      else if eo.name.isEmpty then #[] else #[eo.name]
    | none => if eo.name.isEmpty then #[] else #[eo.name]

end EventObject

/-- Lightweight pre-transition controller snapshot for CR 800.4c / 506.4
control-change reconciliation across paused transitions without historical replay. -/
structure PreControlEntry where
  id : ObjectId
  onBattlefield : Bool
  controller? : Option PlayerId
  phasedOutController? : Option PlayerId := none
  hadControlEffect : Bool := false
deriving Inhabited, BEq

end Mtg.Engine
