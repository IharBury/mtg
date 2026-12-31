import Mtg.Engine.Game.Stack

/-!
# Pending decisions

Decisions the game is waiting on: `RandomRequest` / `AfterRandom` for
randomness supplied from outside the engine (shuffles, coin flips),
and the `Pending` prompt a player must answer before the game continues.
-/

namespace Mtg.Engine

/-- Read-only evaluation environment for pure expression queries over
`(Game, EvalEnv)` (CR 109.3 / 109.5 / 400.7 / 603.10 / 608.2h).
Parameterized by `Snap` so serializable continuations (`Pending`,
`WorkStep`) store `StoredEvalEnv := EvalEnvOf Unit` while live
evaluation uses `EvalEnv := EvalEnvOf GameSnapshot`. -/
structure EvalEnvOf (Snap : Type) where
  /-- Controller of the spell, ability, or static ability ("you", CR 109.5). -/
  controller : PlayerId := ⟨0⟩
  /-- Source object of the spell or ability ("this permanent" / "this spell"). -/
  sourceId : Option ObjectId := none
  /-- Frozen LKI snapshot of the source if it already left its zone (CR 113.7a / 608.2h). -/
  sourceSnapshot : Option EventObject := none
  /-- Announced targets per slot (CR 115.1 / 601.2c). -/
  targetSlots : Array (Array Target) := #[]
  /-- Object that caused a trigger ("that creature" / "it"). -/
  triggerSubjectId : Option ObjectId := none
  /-- All objects that caused a batched trigger (CR 700.1 `oncePerBatch`). -/
  triggerSubjectIds : Array ObjectId := #[]
  /-- Frozen LKI snapshot of the trigger subject when available (CR 603.10 / 608.2h). -/
  triggerSubjectSnapshot : Option EventObject := none
  /-- Named player roles carried by a triggering event. -/
  triggerPlayers : Array (TriggerPlayerRole × PlayerId) := #[]
  /-- Recorded votes carried by a `PlayerActionTrigger.finishVoting` event. -/
  triggerVotes : Array (PlayerId × VoteChoice) := #[]
  /-- Announced value of `{X}` (CR 107.3a). -/
  chosenX : Nat := 0
  /-- Numeric amount carried by a triggering/cost event (`ValueExpr.eventAmount`). -/
  eventAmount : Int := 0
  /-- Explicit objects paid as a cost (`ObjectExpr.costPaidObjects`). -/
  costPaidObjects : Array ObjectId := #[]
  /-- Lexical bindings from earlier bound steps (`Instruction.bind`, CR 608.2c / 614.6). -/
  stepEnv : Array (VarId × StepOutcome) := #[]
  /-- Optional pre-event snapshot for CR 603.10 look-back evaluation. -/
  lookBackState? : Option Snap := none
  /-- Explicit LKI snapshots for objects referenced after leaving their zone (CR 608.2h). -/
  lkiObjects : Array (ObjectId × EventObject) := #[]
  /-- Pre-resolved player choices for `PlayerExpr.chosenBy` (pure query). -/
  chosenPlayers : Array PlayerId := #[]
  /-- Optional index into `g.events` when evaluating an object predicate against a
  specific historical event inside `evalEventPatternOnTurn`. -/
  eventIdx? : Option Nat := none
  /-- Permanent that granted the current stack ability (`ObjectExpr.grantor`). -/
  grantorId? : Option ObjectId := none
  /-- Specific attachment object ID from a `becomesAttached` trigger (`ObjectExpr.triggerAttachment`). -/
  triggerAttachmentId? : Option ObjectId := none
deriving Inhabited, BEq

/-- Snapshot-free `EvalEnv` stored inside serializable `Pending` / `WorkStep`
continuations (CR 707.2 / 707.9 / 111.12). -/
abbrev StoredEvalEnv := EvalEnvOf Unit

/-- Strip `lookBackState?` to obtain a serializable `StoredEvalEnv`. -/
@[inline] def EvalEnvOf.toStored {Snap : Type} (env : EvalEnvOf Snap) : StoredEvalEnv :=
  { env with lookBackState? := none }

/-- Lift a serializable `StoredEvalEnv` to `EvalEnvOf Snap` (`lookBackState? := none`). -/
@[inline] def StoredEvalEnv.toEvalEnv {Snap : Type} (env : StoredEvalEnv) : EvalEnvOf Snap :=
  { env with lookBackState? := none }

/-- A random event the engine would otherwise resolve with `Rng`.
`--norandom` leaves it pending so a host (the demo) can supply the result. -/
inductive RandomRequest where
  /-- Shuffle this player's library. The result is a permutation
  (index 0 = bottom). An empty result keeps the current order. -/
  | shuffleLibrary (player : PlayerId)
  /-- Put these cards into `dest` in the supplied order (index 0 = first
  / bottom). When `cloak?` is `some (ctrl, enterTapped)`, put them onto the
  battlefield cloaked (and tapped if `enterTapped`) under `ctrl`'s control.
  An empty result keeps their current relative order. -/
  | orderInto (ids : Array ObjectId) (dest : Zone) (cause : Option EventCause := none)
      (cloak? : Option (PlayerId × Bool) := none)
  /-- Choose one of these objects at random. -/
  | chooseObject (ids : Array ObjectId)
  /-- Choose a natural number `0 ≤ i < n` (a coin toss is `n = 2`). -/
  | chooseIndex (n : Nat)
deriving DecidableEq, Inhabited, BEq

/-- Pre-game `--norandom` continuation state (CR 103.1–103.5), kept outside
`ContinuationFrame` so `Game.continuations` remains `#[]` before turn 1. -/
inductive PregameRandom where
  | none
  /-- Seat `i` takes the first turn; then opening shuffles. -/
  | setStartingPlayer (i : Nat)
  /-- Continue CR 103.3 opening shuffles from this seat index. -/
  | openingShuffles (next : Nat)
  /-- After this player's library is ordered, draw `n` cards for a single mulligan. -/
  | mulliganDraw (p : PlayerId) (n : Nat)
  /-- After this player's library is ordered, draw a new opening hand and
  continue simultaneous mulligans for `rest`. -/
  | mulliganQueue (drawn : PlayerId) (rest : Array PlayerId)
deriving DecidableEq, Inhabited, BEq

/-- Work that still belongs to a resolving effect after a `--norandom` result is
applied. The RNG path runs the same work immediately. -/
inductive AfterRandom where
  | none
  /-- `p` gains `n` life. -/
  | gainLife (p : PlayerId) (n : Nat)
  /-- Put these cards on top of `p`'s library after shuffling. -/
  | putOnTop (p : PlayerId) (ids : Array ObjectId)
  /-- Resume the suspended `TaskFrame.interp` stashed on `Game.tasks`. -/
  | continueInterpreter (p : PlayerId)
  /-- Deliver a randomly chosen mode index for a triggered ability on the stack (Typhoid Mary, Summon: Magus Sisters, Umaro). -/
  | chooseRandomTriggerMode (p : PlayerId) (triggerId : ObjectId) (idx? : Option Nat := none)
      (eligible : Array Nat := #[])
  /-- Deliver a randomly chosen target object for a triggered ability on the stack (Power Pack). -/
  | chooseRandomTriggerTarget (p : PlayerId) (triggerId : ObjectId) (oid? : Option ObjectId := none)
deriving DecidableEq, Inhabited, BEq

/-- Player whose in-game library, hand, life total, or target control this
`AfterRandom` follow-up acts on, or `none` for `.none` (CR 800.4a). -/
def AfterRandom.player? : AfterRandom → Option PlayerId
  | .none => Option.none
  | .gainLife q _ | .putOnTop q _ | .continueInterpreter q
  | .chooseRandomTriggerMode q _ _ _ | .chooseRandomTriggerTarget q _ _ => some q

/-- Where cards found by a library search go (CR 701.23). -/
inductive SearchDest where
  | battlefield (tapped : Bool) (extraCounters : CounterBag := #[]) (alsoPutIds : Array ObjectId := #[])
      (attachToMatching? : Option ObjectPred := none)
  | hand
  | graveyard
  /-- On top of the library after shuffling. -/
  | topAfterShuffle
  /-- Exiled, linked to the source. -/
  | exileLinked (sourceId : Option ObjectId)
  /-- The first `tappedCount` chosen cards onto the battlefield tapped, remaining cards into
  the hand. -/
  | battlefieldTappedThenHand (tappedCount : Nat := 1)
  /-- Put the found card(s) into the searcher's hand or graveyard (e.g. Dina's Guidance). -/
  | handOrGraveyard
  /-- Put the found card(s) into the searcher's hand or onto the battlefield (e.g. Scholar of New Horizons). -/
  | handOrBattlefield (tapped : Bool)
  /-- On top of the library in any order without shuffling (Doomsday). -/
  | topNoShuffle
  /-- Reveal found cards; `opponent` chooses `toHandCount` of them to go to searcher's hand
  and the rest are shuffled into `libOwner`'s library (Turtles Forever). -/
  | oppChooseToHand (opponent : PlayerId) (toHandCount : Nat)
  /-- Reveal found cards; cards with subtype `sub` enter the battlefield under searcher's control,
  otherwise they go to searcher's hand (Celestial Reunion). -/
  | handOrBattlefieldIfSubtype (sub : CardSubtype)
  /-- Reveal found cards; cards with mana value `≤ maxMv` enter the battlefield under searcher's control,
  otherwise they go to searcher's hand (Guidelight Pathmaker). -/
  | handOrBattlefieldIfMaxMv (maxMv : Nat)
  /-- Reveal found cards; cards with card type `ty` enter the battlefield (tapped if `tapped`)
  under searcher's control, otherwise they go to searcher's hand (Archdruid's Charm). -/
  | handOrBattlefieldIfType (ty : CardType) (tapped : Bool)
  /-- Reveal found cards; `opponent` chooses `chooseCount` to move to `chosenDest` (`chosenMods`),
  and the remaining found cards move to `restDest` (`restMods`) (Elemental Teachings). -/
  | oppChooseDest (opponent : PlayerId) (chooseCount : Nat)
      (chosenDest : DestZoneSpec) (chosenMods : MoveMods)
      (restDest : DestZoneSpec) (restMods : MoveMods)
deriving Inhabited, BEq

/-- True when paying `c` involves any mana payment (including inside `.or` branches). -/
def CostSpec.hasMana (c : CostSpec) : Bool :=
  c.mana.includesManaPayment ||
    c.items.any fun
      | .or branches => branches.any (fun b => b.mana.includesManaPayment)
      | _ => false

/-- Part of an activation cost that needs the player to choose what to pay
with (CR 601.2h / 602.2b), represented uniformly by its `CostItem`. -/
inductive CostPick where
  | custom (item : CostItem)
deriving Inhabited, BEq

namespace CostPick

def discardACard : CostPick :=
  .custom (.discard (.exact 1) .hand)

def sacrificeAnotherCreatureOrArtifact : CostPick :=
  .custom (.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]])))

def tapTwoUntappedArtifacts : CostPick :=
  .custom (.tapObjects (.exact 2) (.all #[.hasType .artifact, .tapped false, .controlledBy .you]))

/-- Whether `pick` taps battlefield objects (rather than removing/discarding/exiling). -/
def isTapPick : CostPick → Bool
  | .custom (.tapObjects ..) => true
  | _ => false

/-- Whether `pick` untaps battlefield objects (rather than removing/discarding/exiling). -/
def isUntapPick : CostPick → Bool
  | .custom (.untapObjects ..) => true
  | _ => false

/-- Whether `pick` removes chosen battlefield permanents (sacrifice, return, or battlefield exile). -/
def isBfSacRemoval : CostPick → Bool
  | .custom (.tapObjects ..) | .custom (.untapObjects ..) | .custom (.discard ..)
  | .custom (.removeCounters ..) | .custom (.unattach ..) | .custom (.blight ..) => false
  | .custom (.exile _ zones _ _) => zones.zones.contains .battlefield
  | .custom (.putIntoGraveyard _ zones _) => zones.zones.contains .battlefield
  | _ => true

/-- Whether `pick` removes chosen cards from a non-battlefield zone (hand, graveyard, or exile). -/
def isNonBfRemoval : CostPick → Bool
  | .custom (.discard ..) => true
  | .custom (.exile _ zones _ _) => zones.zones.contains .hand || zones.zones.contains .graveyard
  | .custom (.putIntoGraveyard _ zones _) => zones.zones.contains .exile || zones.zones.contains .hand
  | .custom .forage => true
  | .custom (.putOnLibrary _ zones _ _) => zones.zones.contains .hand || zones.zones.contains .graveyard
  | .custom (.or choices) => choices.any fun cs =>
    cs.items.any fun
      | .discard .. => true
      | .exile _ zones _ _ => zones.zones.contains .hand || zones.zones.contains .graveyard
      | .putIntoGraveyard _ zones _ => zones.zones.contains .exile || zones.zones.contains .hand
      | .putOnLibrary _ zones _ _ => zones.zones.contains .hand || zones.zones.contains .graveyard
      | _ => false
  | _ => false

/-- Whether `pick` sacrifices an Equipment attached to the ability's source. -/
def isSacrificeEquipmentAttachedToSource : CostPick → Bool
  | .custom (.sacrifice _ (.filter (.all #[.hasSubtype (.literal s), .attachedTo .this]))) => s == .equipment
  | _ => false

/-- How many objects `pick` takes. -/
def count : CostPick → Nat
  | .custom item =>
    match item with
    | .sacrifice (.count (.const n)) _
    | .sacrifice (.countDistinctNames (.const n)) _
    | .discard (.count (.const n)) _
    | .discard (.countDistinctNames (.const n)) _
    | .exile (.count (.const n)) _ _ _
    | .exile (.countDistinctNames (.const n)) _ _ _
    | .putOnLibrary (.count (.const n)) _ _ _
    | .putOnLibrary (.countDistinctNames (.const n)) _ _ _
    | .putIntoGraveyard (.count (.const n)) _ _
    | .putIntoGraveyard (.countDistinctNames (.const n)) _ _
    | .removeCounters (.count (.const n)) _ _ _ _
    | .removeCounters (.countDistinctNames (.const n)) _ _ _ _
    | .tapObjects (.count (.const n)) _
    | .tapObjects (.countDistinctNames (.const n)) _
    | .untapObjects (.count (.const n)) _
    | .untapObjects (.countDistinctNames (.const n)) _
    | .returnToHand (.count (.const n)) _
    | .returnToHand (.countDistinctNames (.const n)) _
    | .unattach (.count (.const n)) _ _
    | .unattach (.countDistinctNames (.const n)) _ _ => if n > 0 then n.toNat else 1
    | .sacrifice (.atLeast n) _ | .discard (.atLeast n) _ | .exile (.atLeast n) _ _ _
    | .putOnLibrary (.atLeast n) _ _ _ | .putIntoGraveyard (.atLeast n) _ _
    | .removeCounters (.atLeast n) _ _ _ _ | .tapObjects (.atLeast n) _ | .untapObjects (.atLeast n) _
    | .returnToHand (.atLeast n) _ | .unattach (.atLeast n) _ _ => max 1 n
    | .sacrifice (.countSharingCardType n) _ | .discard (.countSharingCardType n) _
    | .exile (.countSharingCardType n) _ _ _ | .putOnLibrary (.countSharingCardType n) _ _ _
    | .putIntoGraveyard (.countSharingCardType n) _ _
    | .removeCounters (.countSharingCardType n) _ _ _ _ | .tapObjects (.countSharingCardType n) _
    | .untapObjects (.countSharingCardType n) _ | .returnToHand (.countSharingCardType n) _
    | .unattach (.countSharingCardType n) _ _
    | .sacrifice (.countSharingCreatureType n) _ | .discard (.countSharingCreatureType n) _
    | .exile (.countSharingCreatureType n) _ _ _ | .putOnLibrary (.countSharingCreatureType n) _ _ _
    | .putIntoGraveyard (.countSharingCreatureType n) _ _
    | .removeCounters (.countSharingCreatureType n) _ _ _ _ | .tapObjects (.countSharingCreatureType n) _
    | .untapObjects (.countSharingCreatureType n) _ | .returnToHand (.countSharingCreatureType n) _
    | .unattach (.countSharingCreatureType n) _ _ => max 1 n
    | .sacrifice (.oneOfEach preds) _ | .discard (.oneOfEach preds) _
    | .exile (.oneOfEach preds) _ _ _ | .putOnLibrary (.oneOfEach preds) _ _ _
    | .putIntoGraveyard (.oneOfEach preds) _ _
    | .removeCounters (.oneOfEach preds) _ _ _ _ | .tapObjects (.oneOfEach preds) _
    | .untapObjects (.oneOfEach preds) _ | .returnToHand (.oneOfEach preds) _
    | .unattach (.oneOfEach preds) _ _ => max 1 preds.size
    | _ => 1

/-- Whether `pick` requires pairwise different names among chosen objects
(e.g. Transmutation Font, CR 201.2a). -/
def requiresDistinctNames : CostPick → Bool
  | .custom item =>
    match item with
    | .sacrifice (.countDistinctNames _) _ | .discard (.countDistinctNames _) _
    | .exile (.countDistinctNames _) _ _ _ | .putOnLibrary (.countDistinctNames _) _ _ _
    | .putIntoGraveyard (.countDistinctNames _) _ _
    | .removeCounters (.countDistinctNames _) _ _ _ _ | .tapObjects (.countDistinctNames _) _
    | .untapObjects (.countDistinctNames _) _
    | .returnToHand (.countDistinctNames _) _ | .unattach (.countDistinctNames _) _ _ => true
    | _ => false

/-- Whether `pick` accepts one or more matching objects (`.oneOrMore`, e.g. Loamcrafter Faun). -/
def isOneOrMore : CostPick → Bool
  | .custom item =>
    match item with
    | .sacrifice .oneOrMore _ | .discard .oneOrMore _
    | .exile .oneOrMore _ _ _ | .putOnLibrary .oneOrMore _ _ _
    | .putIntoGraveyard .oneOrMore _ _
    | .removeCounters .oneOrMore _ _ _ _ | .tapObjects .oneOrMore _ | .untapObjects .oneOrMore _
    | .returnToHand .oneOrMore _ | .unattach .oneOrMore _ _ => true
    | _ => false

/-- Required minimum total mana value when `pick` is a CR 701.59 Collect Evidence exile cost. -/
def collectEvidenceMinMv? : CostPick → Option Nat
  | .custom (.exile (.totalManaValueAtLeast (.const n)) _ _ _) =>
    some (if n > 0 then n.toNat else 0)
  | _ => none

/-- Required exact total mana value `(targetMv, nonEmpty)` when `pick` requires exiling objects
with exact total mana value `targetMv` (e.g. Fabrication Foundry). -/
def exactTotalMv? : CostPick → Option (Nat × Bool)
  | .custom (.exile (.totalManaValueExact (.const n) nonEmpty) _ _ _) =>
    some (if n > 0 then n.toNat else 0, nonEmpty)
  | _ => none

/-- Required per-slot predicates when `pick` requires distinct objects matching each predicate
(e.g. Throne of the Grim Captain: Dinosaur, Merfolk, Pirate, Vampire; ruling 12715). -/
def oneOfEachPreds? : CostPick → Option (Array ObjectPred)
  | .custom (.exile (.oneOfEach preds) _ _ _) => some preds
  | .custom (.sacrifice (.oneOfEach preds) _) => some preds
  | .custom (.discard (.oneOfEach preds) _) => some preds
  | .custom (.tapObjects (.oneOfEach preds) _) => some preds
  | _ => none

/-- Required minimum distinct card types when `pick` is a distinct-card-types exile cost
(e.g. Nethergoyf Escape). -/
def distinctCardTypesMin? : CostPick → Option Nat
  | .custom (.exile (.distinctCardTypesAtLeast n) _ _ _) => some n
  | _ => none

/-- Required minimum object count when `pick` accepts `n` or more objects (`.atLeast n`, e.g. Ore-Rich Stalactite). -/
def atLeastMin? : CostPick → Option Nat
  | .custom item =>
    match item with
    | .sacrifice (.atLeast n) _ | .discard (.atLeast n) _ | .exile (.atLeast n) _ _ _
    | .putOnLibrary (.atLeast n) _ _ _ | .putIntoGraveyard (.atLeast n) _ _
    | .removeCounters (.atLeast n) _ _ _ _ | .tapObjects (.atLeast n) _ | .untapObjects (.atLeast n) _
    | .returnToHand (.atLeast n) _ | .unattach (.atLeast n) _ _ => some n
    | _ => none

/-- Whether `pick` requires all chosen objects to share at least one card type (e.g. Eye of Ojer Taq Craft). -/
def requiresSharedCardType : CostPick → Bool
  | .custom item =>
    match item with
    | .sacrifice (.countSharingCardType _) _ | .discard (.countSharingCardType _) _
    | .exile (.countSharingCardType _) _ _ _ | .putOnLibrary (.countSharingCardType _) _ _ _
    | .putIntoGraveyard (.countSharingCardType _) _ _
    | .removeCounters (.countSharingCardType _) _ _ _ _ | .tapObjects (.countSharingCardType _) _
    | .untapObjects (.countSharingCardType _) _ | .returnToHand (.countSharingCardType _) _
    | .unattach (.countSharingCardType _) _ _ => true
    | _ => false

/-- Whether `pick` requires all chosen objects to share at least one creature type (e.g. Weight of Conscience). -/
def requiresSharedCreatureType : CostPick → Bool
  | .custom item =>
    match item with
    | .sacrifice (.countSharingCreatureType _) _ | .discard (.countSharingCreatureType _) _
    | .exile (.countSharingCreatureType _) _ _ _ | .putOnLibrary (.countSharingCreatureType _) _ _ _
    | .putIntoGraveyard (.countSharingCreatureType _) _ _
    | .removeCounters (.countSharingCreatureType _) _ _ _ _ | .tapObjects (.countSharingCreatureType _) _
    | .untapObjects (.countSharingCreatureType _) _ | .returnToHand (.countSharingCreatureType _) _
    | .unattach (.countSharingCreatureType _) _ _ => true
    | _ => false

/-- Whether `pick` accepts a variable-sized subset of candidates (`.oneOrMore`, `.atLeast`, Collect Evidence,
or distinct-card-types exile). -/
def isVariableCount (p : CostPick) : Bool :=
  p.isOneOrMore || p.atLeastMin?.isSome || p.collectEvidenceMinMv?.isSome ||
    p.exactTotalMv?.isSome || p.distinctCardTypesMin?.isSome

end CostPick

/-- Instantiate `chosenX` into a `CostItem`'s `.count` / `.blight` X-expressions (CR 107.3a / 601.2h / 602.2b). -/
def instantiateCostItemX (x : Nat) : CostItem → CostItem
  | .tapObjects (.count v) pred =>
    if v.usesChosenX then .tapObjects (.count (.const (v.evalConst? x |>.getD (Int.ofNat x)))) pred
    else .tapObjects (.count v) pred
  | .tapObjects (.countDistinctNames v) pred =>
    if v.usesChosenX then .tapObjects (.countDistinctNames (.const (v.evalConst? x |>.getD (Int.ofNat x)))) pred
    else .tapObjects (.countDistinctNames v) pred
  | .untapObjects (.count v) pred =>
    if v.usesChosenX then .untapObjects (.count (.const (v.evalConst? x |>.getD (Int.ofNat x)))) pred
    else .untapObjects (.count v) pred
  | .untapObjects (.countDistinctNames v) pred =>
    if v.usesChosenX then .untapObjects (.countDistinctNames (.const (v.evalConst? x |>.getD (Int.ofNat x)))) pred
    else .untapObjects (.countDistinctNames v) pred
  | .sacrifice (.count v) tgt =>
    if v.usesChosenX then .sacrifice (.count (.const (v.evalConst? x |>.getD (Int.ofNat x)))) tgt
    else .sacrifice (.count v) tgt
  | .sacrifice (.countDistinctNames v) tgt =>
    if v.usesChosenX then .sacrifice (.countDistinctNames (.const (v.evalConst? x |>.getD (Int.ofNat x)))) tgt
    else .sacrifice (.countDistinctNames v) tgt
  | .exile (.count v) zs tgt fd =>
    if v.usesChosenX then .exile (.count (.const (v.evalConst? x |>.getD (Int.ofNat x)))) zs tgt fd
    else .exile (.count v) zs tgt fd
  | .exile (.totalManaValueExact v nonEmpty) zs tgt fd =>
    if v.usesChosenX then .exile (.totalManaValueExact (.const (v.evalConst? x |>.getD (Int.ofNat x))) nonEmpty) zs tgt fd
    else .exile (.totalManaValueExact v nonEmpty) zs tgt fd
  | .exile (.countDistinctNames v) zs tgt fd =>
    if v.usesChosenX then .exile (.countDistinctNames (.const (v.evalConst? x |>.getD (Int.ofNat x)))) zs tgt fd
    else .exile (.countDistinctNames v) zs tgt fd
  | .discard (.count v) tgt =>
    if v.usesChosenX then .discard (.count (.const (v.evalConst? x |>.getD (Int.ofNat x)))) tgt
    else .discard (.count v) tgt
  | .discard (.countDistinctNames v) tgt =>
    if v.usesChosenX then .discard (.countDistinctNames (.const (v.evalConst? x |>.getD (Int.ofNat x)))) tgt
    else .discard (.countDistinctNames v) tgt
  | .removeCounters (.count v) ck tgt zs ak =>
    if v.usesChosenX then .removeCounters (.count (.const (v.evalConst? x |>.getD (Int.ofNat x)))) ck tgt zs ak
    else .removeCounters (.count v) ck tgt zs ak
  | .removeCounters .oneOrMore ck (.filter pred) zs ak =>
    .removeCounters (.count (.const (Int.ofNat x))) ck (.filter pred) zs ak
  | .removeCounters (.countDistinctNames v) ck tgt zs ak =>
    if v.usesChosenX then .removeCounters (.countDistinctNames (.const (v.evalConst? x |>.getD (Int.ofNat x)))) ck tgt zs ak
    else .removeCounters (.countDistinctNames v) ck tgt zs ak
  | .putIntoGraveyard (.count v) zs tgt =>
    if v.usesChosenX then .putIntoGraveyard (.count (.const (v.evalConst? x |>.getD (Int.ofNat x)))) zs tgt
    else .putIntoGraveyard (.count v) zs tgt
  | .putIntoGraveyard (.countDistinctNames v) zs tgt =>
    if v.usesChosenX then .putIntoGraveyard (.countDistinctNames (.const (v.evalConst? x |>.getD (Int.ofNat x)))) zs tgt
    else .putIntoGraveyard (.countDistinctNames v) zs tgt
  | .returnToHand (.count v) tgt =>
    if v.usesChosenX then .returnToHand (.count (.const (v.evalConst? x |>.getD (Int.ofNat x)))) tgt
    else .returnToHand (.count v) tgt
  | .returnToHand (.countDistinctNames v) tgt =>
    if v.usesChosenX then .returnToHand (.countDistinctNames (.const (v.evalConst? x |>.getD (Int.ofNat x)))) tgt
    else .returnToHand (.countDistinctNames v) tgt
  | .putOnLibrary (.count v) zs tgt pos =>
    if v.usesChosenX then .putOnLibrary (.count (.const (v.evalConst? x |>.getD (Int.ofNat x)))) zs tgt pos
    else .putOnLibrary (.count v) zs tgt pos
  | .putOnLibrary (.countDistinctNames v) zs tgt pos =>
    if v.usesChosenX then .putOnLibrary (.countDistinctNames (.const (v.evalConst? x |>.getD (Int.ofNat x)))) zs tgt pos
    else .putOnLibrary (.countDistinctNames v) zs tgt pos
  | .unattach (.count v) pred host =>
    if v.usesChosenX then .unattach (.count (.const (v.evalConst? x |>.getD (Int.ofNat x)))) pred host
    else .unattach (.count v) pred host
  | .unattach (.countDistinctNames v) pred host =>
    if v.usesChosenX then .unattach (.countDistinctNames (.const (v.evalConst? x |>.getD (Int.ofNat x)))) pred host
    else .unattach (.countDistinctNames v) pred host
  | .blight v =>
    if v.usesChosenX then .blight (.const (v.evalConst? x |>.getD (Int.ofNat x)))
    else .blight v
  | item => item

/-- Map one `CostItem` to a `CostPick` when paying it requires choosing objects
(CR 601.2h / 602.2b). `sacrificeAnotherCreatureOrArtifact` is appended separately
by `costPicksWithSacrificeOther`. Items with `.count .chosenX` or `.count (.const 0)`
require 0 picks until `chosenX > 0` is instantiated via `costPicksOfWithX`. -/
def costPickOfItem? : CostItem → Option CostPick
  | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))
  | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .artifact, .hasType .creature]])) =>
    none -- handled by `costPicksWithSacrificeOther`
  | .exile (.totalManaSymbolsAtLeast _ _) _ _ _ =>
    none -- Zemo boast handled separately
  | .sacrifice (.count .chosenX) _ | .sacrifice (.countDistinctNames .chosenX) _
  | .discard (.count .chosenX) _ | .discard (.countDistinctNames .chosenX) _
  | .exile (.count .chosenX) _ _ _ | .exile (.countDistinctNames .chosenX) _ _ _
  | .exile (.totalManaValueExact .chosenX _) _ _ _
  | .removeCounters (.count .chosenX) _ _ _ _ | .removeCounters (.countDistinctNames .chosenX) _ _ _ _
  | .tapObjects (.count .chosenX) _ | .tapObjects (.countDistinctNames .chosenX) _
  | .untapObjects (.count .chosenX) _ | .untapObjects (.countDistinctNames .chosenX) _
  | .returnToHand (.count .chosenX) _ | .returnToHand (.countDistinctNames .chosenX) _
  | .putOnLibrary (.count .chosenX) _ _ _ | .putOnLibrary (.countDistinctNames .chosenX) _ _ _
  | .putIntoGraveyard (.count .chosenX) _ _ | .putIntoGraveyard (.countDistinctNames .chosenX) _ _
  | .unattach (.count .chosenX) _ _ | .unattach (.countDistinctNames .chosenX) _ _
  | .blight .chosenX =>
    none
  | .sacrifice (.count (.const 0)) _ | .sacrifice (.countDistinctNames (.const 0)) _
  | .discard (.count (.const 0)) _ | .discard (.countDistinctNames (.const 0)) _
  | .exile (.count (.const 0)) _ _ _ | .exile (.countDistinctNames (.const 0)) _ _ _
  | .removeCounters (.count (.const 0)) _ _ _ _ | .removeCounters (.countDistinctNames (.const 0)) _ _ _ _
  | .tapObjects (.count (.const 0)) _ | .tapObjects (.countDistinctNames (.const 0)) _
  | .untapObjects (.count (.const 0)) _ | .untapObjects (.countDistinctNames (.const 0)) _
  | .returnToHand (.count (.const 0)) _ | .returnToHand (.countDistinctNames (.const 0)) _
  | .putOnLibrary (.count (.const 0)) _ _ _ | .putOnLibrary (.countDistinctNames (.const 0)) _ _ _
  | .putIntoGraveyard (.count (.const 0)) _ _ | .putIntoGraveyard (.countDistinctNames (.const 0)) _ _
  | .unattach (.count (.const 0)) _ _ | .unattach (.countDistinctNames (.const 0)) _ _
  | .blight (.const 0) =>
    none
  | item@(.sacrifice _ (.filter _))
  | item@(.discard _ .hand)
  | item@(.discard _ (.matching _))
  | item@(.exile _ _ (.filter _) _)
  | item@(.putOnLibrary _ _ (.filter _) _)
  | item@(.putIntoGraveyard _ _ (.filter _))
  | item@(.removeCounters (.count _) _ (.filter _) _ _)
  | item@(.removeCounters (.countDistinctNames _) _ (.filter _) _ _)
  | item@(.removeCounters (.count _) none .self _ _)
  | item@(.tapObjects (.count _) _)
  | item@(.tapObjects (.countDistinctNames _) _)
  | item@(.tapObjects (.countSharingCardType _) _)
  | item@(.tapObjects (.countSharingCreatureType _) _)
  | item@(.tapObjects (.oneOfEach _) _)
  | item@(.untapObjects (.count _) _)
  | item@(.untapObjects (.countDistinctNames _) _)
  | item@(.untapObjects (.countSharingCardType _) _)
  | item@(.untapObjects (.countSharingCreatureType _) _)
  | item@(.returnToHand _ (.filter _))
  | item@(.unattach (.count _) _ _)
  | item@(.unattach (.countDistinctNames _) _ _)
  | item@(.blight _)
  | item@(.forage)
  | item@(.or _) =>
    some (.custom item)
  | _ => none

/-- Map one resolution-time `CostItem` to a `CostPick`, including the
sacrifice-another-creature-or-artifact form that `costPickOfItem?` defers
to `costPicksWithSacrificeOther` during proposals. -/
def optionalCostPickOfItem? : CostItem → Option CostPick
  | item@(.sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]])))
  | item@(.sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .artifact, .hasType .creature]]))) =>
    some (.custom item)
  | item => costPickOfItem? item

/-- Parts of `cs` the player chooses what to pay with (CR 601.2h). -/
def costPicksOfCostSpec (cs : CostSpec) : Array CostPick :=
  cs.items.filterMap costPickOfItem?

/-- Parts of `cs` (including sacrifice-another-creature-or-artifact and X-instantiated
counts) that a player chooses objects to pay for an Entwine cost (CR 702.42a / 601.2h). -/
def costPicksOfEntwineWithX (cs : CostSpec) (chosenX : Nat) : Array CostPick :=
  cs.items.filterMap (fun item => optionalCostPickOfItem? (instantiateCostItemX chosenX item))

/-- Parts of `ab`'s cost the player chooses what to pay with (CR 601.2h). -/
def costPicksOf (ab : ActivatedAbility) : Array CostPick :=
  costPicksOfCostSpec ab.cost

/-- Parts of `ab`'s cost after substituting `chosenX` into `.count .chosenX` items (CR 602.2b). -/
def costPicksOfWithX (ab : ActivatedAbility) (chosenX : Nat) : Array CostPick :=
  ab.cost.items.filterMap (fun item => costPickOfItem? (instantiateCostItemX chosenX item))

/-- How to log a permanent after it enters the battlefield via `EnteringAttackItem.card`. -/
inductive EnteringAttackLog where
  | putOntoBattlefield
  | grimReaper
deriving DecidableEq, Inhabited, BEq

/-- A card or token waiting for its controller to choose what it enters
attacking (CR 508.4 / ruling 181). -/
inductive EnteringAttackItem where
  | token (controller : PlayerId) (printed : CardDef) (tapped : Bool)
      (options : Array AttackTarget)
  | card (cardId : ObjectId) (enteringController : PlayerId)
      (effectController : PlayerId) (tapped : Bool) (returnedAsArtifact : Bool)
      (extraEntersWith : CounterBag)
      (mods : List EnterMod)
      (logKind : EnteringAttackLog) (options : Array AttackTarget)
      (nightBack : Bool := false)
      (overridePrinted : Option CardDef := none)
      (meldCards? : Option (CardDef × CardDef) := none)
deriving Inhabited, BEq

namespace EnteringAttackItem

/-- The player who chooses what this permanent is attacking as it enters (CR 508.4). -/
def controller : EnteringAttackItem → PlayerId
  | .token c .. => c
  | .card _ c .. => c

/-- The legal attack targets to choose from (`options.size > 1` requires a player choice). -/
def options : EnteringAttackItem → Array AttackTarget
  | .token _ _ _ opts => opts
  | .card _ _ _ _ _ _ _ _ opts _ _ _ => opts

end EnteringAttackItem

/-- Default answer policy for `ResolutionChoice.chooseBool` used by
`Game.applyIdle` (`forAgent := false`) and `Agent.choose` (`forAgent := true`). -/
inductive BoolDefault where
  | decline
  | accept
  | acceptIfPayable
  | acceptForAgent
  | acceptForAgentUnlessBad
  | payManaForAgent
deriving DecidableEq, Inhabited, BEq

/-- Liveness and CR 800.4 departure guards attached to `ResolutionChoice.chooseBool`. -/
structure BoolChoiceGuard where
  liveOnBattlefield : Array ObjectId := #[]
  untappedSource? : Option ObjectId := none
  counterOnSource? : Option (ObjectId × CounterKind) := none
  liveTarget? : Option Target := none
  subjectPlayer? : Option PlayerId := none
  leaveDeclineMsg? : Option String := none
  declineLog? : Option String := none
  optionalOnceSource? : Option ObjectId := none
  /-- Optional viewer-redacted prompt shown in `Demo.Render` to players who are not
  authorized to see hidden card names in `prompt` (CR 406.3 / 724.4). -/
  hiddenPrompt? : Option String := none
deriving Inhabited, BEq

/-- Selection validation rule for `ResolutionChoice.chooseObjects`. -/
inductive ObjectChoicePolicy where
  | range (minCount maxCount : Nat) (canDecline : Bool := minCount == 0)
      (distinctNames : Bool := false) (maxTotalManaValue? : Option Nat := none)
  | discardOrType (count : Nat) (escapeType : CardType)
  | costPick (pick : CostPick) (sourceId : Option ObjectId := none) (canDecline : Bool := true)
  /-- Choose any number of creatures whose total power is at most `maxPower` (Destined Confrontation). -/
  | maxTotalPower (maxPower : Int)
  /-- CR 700.8d (*Stick Together*): choose a valid party (up to one each of Cleric, Rogue, Warrior,
  and Wizard, each creature filling at most one role). -/
  | party
deriving Inhabited, BEq

/-- Default pick heuristic for `ResolutionChoice.chooseObjects`. -/
inductive ObjectChoiceDefault where
  | decline
  | first (count : Nat := 1)
  | last (count : Nat := 1)
  | all
  | newest
  | ownFirst (count : Nat := 1)
  | distinctNames (count : Nat := 2)
  | distinctPowers (count : Nat := 2)
  | distinctManaValues
  | minCardTypes (minTypes : Nat)
  | shareLandType (count : Nat := 2)
  | shareCardType (count : Nat := 2)
  | shareCreatureType (count : Nat := 2)
  | canAttachTo (hostId : ObjectId)
  | agentFirst (count : Nat := 1)
  | agentLast (count : Nat := 1)
  | agentAll
  | agentCanAttachTo (hostId : ObjectId)
  | agentArtifactOrLastHand
  /-- CR 700.8d: select a maximum-size valid party via `Game.defaultPartySelection`. -/
  | maxParty
deriving DecidableEq, Inhabited, BEq

/-- Search-rendering metadata carried on a CR 701.23 `chooseObjects` prompt. -/
structure SearchDisplayInfo where
  kind : String
  zones : Array ZoneKind := #[.library]
  shufflesLibrary : Bool := true
  tappedThenHand : Bool := false
  distinctNames : Bool := false
  shareLandType : Bool := false
deriving DecidableEq, Inhabited, BEq

/-- Action executed when `ResolutionChoice.chooseObjects` is answered. -/
inductive ObjectChoiceAction where
  | resumeInterp
  | finishSearch (dest : SearchDest) (after : Option Instruction := none)
      (kind : String := "a card") (noneEligible : Bool := false) (shufflesLibrary : Bool := true)
      (libraryOwner? : Option PlayerId := none)
      (exileRest : Bool := false) (searchZones : Array ZoneKind := #[.library])
      (exileForController? : Option (PlayerId × Bool) := none)
      (searcher? : Option PlayerId := none)
  /-- Opponent chooses cards from a revealed search (`allFound`) to go into `searcher`'s hand;
  the unchosen cards are shuffled into `libOwner`'s library (Turtles Forever). -/
  | finishSearchOppHand (searcher libOwner : PlayerId) (allFound : Array ObjectId)
      (shufflesLibrary : Bool := true) (after : Option Instruction := none) (cause : EventCause)
  | toHand
  | creaturesToBattlefield
  | landsTappedGainLife (life : Nat)
  | keepDestroyRest
  | amassArmy (subtype : CardSubtype) (n : Nat) (attach : Option ObjectId := none)
  | putCounters (kind : CounterKind) (n : Nat)
  | discardChain (remaining : Array PlayerId) (recruit : Bool := false)
      (drawAfter : Nat := 0) (logSuffix : String := "")
  | discardFromRevealedHand (victim : PlayerId) (permanentOnly : Bool := false)
  | sacrificeOne (logSuffix : String := "")
  | createTokenCopy
      (mods : Array CopyModification) (count : Nat)
      (tapped attacking : Bool) (attackingTarget : Option AttackTarget := none)
      (extraCounters : CounterBag := #[]) (cause : Option EventCause := none)
      (sourceId : Option ObjectId := none) (attackTargetOptions : Array AttackTarget := #[])
  | extrapolatePick (revealer : PlayerId)
  | riddlesSplit (looked : Array ObjectId)
  | attachEquipment (hostId : ObjectId) (sourceId : Option ObjectId := none) (anyNumber : Bool := false)
  | putFromHand (tapped : Bool := false) (isArtifact : Bool := false)
  | payPickThen (pick : CostPick) (next : Instruction) (sourceId : Option ObjectId := none)
      (restPicks : Array CostPick := #[]) (paidTimes : Nat := 1)
  | chooseAdditionalSacrifice (spellId : ObjectId)
  /-- Choose a creature with power ≥ `minPower` to sacrifice for Casualty N (CR 702.153a). -/
  | chooseCasualtySacrifice (spellId : ObjectId) (minPower : Nat)
  /-- Choose an artifact, enchantment, or token to sacrifice for Bargain (CR 702.166a). -/
  | chooseBargainSacrifice (spellId : ObjectId)
  /-- Choose two untapped creatures sharing a color with `spellId` to tap for Conspire (CR 702.78a). -/
  | chooseConspireTap (spellId : ObjectId)
  /-- Choose a creature you control to put `amount` -1 / -1 counters on for Blight N (CR 701.68a). -/
  | chooseBlightTarget (controller : PlayerId) (amount : Nat) (cause : EventCause)
      (remainingPlayers : Array PlayerId := #[]) (blightedIds : Array ObjectId := #[])
  /-- Choose a creature you control with the least toughness to put `amount` +1 / +1 counters on
  for Bolster N (CR 701.39a / CR 101.4). -/
  | chooseBolsterTarget (controller : PlayerId) (amount : Nat) (cause : EventCause)
      (remainingPlayers : Array PlayerId := #[]) (chosen : Array (PlayerId × ObjectId) := #[])
  /-- Choose a creature to blight N while paying a spell's additional blight cost (CR 601.2h / 701.68). -/
  | chooseSpellBlight (spellId : ObjectId) (amount : Nat)
  /-- Winnowing: choose one creature controlled by each player, then sacrifice unshared others. -/
  | chooseOnePerPlayerUnshared (chooser : PlayerId) (filter : ObjectPred)
      (remainingPlayers : Array PlayerId) (chosen : Array (PlayerId × ObjectId)) (cause : EventCause)
  /-- Sundering Titan: choose one matching permanent of each subtype in `remainingSubtypes`,
  delivering the deduplicated chosen ids in `StepOutcome.objects`. -/
  | chooseOnePerSubtype (chooser : PlayerId) (pool : ObjectFilter)
      (remainingSubtypes : Array CardSubtype) (chosen : Array ObjectId)
  /-- Sanar: for each controlled color, optionally exile a card of that color from revealed cards. -/
  | exileOnePerControlledColor (controller : PlayerId) (remainingColors : Array Color)
      (revealedIds : Array ObjectId) (exiledIds : Array ObjectId)
      (castPerm : GrantPlayPermSpec) (rest : RestPlacement) (cause : EventCause)
  /-- Choose untapped permanents to tap for Escalate (CR 702.120a, Collective Effort). -/
  | chooseEscalateTap (spellId : ObjectId)
  /-- Choose cards in hand to discard for Escalate (CR 702.120a, Collective Brutality). -/
  | chooseEscalateDiscard (spellId : ObjectId)
  /-- Choose a creature or `[quality]` permanent to sacrifice for Emerge (CR 702.119a–c). -/
  | chooseEmergeSacrifice (spellId : ObjectId) (emergeOpt : EmergeOption)
  /-- CR 702.48a–b: choose a `[quality]` permanent you control at CR 601.2b to sacrifice for
  Offering at CR 601.2h (mandatory when `requiredForFlash` is true). -/
  | chooseOfferingSacrifice (spellId : ObjectId) (quality : ObjectPred) (requiredForFlash : Bool)
  /-- Choose object(s) to pay a spell's `CostItem.chooseObject` or `CostItem.reveal`
  additional cost (Close Encounter, Monstrous Emergence, Thunderherd Migration, CR 601.2h). -/
  | chooseSpellCostObject (spellId : ObjectId) (grantPriority : Bool := true) (isReveal : Bool := false)
  /-- Choose which attached Equipment to unattach at CR 601.2b before dividing damage (Captain America). -/
  | choosePreUnattach (spellId : ObjectId)
  /-- Opponent chooses cards from a revealed search (`allFound`) to move to `chosenDest` (`chosenMods`);
  the remaining found cards move to `restDest` (`restMods`) (Elemental Teachings). -/
  | finishSearchOppDest (searcher libOwner : PlayerId) (allFound : Array ObjectId)
      (chosenDest : DestZoneSpec) (chosenMods : MoveMods)
      (restDest : DestZoneSpec) (restMods : MoveMods)
      (shufflesLibrary : Bool := true) (after : Option Instruction := none) (cause : EventCause)
  /-- First phase of dual-predicate library search (e.g. Aang's Journey kicked): after choosing up to 1 card
  matching the first filter, search for up to 1 card matching `secondPred` and move all found together. -/
  | finishSearchDual (secondPred : ObjectPred) (dest : SearchDest) (after : Option Instruction := none)
      (kind : String := "a card") (shufflesLibrary : Bool := true)
      (libraryOwner? : Option PlayerId := none)
      (exileRest : Bool := false) (searchZones : Array ZoneKind := #[.library])
      (exileForController? : Option (PlayerId × Bool) := none)
      (searcher? : Option PlayerId := none)
      (firstFound? : Option (Array ObjectId) := none)
  /-- Destined Confrontation: each player in APNAP order chooses creatures with total power ≤ `maxPower`,
  then all unchosen creatures are sacrificed simultaneously. -/
  | chooseSubsetTotalPower (maxPower : Int) (remaining : Array PlayerId)
      (chosen : Array (PlayerId × Array ObjectId)) (cause : EventCause)
  /-- CR 700.8d (*Stick Together*): each player in `remaining` (APNAP order) chooses a party from
  among creatures they control, then all players in `allPlayers` simultaneously sacrifice all
  other creatures they control. -/
  | chooseParty (allPlayers : Array PlayerId) (remaining : Array PlayerId)
      (chosen : Array (PlayerId × Array ObjectId)) (cause : EventCause)
  /-- Planetary Annihilation / Fall of the First Civilization: each player in APNAP order chooses
  `keepCount` matching permanents they control, then all other matching permanents are sacrificed
  (or destroyed when `destroyInstead` is true) simultaneously. -/
  | chooseUpToKeepThenSacrificeRest (filter : ObjectPred) (keepCount : Nat) (remaining : Array PlayerId)
      (chosen : Array (PlayerId × Array ObjectId)) (cause : EventCause)
      (destroyInstead : Bool := false) (destroyFilter? : Option ObjectPred := none)
  /-- Eumidian Wastewaker: each player in `remaining` in order chooses a matching card in hand to discard
  or a matching permanent they control to sacrifice, then all chosen actions happen simultaneously. -/
  | eachDiscardOrSacrifice (cardPred permPred : ObjectPred) (remaining : Array PlayerId)
      (chosen : Array (PlayerId × ObjectId)) (cause : EventCause)
  /-- Hollow Marauder (OTJ ruling 10732): each target opponent in APNAP order chooses a card in hand
  secretly, all chosen cards are discarded simultaneously, then `controller` draws a card for each
  target opponent who didn't discard a card matching `pred`. -/
  | eachDiscardThenDrawIfNot (controller : PlayerId) (pred : ObjectPred)
      (allTargets remaining : Array PlayerId) (chosen : Array (PlayerId × ObjectId))
      (cause : EventCause)
  /-- The Legend of Yangchen Ch I: starting with `controller`, each player chooses up to `maxPerPlayer`
  matching permanents controlled by `controller`'s opponents, then all chosen permanents are exiled simultaneously. -/
  | eachPlayerChooseExile (controller : PlayerId) (filter : ObjectPred) (maxPerPlayer : Nat)
      (remaining : Array PlayerId) (chosen : Array ObjectId) (cause : EventCause)
      (destroyInstead : Bool := false)
      (ownControlOnly : Bool := false) (exactCount : Bool := false)
      (untilSourceLeaves : Bool := false) (sourceId? : Option ObjectId := none)
      (phaseOutUnchosen : Bool := false)
  /-- Rejoin the Fight: starting with the next opponent in turn order, each opponent chooses a distinct
  matching card in `zones`, then all chosen cards return to the battlefield under `controller`'s control. -/
  | eachOpponentChooseDistinctToBattlefield (controller : PlayerId) (zones : ZoneSetSpec)
      (filter : ObjectPred) (remaining : Array PlayerId) (chosen : Array ObjectId) (cause : EventCause)
  /-- Koh, the Face Stealer: choose a creature card exiled with `sourceId` and store it in `sourceId.linkedObjects`. -/
  | chooseLinkedExileObject (sourceId : ObjectId)
  /-- Resolution-time Waterbend tapping step (e.g. Waterbending Lesson "unless you waterbend {2}"):
  tap up to `maxTaps` untapped artifacts/creatures to reduce generic mana in `cost`, then pay remaining mana
  and run `onPaid` (or `onDeclined` if declined/unpayable). -/
  | waterbendResolutionTap (payer : PlayerId) (cost : ManaCost) (maxTaps : Nat)
      (onPaid : Instruction) (onDeclined : Instruction) (cause : EventCause)
  /-- Pre-game opening-hand hand-exile instruction carried out as part of a
  CR 103.6 opening-hand action (e.g. Gemstone Caverns: "If you do, exile a
  card from your hand"), then continue `remainingIds`. -/
  | openingBeginExileHand (remainingIds : Array ObjectId)
  /-- Atraxa, Grand Unifier: for each card type in `remainingTypes`, choose up to one
  card of that type from among `revealedIds` (not already in `takenIds`), move chosen
  cards to `dest`, and place the unchosen cards per `rest` (CR 300.1 / 608.2c). -/
  | takeOnePerCardType (controller : PlayerId) (remainingTypes : Array CardType)
      (revealedIds takenIds : Array ObjectId) (dest : DestZoneSpec)
      (rest : RestPlacement) (cause : EventCause)
  /-- Niv-Mizzet Reborn: for each exact two-color pair in `remainingPairs`, choose a card
  that's exactly those colors from among `revealedIds` (not already in `takenIds`), move chosen
  cards to `dest`, and place the rest per `rest`. -/
  | takeOnePerExactColorPair (controller : PlayerId) (remainingPairs : Array (Color × Color))
      (revealedIds takenIds : Array ObjectId) (dest : DestZoneSpec)
      (rest : RestPlacement) (cause : EventCause)
  /-- Nicol Bolas, Dragon-God (+1): APNAP each player in `remainingPids` chooses a card from hand
  matching `cardPred` or a permanent they control matching `permPred`, accumulating `chosenIds`;
  once all players have chosen, all chosen objects are exiled simultaneously. -/
  | eachExilesCardOrPermanent (remainingPids : Array PlayerId)
      (cardPred permPred : ObjectPred) (chosenIds : Array ObjectId) (cause : EventCause)
  /-- Simic Guildmage ({1}{U}): choose another legal permanent with the same controller as `auraId`'s
  current host, then attach `auraId` to it. -/
  | moveAuraToAnotherSameController (auraId : ObjectId) (cause : EventCause)
  /-- Multi-predicate library search of 3+ distinct card categories (e.g. Lotuslight Dancers):
  sequentially pick up to 1 card matching each predicate in `remainingPreds` without duplicates,
  then move all found cards together and shuffle once (CR 701.19). -/
  | finishSearchMulti (remainingPreds : Array ObjectPred) (foundSoFar : Array ObjectId)
      (dest : SearchDest) (after : Option Instruction := none)
      (kind : String := "a card") (shufflesLibrary : Bool := true)
      (libraryOwner? : Option PlayerId := none)
      (exileRest : Bool := false) (searchZones : Array ZoneKind := #[.library])
      (exileForController? : Option (PlayerId × Bool) := none)
      (searcher? : Option PlayerId := none)
  /-- Call the Spirit Dragons: for each color in `remainingColors`, choose a permanent matching
  `pred` of that color to receive a `kind` counter, tracking distinct permanents for `winIf?`. -/
  | putCounterPerColor (controller : PlayerId) (pred : ObjectPred) (kind : CounterKind)
      (winIf? : Option Nat) (remainingColors : Array Color) (chosenDistinct : Array ObjectId)
      (cause : EventCause) (sourceId? : Option ObjectId)
  /-- Averna, the Chaos Bloom: optionally choose a land card exiled during cascade to put onto
  the battlefield tapped before deciding whether to cast `castCard?` and bottoming `exiled`. -/
  | avernaCascadeLand (p : PlayerId) (maxMv : Nat) (cause : EventCause)
      (castCard? : Option ObjectId) (exiled : Array ObjectId)
  /-- CR 701.14 / Ezuri's Predation (ruling 8410): sequentially choose which creature in
  `remainingPool` fights `currentFixed`, accumulating `(aId, bId)` pairs before executing
  all fights simultaneously in one batch. -/
  | pairFightNext (controller : PlayerId) (fixedIsA : Bool)
      (currentFixed : ObjectId) (remainingFixed : Array ObjectId)
      (remainingPool : Array ObjectId) (chosenPairs : Array (ObjectId × ObjectId))
      (cause : EventCause)
  /-- CR 702.99a Cipher: controller may choose a creature they control to encode resolving spell card `spellId` onto, or decline to put `spellId` into its owner's graveyard. -/
  | cipherEncode (spellId : ObjectId) (finishCause : EventCause)
  /-- CR 702.154a Enlist: choose up to one nonattacking untapped creature without summoning sickness
  (or with haste) to tap for `attackerId`'s enlist ability before committing declared attackers. -/
  | enlistCreature (attackerId : ObjectId) (remainingAttackers : Array ObjectId)
      (enlistedPairs : Array (ObjectId × ObjectId))
      (declarer : PlayerId) (allIds : Array ObjectId)
      (defender : Option PlayerId) (each : Array (Option PlayerId))
      (planeswalkers : Array (Option ObjectId)) (exertAttackers : Array ObjectId)
  /-- APNAP sequential choice where each player may choose a creature they control to receive
  `amount` `kind` counters, then all chosen creatures receive their counters simultaneously,
  optionally goading creatures that received counters or preventing choosing players from
  attacking `controller` and planeswalkers they control until `controller`'s next turn. -/
  | eachPlayerMayPutCounters (controller : PlayerId) (kind : CounterKind) (amount : Nat)
      (goadChosen : Bool) (cantAttackControllerUntilNextTurn : Bool)
      (remaining : Array PlayerId) (chosen : Array (PlayerId × ObjectId)) (cause : EventCause)
  /-- Choose any number of legal other creatures `spellId` could target, pay `costPerTarget`
  for each chosen creature, and copy `spellId` targeting each chosen creature. -/
  | copyForEachChosenTarget (controller : PlayerId) (spellId : ObjectId)
      (costPerTarget : CostSpec) (cause : EventCause)
  /-- CR 702.167c (*Dinosaur Headdress*): as Equipment `eqId` becomes attached to `hostId`,
  choose an exiled creature card used to craft `eqId`; `hostId` becomes a Layer 1a copy of it
  while `eqId` remains attached to `hostId`. -/
  | chooseCraftCard (eqId hostId : ObjectId) (cause : EventCause)
  /-- CR 701.44 / LCC ruling 12416 (*Hakbal of the Surging Soul*): choose which
  remaining creature explores next, preserving `remainingPool` for subsequent
  explores after this creature finishes all of its explores (including
  *Topography Tracker* repeats). -/
  | chooseNextExplorer (remainingPool : Array ObjectId) (cause : EventCause)
  /-- CR 701.54a: Player chooses a creature they control to become their Ring-bearer
  (resuming for any `remainingPlayers` in APNAP order). -/
  | chooseRingBearer (remainingPlayers : Array PlayerId := #[])
  /-- Stonehewer Giant (rulings 13145, 13202): choose a legal creature matching `attachToMatching?`
  to attach newly searched Equipment `equipmentId` to (without targeting), then shuffle if requested. -/
  | attachFoundEquipmentToHost (equipmentId : ObjectId) (libOwner : PlayerId)
      (shufflesLibrary : Bool) (after : Option Instruction := none) (cause : EventCause)
  /-- Círdan the Shipwright (ruling 13036): in APNAP order, each player who received no votes may
  put a permanent card from their hand onto the battlefield. -/
  | eachMayPutPermanentFromHand (remaining : Array PlayerId) (cause : EventCause)
  /-- Trap the Trespassers (rulings 13184, 13186): each player in `remaining` secretly votes for
  a permanent in `candidates`; after reveal, put N `counterKind` counters on each voted permanent
  (and tap it if `tapAfter`). Each entry in `remaining` is `(voter, isOptionalExtra)`. -/
  | secretCouncilVotePermanent (controller : PlayerId) (candidates : Array ObjectId)
      (counterKind : CounterKind) (tapAfter : Bool)
      (remaining : Array (PlayerId × Bool)) (votes : Array (PlayerId × ObjectId)) (cause : EventCause)
      (isOptional : Bool := false)
  /-- Olórin's Searing Light (rulings 13073, 13100, 13235): in APNAP order each opponent chooses a
  greatest-power creature they control, then all chosen creatures are exiled simultaneously and
  (when `dealPowerDamage`) damage equal to each exiled creature's last-known power is dealt to its controller. -/
  | eachOpponentExilesGreatestPower (controller : PlayerId) (sourceId? : Option ObjectId)
      (dealPowerDamage : Bool) (remaining : Array PlayerId)
      (chosen : Array (PlayerId × ObjectId)) (cause : EventCause)
  /-- Sail into the West (ruling 13126): in turn order each player chooses up to `maxCount` cards
  from their graveyard, then all chosen cards return to their owners' hands simultaneously. -/
  | eachPlayerReturnsFromGraveyard (maxCount : Nat) (remaining : Array PlayerId)
      (chosen : Array (PlayerId × Array ObjectId)) (cause : EventCause)
  /-- Fell Beast's Shriek: in turn order each opponent chooses a matching permanent they control,
  delivering all chosen `ObjectId`s as a `StepOutcome` to the continuation interpreter. -/
  | eachOpponentChoosesPermanent (controller : PlayerId) (pred : ObjectPred)
      (remaining : Array PlayerId) (chosen : Array ObjectId) (cause : EventCause)
  /-- *The Seventh Doctor* (Gatherer ruling 13467): attacker chooses a card in hand face down;
  `defendingPlayer` then guesses whether its mana value exceeds `controller`'s artifact count. -/
  | seventhDoctorChooseCard (controller defendingPlayer : PlayerId) (cause : EventCause)
  /-- *Caught in a Parallel Universe*: in APNAP order each player chooses a creature controlled
  by the player to their left; once all have chosen, each creates a token copy (with menace when
  `grantMenace`). -/
  | chooseLeftCreatureToCopy (grantMenace : Bool) (remaining : Array PlayerId)
      (chosen : Array (PlayerId × ObjectId)) (cause : EventCause)
  /-- *Human–Time Lord Meta-Crisis*: in APNAP order each player chooses a first creature they
  control to copy (nonlegendary), then optionally a second creature for `+1/+1` counters equal
  to its power. -/
  | metaCrisisChooseFirst (remaining : Array PlayerId)
      (chosen : Array (PlayerId × ObjectId × Option ObjectId)) (cause : EventCause)
  /-- *Human–Time Lord Meta-Crisis*: optional second creature choice for the current player
  (after choosing `firstId`), before advancing to `remaining`. -/
  | metaCrisisChooseSecond (firstId : ObjectId) (remaining : Array PlayerId)
      (chosen : Array (PlayerId × ObjectId × Option ObjectId)) (cause : EventCause)
deriving Inhabited, BEq

/-- Declarative specification for `ResolutionChoice.chooseObjects`. -/
structure ObjectChoiceSpec where
  candidates : Array ObjectId := #[]
  prompt : String
  policy : ObjectChoicePolicy
  defaultPick : ObjectChoiceDefault := .decline
  action : ObjectChoiceAction := .resumeInterp
  searchDisplay? : Option SearchDisplayInfo := none
  subjectPlayer? : Option PlayerId := none
  requiredLiveObject? : Option ObjectId := none
  acceptCastAlias : Bool := false
  acceptSacrificeAlias : Bool := false
  acceptDiscardAlias : Bool := false
  liveZone? : Option ZoneKind := none
  autoResolveOnSingle : Bool := false
  declineLog? : Option String := none
  requireUntapped : Bool := false
  shareLandType : Bool := false
  distinctPowers : Bool := false
  distinctManaValues : Bool := false
  minCardTypes? : Option Nat := none
deriving Inhabited, BEq

/-- Semantic handler kind for `ResolutionChoice.chooseBool`. -/
inductive BoolChoiceKind where
  /-- Resume top `TaskFrame.interp` (with optional unless-pays semantics
  or direct spell-to-counter target). -/
  | interp (isUnlessPays : Bool := false) (counterSpellId? : Option ObjectId := none)
  /-- Optional CR 701.23 search: accept opens `searchSpec`; decline opens
  `declineSpec?` (e.g., hand-only / graveyard-only) or finishes without shuffling. -/
  | maySearch (searchSpec : ObjectChoiceSpec) (declineSpec? : Option ObjectChoiceSpec := none)
      (kind : String := "a card") (searchZones : Array ZoneKind := #[.library])
  /-- Pre-game opening-hand battlefield placement (does not push a `ContinuationFrame`). -/
  | beginOnBattlefield (ids : Array ObjectId)
  /-- Pre-game opening-hand reveal that creates a first-upkeep delayed trigger (Devourer of Destiny). -/
  | revealOpeningHandUpkeepLook (ids : Array ObjectId) (lookCount keepTopCount : Nat)
  /-- Explore (CR 701.44a): put revealed top card `cardId` into graveyard on accept. -/
  | exploreGraveyard (cardId : ObjectId) (cause? : Option EventCause := none)
  /-- Gathering Stone: if you didn't put the looked-at card into hand, you may put it into graveyard. -/
  | optionalGraveyard (cardId : ObjectId) (cause? : Option EventCause := none)
  /-- Kenessos, Priest of Thassa: if you didn't put the looked-at card onto the battlefield,
  you may put it on the bottom of your library. -/
  | optionalBottom (cardId : ObjectId) (cause? : Option EventCause := none)
  /-- Opponent pile choice for Riddles in the Dark (CR 800.4h redirects if opponent leaves). -/
  | riddlesChoosePile (controller : PlayerId) (faceUp faceDown : Array ObjectId)
  /-- CR 107.4f Phyrexian mana payment choice during proposal (`accept` = pay 2 life, `decline` = pay `{color}` / `{a/b}` / `{C}`). -/
  | phyrexian (color : Color)
  | phyrexianHybrid (a b : Color)
  | phyrexianColorless
  /-- Static life-for-colored-mana substitution during proposal (e.g. K'rrik, Son of Yawgmoth;
  `accept` = pay `lifeAmount` life instead of `{color}`, `decline` = keep symbol in `cost` and advance cursor). -/
  | colorLifeSubstitute (color : Color) (lifeAmount : Nat) (cursor : Nat)
  /-- CR 702.144a Demonstrate choice: accept to copy `spellId` (and choose an opponent to also copy it). -/
  | demonstrateCopy (spellId : ObjectId)
  /-- Lim-Dûl's Vault (Gatherer 2007-09-16): accept to pay `lifeCost` life, put `topIds` on bottom in any order,
  and look at the next `lookCount` cards; decline to shuffle the rest of library and put `topIds` on top in any order. -/
  | limDulsVault (player : PlayerId) (topIds : Array ObjectId) (lookCount : Nat) (lifeCost : Nat)
      (cause : EventCause)
deriving Inhabited, BEq

/-- Target of a `OptionChoiceKind.mode` choice. -/
inductive ModeChoiceTarget where
  /-- Resume top `TaskFrame.interp`'s `InterpCont.chooseBranch` (or direct top/bottom
  library placement when `isLibrary` and `cardId?` are set without an enclosing branch). -/
  | interp (isLibrary : Bool := false) (topLabel : String := "top")
      (cardId? : Option ObjectId := none) (recordDilemma : Bool := false)
      (defaultIdx : Nat := 0) (subjectPlayer? : Option PlayerId := none)
  /-- Choose between `minTotal` and `maxTotal` distinct modes total for modal
  triggered ability `objectId` being put on stack (CR 603.3c / 700.2). -/
  | stackTrigger (objectId : ObjectId) (minTotal maxTotal : Nat) (chosen : Array Nat := #[])
  /-- Choose an unused mode for `objectId` as it is put on stack (CR 603.3c / 700.2b,g). -/
  | stackTriggerUnused (objectId : ObjectId) (sourceId : Option ObjectId) (lifetime : Bool)
  /-- CR 614.6 draw replacement: choose land (0), nonland (1), or decline if `optional`. -/
  | replaceDraw (optional : Bool) (applied : Array ReplacementId)
      (firstOfYourDrawStep : Bool) (origCause : Option EventCause := none)
      (replacedCause : Option EventCause := none)
  /-- CR 713.8 / BRO ruling 16228: owner chooses the relative order of a melded permanent's
  two front-face cards when put on the top, bottom, or offset of their library
  (`0` = `cardAName` closer to top, `1` = `cardBName` closer to top). -/
  | meldLibraryOrder (permId : ObjectId) (cardAName cardBName : String)
deriving Inhabited, BEq

/-- Human-readable mode-selection prompt for `ModeChoiceTarget.stackTrigger`. -/
def ModeChoiceTarget.triggerModePrompt (minTotal maxTotal chosenCount : Nat) : String :=
  let need := minTotal - chosenCount
  let rem := maxTotal - chosenCount
  if need == 0 then
    s!"choose up to {rem} mode(s), or decline to finish"
  else if need == rem then
    if need == 1 then "choose a mode"
    else if need == 2 then "choose two modes"
    else s!"choose {need} modes"
  else
    s!"choose {need} to {rem} modes"

/-- Additional mana-production metadata carried on `OptionChoiceKind.color` when
adding mana (`manaLeft > 0`), preserving options, per-pick quantity, riders,
duration, self-damage, and attribution across interactive color/type choices. -/
structure ManaAddChoiceSpec where
  options : Array ManaType := anyColorMana
  perPick : Nat := 1
  riders : Array SpellRiderSpec := #[]
  dontLoseUntilEot : Bool := false
  dontLoseUntilEndOfCombat : Bool := false
  damageYou : Nat := 0
  sourceId : Option ObjectId := none
  cause? : Option EventCause := none
  /-- When `manaLeft == 0`, allow choosing colorless (`.decline`, `.mode 5`, or `.name "colorless"`)
  in addition to the five colors (e.g. Giver of Runes). -/
  allowColorless : Bool := false
  /-- When true (`ManaOutput.distinctColors`, Firemind Vessel / Interplanar Beacon), each chosen color
  is removed from `options` for subsequent picks so all produced mana are of different colors. -/
  distinctColors : Bool := false
deriving Inhabited, BEq

/-- Counter modification choice mode for `OptionChoiceKind.counterModify` (CR 122.1). -/
inductive CounterChoiceMode where
  /-- Choose between `lo` and `hi` counters to remove from `targetId` (accumulated in `chosen`
  and committed simultaneously via `recordRemoveCountersMulti` when done or declined). -/
  | removeCounters (lo hi : Nat) (chosen : Array CounterKind) (cause : EventCause)
  /-- Choose a counter kind on `targetId` and put another counter of that kind on it. -/
  | putAnother (cause : EventCause)
  /-- Choose one counter kind from `kinds` and put one counter of that kind on `targetId` (e.g. Reluctant Role Model). -/
  | putChoice (cause : EventCause)
  /-- Choose `0..maxCount` counters of `kind` to move from `targetId` onto `destId`
  (e.g. Forgotten Ancient, Resourceful Defense), continuing with `remainingKinds` if non-empty. -/
  | moveCountersTo (destId : ObjectId) (kind : CounterKind) (maxCount : Nat) (cause : EventCause)
      (remainingKinds : Array CounterKind := #[])
      (remainingSources : Array ObjectId := #[])
      (sourceKindFilter? : Option CounterKind := none)
      (minTotal : Nat := 0) (movedSoFar : Nat := 0)
  /-- Choose one counter kind on `targetId` and move one counter of that kind onto `destId` (`Nesting Grounds`, CR 122.5). -/
  | moveOneAnyTo (destId : ObjectId) (cause : EventCause)
  /-- Choose `0..maxCount` counters of `kind` to put on `targetId` (e.g. Esper Terra `"put up to three lore counters on it"`). -/
  | putUpTo (kind : CounterKind) (maxCount : Nat) (cause : EventCause)
deriving Inhabited, BEq

/-- Semantic kind for `ResolutionChoice.chooseOption`. -/
inductive OptionChoiceKind where
  | mode (target : ModeChoiceTarget) (available : Array Nat := #[])
      (prompt : String := "choose one")
  | subtype (types : Array CardSubtype) (mustBeInList : Bool := false)
      (prompt : String := "choose a creature type") (writeToBuddyList : Bool := false)
      (secretOnSource? : Option (ObjectId × PlayerId) := none)
      (noteOnSource? : Option ObjectId := none)
      (setChosenOnSource? : Option ObjectId := none)
  /-- *Gollum, Scheming Guide*: `owner` chooses land (0) or nonland (1); then an opponent
  from `opponents` guesses whether the top card of `owner`'s library is that kind. -/
  | gollumChooseKind (owner : PlayerId) (opponents : Array PlayerId)
  /-- *Gollum, Scheming Guide* (CR 608.2d multiplayer): when `owner` has multiple living
  opponents, `owner` chooses which opponent from `opponents` guesses. -/
  | gollumChooseOpponent (owner : PlayerId) (chosenIsLand : Bool) (opponents : Array PlayerId)
  /-- *Gollum, Scheming Guide*: opponent guesses whether the top card of `owner`'s library
  is the chosen kind (`0` = yes, `1` = no). -/
  | gollumOppGuess (owner : PlayerId) (chosenIsLand : Bool)
  /-- Optional `{0}` first-equip alternative cost (*Forge Anew*, *Kíli the Resourceful*,
  CR 118.9 / 601.2b): `0` / accept chooses `freeCost` (bypassing printed nonmana equip costs),
  `1` / decline chooses the full printed equip cost (`normalCost` + `printedCost`). -/
  | equipFreeAlt (normalCost : ManaCost) (freeCost : ManaCost)
      (printedCost : CostSpec := {})
  /-- Choose a card type from `options` (CR 205.2a / Winding Way). -/
  | cardType (options : Array CardType) (prompt : String := "choose a card type")
  | parity (prompt : String := "choose even (0) or odd (1)")
  | keyword (objectId : ObjectId) (options : Array KeywordAbility)
      (prompt : String := "choose a keyword")
  | player (players : Array PlayerId) (requiredLiveObject? : Option ObjectId := none)
      (prompt : String := "choose a player")
  /-- As-transforms opponent choice (CR 701.27, e.g. Shinryu, Transcendent Rival). -/
  | chooseTransformOpponent (permId : ObjectId) (opponents : Array PlayerId)
  | color (manaLeft : Nat := 0) (restriction : Option ManaSpendRestriction := none)
      (prompt : String := "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green")
      (addSpec : ManaAddChoiceSpec := {})
  | counterKind (targetId : ObjectId) (kinds : Array CounterKind)
      (remainingIds : Array ObjectId) (chosen : Array (ObjectId × CounterKind))
      (pick : CostPick) (sourceId : Option ObjectId := none) (nextInstr? : Option Instruction := none)
      (restPicks : Array CostPick := #[]) (paidTimes : Nat := 1) (canDecline : Bool := true)
  | counterModify (targetId : ObjectId) (kinds : Array CounterKind) (mode : CounterChoiceMode)
  | attackTarget (remaining : Array ObjectId) (optional : Bool := true)
      (cause : Option EventCause := none)
  /-- CR 702.132a Assist: caster chooses another player to help pay generic mana, or declines. -/
  | assistPlayer (candidates : Array PlayerId)
  /-- CR 601.2c (Diaochan, Artful Beauty): ability controller chooses which opponent chooses the next target. -/
  | targetChooser (candidates : Array PlayerId)
  /-- CR 702.132a Assist: chosen helper's mana-ability window, before the caster's CR 601.2g window. -/
  | assistManaWindow
  /-- CR 509.1d–f: locked per-controller blocking tax payment & mana-ability window after declaring
  blockers (`declarer` submitted `assignments`; current player owes `tax`, followed by `remainingTaxes`). -/
  | payBlockTax (declarer : PlayerId) (assignments : Array (ObjectId × ObjectId))
      (tax : Nat) (remainingTaxes : Array (PlayerId × Nat)) (restQueue : Array PlayerId)
  /-- CR 702.132a Assist: after both players' mana-ability windows finish, chosen helper pays `0..maxGeneric` generic mana before the caster pays the remaining cost. -/
  | assistPay (maxGeneric : Nat)
  /-- Secret number bid (Itazura, Lingering Wick; Wheel of Misfortune when `trackAllExtremes := true`). -/
  | secretBid (remaining : Array PlayerId) (bids : Array (PlayerId × Nat)) (controller : PlayerId)
      (trackAllExtremes : Bool := false)
  /-- Tie-breaker for `secretBid`: controller chooses one opponent among those tied for `winningBid`. -/
  | secretBidWinner (tied : Array PlayerId) (winningBid : Nat)
  /-- CR 702.144a Demonstrate: choose an opponent to also copy `spellId`. -/
  | demonstrateOpponent (spellId : ObjectId) (opponents : Array PlayerId)
  /-- CR 303.4d (The Unluckiest Planeswalker): choose a legal player to attach `auraId` to,
  carrying the evaluated `candidatePool` across `remainingAuras`. -/
  | attachAuraToPlayer (auraId : ObjectId) (opponents : Array PlayerId)
      (remainingAuras : Array ObjectId) (candidatePool : Array PlayerId)
  /-- CR 702.34a: choose which flashback cost to pay when a card has multiple instances of flashback. -/
  | flashbackCost (options : Array CostSpec)
  /-- CR 702.180a: choose which harmonize cost to pay when a card has multiple instances of harmonize. -/
  | harmonizeCost (options : Array CostSpec)
  /-- CR 701.63a Endure N: choose to put N +1/+1 counters on `targetId` (0) or create an N/N white Spirit token (1). -/
  | endure (targetId : ObjectId) (controller : PlayerId) (amount : Nat) (cause : EventCause)
  /-- CR 702.190a: choose which sneak cost to pay when a card has multiple sneak costs (e.g. Ninja Teen). -/
  | sneakCost (options : Array ManaCost)
  /-- CR 702.185a: choose which warp cost to pay when a card has multiple warp costs (e.g. printed + Tannuk). -/
  | warpCost (options : Array CostSpec)
  /-- CR 118.9a / 601.2b: choose which static alternative cost to pay when multiple static alternatives apply. -/
  | staticAltCost (options : Array StaticAltCostOption)
  /-- CR 702.152a: choose which blitz cost to pay when a card has multiple blitz costs. -/
  | blitzCost (options : Array CostSpec)
  /-- CR 702.109a / 601.2b: choose which dash cost to pay when a card has multiple dash costs. -/
  | dashCost (options : Array CostSpec)
  /-- CR 702.162a / 601.2b: choose which More Than Meets the Eye cost to pay when a card has multiple instances. -/
  | moreThanMeetsTheEyeCost (options : Array CostSpec)
  /-- CR 702.137a / 601.2b: choose which spectacle cost to pay when a card has multiple spectacle costs. -/
  | spectacleCost (options : Array CostSpec)
  /-- CR 702.173a / 601.2b: choose which freerunning cost to pay when a card has multiple freerunning costs. -/
  | freerunningCost (options : Array CostSpec)
  /-- CR 702.117a / 601.2b: choose which surge cost to pay when a card has multiple surge costs. -/
  | surgeCost (options : Array CostSpec)
  /-- CR 702.76a / 601.2b: choose which prowl cost to pay when a card has multiple prowl costs. -/
  | prowlCost (options : Array CostSpec)
  /-- CR 702.170a / 116.2k (Fblthp ruling 10618): choose which plot cost to pay when plotting
  `cardId` offers multiple distinct plot costs (e.g. printed plot cost vs. Fblthp's mana-cost plot). -/
  | plotCost (cardId : ObjectId) (options : Array (ManaCost × Nat))
  /-- CR 601.2b / 118.9a: choose which graveyard permission/cost to apply when multiple permissions overlap. -/
  | graveyardCastPermission (options : Array GyCastOption)
  /-- CR 119.4 (Necrodominance): choose an amount of life `0..maxLife` to pay. -/
  | payLifeAmount (maxLife : Nat) (prompt : String := "choose how much life to pay")
  /-- CR 107.14 / 118.3 (Pia Nalaar, Rampaging Aetherhood, Territorial Aetherkite):
  choose `0` (decline) or `minAmt..maxAmt` counters of `kind` to pay. -/
  | payPlayerCounters (kind : CounterKind) (minAmt maxAmt : Nat)
      (prompt : String := "choose how many counters to pay")
  /-- CR 107.3a / 608.2d (e.g. Tester of the Tangential; Leyline Tyrant when `anyManaColor? = some c`;
  Well of Lost Dreams when `maxX? = some cap`):
  choose a value for X (`≤ cap` when `maxX? = some cap`) and pay `mc.substituteX x` (or X mana of `c`), or decline. -/
  | payManaX (mc : ManaCost) (prompt : String := "choose X to pay, or decline")
      (anyManaColor? : Option Color := none) (maxX? : Option Nat := none)
  /-- CR 701.59 (Incinerator of the Guilty): choose X (`0..maxMv`) to collect evidence X, or decline. -/
  | collectEvidenceX (maxMv : Nat) (prompt : String := "choose X to collect evidence, or decline")
  /-- Choose an integer in `[lo, hi]` during resolution (e.g. Expel the Interlopers). -/
  | numberRange (lo hi : Nat) (prompt : String := "choose a number")
  /-- CR 707.13 (Garth One-Eye): choose a card name not yet chosen on `sourceId`. -/
  | chooseNamedCopyCard (sourceId : ObjectId) (options : Array NamedCopyCard)
  /-- CR 201.4 (The Clone Saga Ch III, Petrified Hamlet, Day of the Moon, Psychic Paper):
  choose a card name during resolution or as an Equipment becomes attached. -/
  | cardName (sourceId? : Option ObjectId := none) (prompt : String := "choose a card name")
      (landsOnly : Bool := false) (creaturesOnly : Bool := false)
      (appendChosenName : Bool := false) (thenChooseCreatureType : Bool := false)
  /-- Choose whether to tap (0) or untap (1) permanents (e.g. Elite Interceptor // Rejoinder). -/
  | tapOrUntap (objectIds : Array ObjectId) (cause : EventCause)
      (prompt : String := "choose tap (0) or untap (1)")
  /-- Choose whether to put searched card(s) into hand (0) or graveyard (1) (e.g. Dina's Guidance). -/
  | searchHandOrGraveyard (cardIds : Array ObjectId) (libOwner : PlayerId)
      (shufflesLibrary : Bool) (after : Option Instruction) (cause : EventCause)
  /-- Choose whether to put searched card(s) into hand (0) or onto the battlefield (1) (e.g. Scholar of New Horizons). -/
  | searchHandOrBattlefield (cardIds : Array ObjectId) (tapped : Bool) (libOwner : PlayerId)
      (shufflesLibrary : Bool) (after : Option Instruction) (cause : EventCause)
  /-- Snort / Ruin Grinder / Step Between Worlds (`shuffleHandGraveyard := true`, ruling 10498):
  in APNAP order, each eligible player chooses whether to discard their hand (or shuffle their hand
  and graveyard into their library) and draw `drawCount` cards; all YES players then act together. -/
  | eachMayDiscardHandAndDraw (drawCount : Nat) (remaining : Array PlayerId)
      (choseYes : Array PlayerId) (cause : EventCause) (shuffleHandGraveyard : Bool := false)
  /-- CR 121 (Arcane Denial): choose how many cards `0..maxCards` to draw. -/
  | drawUpTo (maxCards : Nat) (remaining : Array PlayerId) (cause : EventCause)
      (prompt : String := "choose how many cards to draw")
  /-- CR 601.2b / 701.4 (Hulk's Thunderclap, Hyperion's Atomic Vision): announce whether to pay
  an optional behold additional cost. -/
  | optionalBehold (quality : CardSubtype)
  /-- CR 601.2b / 701.68 (Pyrrhic Strike, Burning Curiosity, Cinder Strike, Requiting Hex):
  announce whether to pay an optional blight additional cost. -/
  | optionalBlight (amount : Nat)
  /-- CR 601.2b / 701.59 (Analyze the Pollen, Bite Down on Crime, Deadly Cover-Up, etc.):
  announce whether to pay an optional collect evidence N additional cost. -/
  | optionalCollectEvidence (amount : Nat)
  /-- CR 601.2b / 701.4 (Celestial Reunion): announce whether to choose a creature type and
  behold `count` creatures of that type as an additional cost. -/
  | optionalChooseTypeBehold (count : Nat)
  /-- CR 702.94a (Molecule Man): choose whether to reveal a drawn card for its miracle trigger. -/
  | miracleReveal (cardId : ObjectId) (cost : CostSpec)
  /-- CR 702.42a (Savage Beating): announce whether to pay an Entwine optional additional cost. -/
  | entwine (cost : CostSpec)
  /-- Remove any number (or up to `maxCount?`) of counters from among permanents
  (`Eventide's Shadow`, `Sensational Spider-Man`): each entry in `options` is a
  `(permanentId, counterKind)` with at least one unchosen counter remaining. -/
  | removeCountersAmong (options : Array (ObjectId × CounterKind))
      (chosen : Array (ObjectId × CounterKind)) (cause : EventCause)
      (maxCount? : Option Nat := none) (exactCount : Bool := false)
  /-- CR 701.30b (`Hoarder's Greed`): choose an opponent to clash with. -/
  | clashOpponent (actor : PlayerId) (opponents : Array PlayerId) (cause : EventCause)
  /-- CR 701.29a: choose an opponent whose library `actor` will fateseal `amount` cards from. -/
  | fatesealOpponent (actor : PlayerId) (opponents : Array PlayerId) (amount : Nat)
  /-- CR 701.30a/c (`Hoarder's Greed`): top/bottom placement choices in APNAP order,
  accumulating `chosenBottom` before moving all chosen cards simultaneously. -/
  | clashPlacement (remaining : Array (PlayerId × ObjectId))
      (chosenBottom : Array (PlayerId × ObjectId))
      (actor : PlayerId) (actorWon : Bool) (cause : EventCause)
      (winner? : Option PlayerId := none)
  /-- `Muldrotha, the Gravetide`: choose which permanent card type (and Muldrotha instance)
  a multi-type permanent spell cast from graveyard counts as this turn. -/
  | muldrothaType (options : Array (ObjectId × CardType))
  /-- `Aminatou's Augury` (Gatherer ruling 9024): choose which unused nonland card type slot
  a multi-type spell cast from exile counts as this turn. -/
  | auguryType (options : Array (ObjectId × CardType))
  /-- CR 119.5 / Gatherer ruling 9193 (`You Live Only Because I Will It`): assign one of
  `available` (`(donorId, originalLife)`) life totals to `targetPlayer`, stepping through
  `remainingTargets` and applying all changed life totals in a single batch so replacement
  effects and triggers see each player's gain or loss. -/
  | redistributeLife (targetPlayer : PlayerId) (available : Array (PlayerId × Int))
      (remainingTargets : Array PlayerId) (assigned : Array (PlayerId × Int))
      (cause : EventCause)
  /-- CR 601.2b / 701.67: announce whether to pay an optional waterbend additional cost. -/
  | optionalWaterbend (cost : ManaCost)
  /-- Non-targeted counter distribution at resolution (Crashing Wave: distribute `remaining` `kind`
  counters among `candidates`, accumulating per-object counts in `assigned`). -/
  | distributeCounters (kind : CounterKind) (remaining : Nat)
      (candidates : Array ObjectId) (assigned : Array (ObjectId × Nat)) (cause : EventCause)
  /-- Non-targeted damage division at resolution (Master of the Wild Hunt: `sourceId` deals
  `remaining` damage divided as chooser chooses among `candidates`, accumulating per-object
  amounts in `assigned`). -/
  | divideDamageAtResolution (sourceId : ObjectId) (srcSnap? : Option EventObject)
      (remaining : Nat) (candidates : Array ObjectId)
      (assigned : Array (ObjectId × Nat)) (cause : EventCause)
  /-- Non-targeted damage recipient choice during resolution (e.g. Vial Smasher the Fierce:
  choose between a chosen player or a planeswalker that player controls without a priority window). -/
  | damageRecipient (candidates : Array Target) (srcId? : Option ObjectId)
      (srcSnap? : Option EventObject) (amount : Nat) (cause : EventCause)
      (prompt : String := "choose a player or planeswalker")
  /-- CR 702.119a–b Emerge: choose which emerge option to pay when multiple apply. -/
  | emergeCost (options : Array EmergeOption)
  /-- CR 702.35a Madness: choose which madness cost to pay (or decline to put into graveyard). -/
  | madnessCost (cardId : ObjectId) (options : Array CostSpec) (owner : PlayerId) (cause : EventCause)
  /-- CR 702.47a Splice: choose additional spliceable cards from hand (or decline to finish splicing). -/
  | spliceCards (candidates : Array (ObjectId × CostSpec)) (chosen : Array ObjectId)
  /-- CR 310.12a / 704.5x–y Siege Battle: choose an opponent to protect `battleId`. -/
  | siegeProtector (battleId : ObjectId) (opponents : Array PlayerId) (cause : EventCause)
  /-- CR 702.175a–b Offspring: announce whether to pay offspring instance `instIdx` (`origin`)'s cost. -/
  | offspring (instIdx : Nat) (origin : OffspringOrigin) (cost : CostSpec)
  /-- CR 702.27a Buyback: announce whether to pay a buyback optional additional cost. -/
  | buyback (cost : CostSpec)
  /-- CR 702.140a Mutate: choose which mutate cost to pay when multiple apply. -/
  | mutateCost (options : Array CostSpec)
  /-- CR 702.140c / 731.1 Mutate: choose whether resolving mutating spell `spellId` merges
  over (0) or under (1) target non-Human creature `targetId`. -/
  | mutateOverOrUnder (spellId targetId : ObjectId)
  /-- Secretly choose an opponent from `opponents` and record `(chosenPlayer, secretChooser)` on `sourceId`. -/
  | secretChooseOpponent (sourceId : ObjectId) (chooser : PlayerId)
      (opponents : Array PlayerId) (cause : EventCause)
  /-- Secret council: each player in `remaining` secretly votes for another living player, then
  all votes are revealed simultaneously; each opponent takes `damagePerOppVote` per vote received
  (and each creature they control), and `controller` draws `drawPerYourVote` per vote received.
  Each entry in `remaining` is `(voter, isOptionalExtra)`. -/
  | secretCouncilVoteOtherPlayer (controller : PlayerId) (sourceId? : Option ObjectId)
      (damagePerOppVote drawPerYourVote : Nat)
      (remaining : Array (PlayerId × Bool)) (votes : Array (PlayerId × PlayerId)) (cause : EventCause)
      (isOptional : Bool := false)
  /-- Círdan the Shipwright (ruling 13036): each player in `remaining` secretly votes for any
  living player; after reveal, each player draws a card per vote received (in APNAP order), then
  each player who received 0 votes may put a permanent card from hand onto the battlefield (in APNAP order).
  Each entry in `remaining` is `(voter, isOptionalExtra)`. -/
  | secretCouncilVotePlayer (controller : PlayerId)
      (remaining : Array (PlayerId × Bool)) (votes : Array (PlayerId × PlayerId)) (cause : EventCause)
      (isOptional : Bool := false)
  /-- *The Seventh Doctor* (Gatherer ruling 13467): defending player guesses whether the chosen
  hand card `cardId`'s mana value is greater (`0`) or not greater (`1`) than the number of artifacts
  `controller` controls. -/
  | seventhDoctorGuess (controller : PlayerId) (cardId : ObjectId) (cause : EventCause)
  /-- *The Toymaker's Trap* (Gatherer ruling 13468): controller secretly chooses an unused number
  from `available` (subset of 1..5). -/
  | toymakerChooseNumber (sourceId? : Option ObjectId) (available : Array Nat)
      (opponents : Array PlayerId) (cause : EventCause)
  /-- *The Toymaker's Trap* (CR 608.2d multiplayer): controller chooses which living opponent
  from `opponents` guesses `chosenNum`. -/
  | toymakerChooseOpponent (controller : PlayerId) (sourceId? : Option ObjectId)
      (chosenNum : Nat) (opponents : Array PlayerId) (cause : EventCause)
  /-- *The Toymaker's Trap* (Gatherer ruling 13468): opponent guesses a number from 1 to 5.
  If wrong, they lose life equal to the guessed number and `controller` draws a card; if right,
  `controller` sacrifices `sourceId?`. -/
  | toymakerOppGuess (controller : PlayerId) (sourceId? : Option ObjectId)
      (chosenNum : Nat) (cause : EventCause)
  /-- *Two Streams Facility*: in APNAP order each player chooses one of `options`
  (e.g. `"green anchor"` or `"red waterfall"`), updating `Player.lastChosenAnchor`. -/
  | chooseNamedAnchor (options : Array String) (remaining : Array PlayerId) (cause : EventCause)
  /-- *Susan Foreman* (CR 614.1a / 901): look at the top two cards (`top0`, `top1`) of the planar
  deck, choose which goes on top (mode 0 = `top0`, mode 1 = `top1`) while putting the other on the
  bottom of the planar deck, then planeswalk (with `appliedSources` already applied per CR 614.5). -/
  | susanPlaneswalkOrder (top0 : ObjectId) (top1 : ObjectId) (cause : EventCause)
      (fromPlanarDie : Bool := false) (appliedSources : Array ObjectId := #[])
  /-- CR 901.9 / Ichor Elixir: player rolled `rolls` planar dice (`0` = blank, `1` = planeswalk,
  `2` = chaos) and chooses which index (`0 .. rolls.size - 1`) to ignore, repeating until
  `remainingIgnores == 0`, then executing the remaining roll(s). -/
  | ignorePlanarDieRoll (rolls : Array Nat) (remainingIgnores : Nat) (cause : EventCause)
  /-- The Pit: starting with `controller` in turn order, each player chooses `tokA` (mode 0) or
  `tokB` (mode 1); once all living players have chosen, all chosen tokens enter simultaneously. -/
  | thePitTokenChoice (controller : PlayerId) (tokA tokB : TokenSpec)
      (currentPlayer : PlayerId) (remainingPlayers : Array PlayerId)
      (chosen : Array (PlayerId × Bool)) (cause : EventCause)
  /-- Secret binary choice by each opponent (e.g. silence vs. snitch): reveal all choices simultaneously
  and deal `dmgAllA` (all A), `dmgAllB` (all B), or `dmgMixedA` (to A choosers in mixed case). -/
  | secretBinaryChoiceDamage (controller : PlayerId) (sourceId? : Option ObjectId)
      (optA optB : String) (dmgAllA dmgAllB dmgMixedA : Nat)
      (remaining : Array PlayerId) (choices : Array (PlayerId × Bool)) (cause : EventCause)
  /-- Optional extra-surveil replacement (e.g. Enhanced Surveillance): accept (+bonus) or decline (+0)
  for each remaining bonus before surveilling `baseN + chosenExtra`. -/
  | extraSurveil (player : PlayerId) (baseN : Nat)
      (remainingBonuses : Array Nat) (chosenExtra : Nat)
  /-- Choose land (0) or nonland (1) during resolution (Abundant Harvest). -/
  | landOrNonland (prompt : String := "choose land (0) or nonland (1)")
  /-- Choose left (0) or right (1) during resolution (Teyo, Geometric Tactician). -/
  | leftOrRight (prompt : String := "choose left (0) or right (1)")
  /-- CR 105.4 / 903.4b (*Clara Oswald*): before the game begins, the owner of a commander
  with `RulebreakerSpec.chooseCommanderColor` must choose one of the five colors; adds that
  color to the player's `commanderColorIdentity` and installs an indefinite all-zones Layer-5
  color-setting effect (`ObjectScope.chooseColorCommander`), then continues with `remaining`
  or draws opening hands. -/
  | chooseCommanderColor (commanderId : ObjectId) (remaining : Array ObjectId)
deriving Inhabited, BEq

/-- Post-cast or decline cleanup for `ResolutionChoice.castDuringResolution`. -/
inductive ResolutionCastCleanup where
  | none
  | bottomExiledRandom (owner : PlayerId) (others : Array ObjectId)
  | bottomLookedRandom (allLooked : Array ObjectId)
  | ceaseCopy
  | multiExile (castsLeft : Nat)
  | multiFreeCopies (budget : Nat) (castsLeft : Nat)
  /-- *The Seventh Doctor* (Gatherer ruling 13467): if the controller declines to cast the
  chosen hand card without paying its mana cost, they investigate instead. -/
  | investigateOnDecline (controller : PlayerId) (cause : EventCause)
deriving Inhabited, BEq

/-- Extra zone/type eligibility filter for `ResolutionChoice.castDuringResolution`. -/
inductive ResolutionCastFilter where
  | any
  | fromLibrary (owner : PlayerId)
  | fromExileNonland
  | fromHandInstantOrSorcery (owner : PlayerId)
  | fromGraveyardArtifactInstantOrSorcery
deriving DecidableEq, Inhabited, BEq

/-- Castable/playable face of a card permitted during
`ResolutionChoice.castDuringResolution` (CR 601.2 / 702.37 / 709.3 / 712.8 / 715.3 /
718.3 / 721.3). `.front` represents the printed front face (spell, land, or left
half of a split card), `.splitRight` represents the right half of a split card,
and `.faceDown` represents casting the card face down via morph/disguise. -/
inductive CastFaceKind where
  | front
  | splitRight
  | faceDown
  | backFace
  | adventure
  | omen
  | prototyped
deriving DecidableEq, Inhabited, BEq

/-- Declarative specification for `ResolutionChoice.castDuringResolution`. -/
structure ResolutionCastSpec where
  eligible : Array ObjectId
  /-- Optional per-object face whitelist computed when evaluating cast-filter
  predicates across alternative faces. `none` means unrestricted (any otherwise-legal
  face); `some faces` restricts casting/playing strictly to pairs in `faces`. -/
  allowedFaces : Option (Array (ObjectId × CastFaceKind)) := none
  withoutPaying : Bool := true
  exileInstantSorceryInstead : Bool := false
  bottomOfLibraryOnGraveyard : Bool := false
  maxManaValue? : Option Int := none
  grantHasteWhileControlled : Bool := false
  grantCreatureHasteAndEndStepSacrifice : Bool := false
  onlyExplicitPerm : Bool := false
  acceptSingle : Bool := false
  defaultTryCast : Bool := true
  agentTryCast : Bool := false
  isLookedLibrary : Bool := false
  landsAllowed : Bool := false
  payLifeInsteadOfMana : Bool := false
  anyMana : Bool := false
  extraGenericCost : Nat := 0
  extraCostSpec? : Option CostSpec := none
  altCostSpec? : Option CostSpec := none
  ceaseCopiesOnFinish : Bool := false
  filter : ResolutionCastFilter := .any
  cleanup : ResolutionCastCleanup := .none
  /-- Cast the back face transformed (CR 310.12b Siege defeated). -/
  castTransformed : Bool := false
  /-- If Madness cast is declined or illegal, put the exiled card into this owner's graveyard (CR 702.35a). -/
  madnessFallbackOwner? : Option PlayerId := none
  /-- Stack spell IDs cast so far during this resolution cast prompt (e.g. Finale of Promise X ≥ 10 copying each cast spell). -/
  castSpellIds : Array ObjectId := #[]
  prompt : String := "may cast a spell"
deriving Inhabited, BEq

namespace ResolutionCastSpec

/-- Whether casting/playing `fk` of `id` is allowed by `spec.allowedFaces`
(`none` means any otherwise-legal face is allowed; `some faces` restricts strictly
to `faces`, so `some #[]` allows no face). -/
def allowsFace (spec : ResolutionCastSpec) (id : ObjectId) (fk : CastFaceKind) : Bool :=
  match spec.allowedFaces with
  | none => true
  | some faces => faces.contains (id, fk)

def exileCasts (eligible : Array ObjectId) (castsLeft : Nat) : ResolutionCastSpec :=
  { eligible
    withoutPaying := true
    defaultTryCast := false
    agentTryCast := true
    filter := .fromExileNonland
    cleanup := .multiExile castsLeft
    prompt := s!"may cast up to {castsLeft} of {eligible.size} exiled cards without paying their mana costs: choose <id>, or decline" }

def freeCopies (eligible : Array ObjectId) (budget castsLeft : Nat) : ResolutionCastSpec :=
  { eligible
    withoutPaying := true
    maxManaValue? := some (Int.ofNat budget)
    defaultTryCast := false
    agentTryCast := true
    cleanup := .multiFreeCopies budget castsLeft
    prompt := s!"may cast up to {castsLeft} copies with total mana value {budget} or less (cast or decline)" }

def suspended (cardId : ObjectId) : ResolutionCastSpec :=
  { eligible := #[cardId]
    withoutPaying := true
    grantHasteWhileControlled := true
    acceptSingle := true
    defaultTryCast := false
    agentTryCast := true
    filter := .fromExileNonland
    prompt := "may cast the suspended card without paying its mana cost (accept/cast or decline)" }

def looked (owner : PlayerId) (ids : Array ObjectId) (maxMv? : Option Int) : ResolutionCastSpec :=
  { eligible := ids
    withoutPaying := true
    maxManaValue? := maxMv?
    defaultTryCast := false
    agentTryCast := true
    isLookedLibrary := true
    filter := .fromLibrary owner
    cleanup := .bottomLookedRandom ids
    prompt :=
      match maxMv? with
      | some maxMv => s!"may cast a looked-at spell with mana value ≤ {maxMv}, or decline"
      | none => "may cast a looked-at spell without paying its mana cost, or decline" }

end ResolutionCastSpec

/-- Non-mana cost payment prompt for an active `ProposedSpell` (CR 601.2h / 602.2b / 702.122 / 702.194). -/
inductive ProposalCostKind where
  | costPicks (picks : Array CostPick) (paid : Bool := false)
  | counterKinds (picks : Array CostPick) (paid : Bool)
      (targetId : ObjectId) (kinds : Array CounterKind)
      (remainingIds : Array ObjectId) (chosen : Array (ObjectId × CounterKind))
  | crew (abilityId : ObjectId) (power : Nat)
  | zemoBoastExile (abilityId : ObjectId)
  | teamworkCreatures (need : Nat)
  | beholdQuality (quality : CardSubtype) (grantPriority : Bool := true)
  | sacrificeArtifactOrCreature
  | discardCard (filter? : Option ObjectPred := none)
  /-- CR 702.66a Delve: exile up to `maxCards` cards from graveyard to pay `{1}` each. -/
  | delve (maxCards : Nat)
  /-- Invigorate alternative cost: choose an opponent who can gain life to gain `amount` life. -/
  | havePlayerGainLife (amount : Nat) (opponents : Array PlayerId)
  /-- CR 701.67a Waterbend: tap up to `maxTaps` untapped artifacts/creatures you control to pay `{1}` each. -/
  | waterbend (maxTaps : Nat)
  /-- CR 702.180a Harmonize: optionally tap up to one untapped creature you control to reduce generic mana by its power. -/
  | harmonizeTap
deriving Inhabited, BEq

/-- Payload for `ResolutionChoice.orderObjects` when ordering the targets of multiple
copies created by a "for each other creature/permanent it could target" effect
(CR 707.10 / Agrus Kos ruling 15999). Copies are pushed in the chosen order so the
last-listed target resolves first, keeping the original underneath on the stack. -/
structure CopyTargetsOrderSpec where
  spellId : ObjectId
  copier : PlayerId
  nonlegendary : Bool := false
  enterMods? : Option EnterMods := none
  cause : EventCause
deriving Inhabited, BEq

/-- One of eight card-agnostic interactive choice primitives made while an
effect resolves or a proposal pays its non-mana costs. -/
inductive ResolutionChoice where
  /-- 1. Optional yes/no or up-to-`maxTimes` payment/decision choice. -/
  | chooseBool (prompt : String) (cost? : Option CostSpec := none) (maxTimes : Nat := 1)
      (defaultAns : BoolDefault := .decline) (kind : BoolChoiceKind := .interp)
      (sourceId : Option ObjectId := none) (guard : BoolChoiceGuard := {})
  /-- 2. Choose objects (cards/permanents) subject to `spec.policy` and run `spec.action`. -/
  | chooseObjects (spec : ObjectChoiceSpec)
  /-- 3. Order `ids` into `dest` (`onTop = false` -> first listed on bottom; `onTop = true` -> last listed on top),
  or push ordered spell/ability copies when `copyOrder?` is present. -/
  | orderObjects (ids : Array ObjectId) (dest : Zone) (prompt : String) (onTop : Bool := false)
      (copyOrder? : Option CopyTargetsOrderSpec := none)
  /-- 4. Choose a discrete option (mode, subtype, parity, keyword, player, color, counter kind, or attack target). -/
  | chooseOption (kind : OptionChoiceKind)
  /-- 5. Cast one of `spec.eligible` spells as part of resolution (CR 601.2 / 608.2g). -/
  | castDuringResolution (spec : ResolutionCastSpec)
  /-- 6. Choose new targets for stack objects in `targets` starting at `slotIdx` (CR 115.7d / 707.10c).
  When `mustChange` is true (CR 115.7a "Change the target"), at least one target must change if another legal target exists. -/
  | retargetStackObjects (targets : Array ObjectId) (slotIdx : Nat := 0)
      (staged : Array Target := #[]) (strictErrors : Bool := true) (mustChange : Bool := false)
  /-- 7. Pay a non-mana proposal cost for `sourceId` (CR 601.2h / 602.2b). -/
  | payProposalCost (sourceId : ObjectId) (kind : ProposalCostKind)
  /-- 8. Choose what each entering-attacking object in `remaining` attacks (CR 508.4). -/
  | chooseEnteringAttackTarget
      (remaining : Array EnteringAttackItem)
      (chosen : Array (EnteringAttackItem × Option AttackTarget))
      (cause : Option EventCause := none)
deriving Inhabited, BEq

/-- Core choice that must be made before priority proceeds. All resolution-time
and non-mana proposal-cost choices route through `.resolutionChoice`. -/
inductive Pending where
  | none
  | declareAttackers
  | declareBlockers
  /-- The player may activate mana abilities before paying (CR 601.2g). -/
  | activateManaAbilities (caster : PlayerId)
  /-- The player must choose a mode of a modal spell or ability (CR 601.2b). -/
  | chooseMode (caster : PlayerId)
  /-- The player must announce a value for `{X}` (CR 107.3a / 601.2b). -/
  | chooseX (caster : PlayerId)
  /-- The player must announce targets for the proposed spell (CR 601.2c). -/
  | chooseTargets (caster : PlayerId)
  /-- This player declares whether they will take a mulligan (CR 103.5). -/
  | declareMulligan (player : PlayerId)
  /-- This player puts `count` cards on the bottom after a mulligan (CR 103.5). -/
  | putOnBottom (player : PlayerId) (count : Nat)
  /-- This player is looking at the top `count` cards of their library (CR 701.22).
  `asked` is the printed scry count before capping at library size. -/
  | scry (player : PlayerId) (count : Nat) (asked : Nat := count)
  /-- This player is looking at the top `count` cards of their library to
  surveil (CR 701.25). `asked` is the printed surveil count before capping at
  library size. -/
  | surveil (player : PlayerId) (count : Nat) (asked : Nat := count)
  /-- `player` is looking at the top `count` cards of `opponent`'s library to
  fateseal (CR 701.29a). `asked` is the printed fateseal count before capping at
  `opponent`'s library size. -/
  | fateseal (player : PlayerId) (opponent : PlayerId) (count : Nat) (asked : Nat := count)
  /-- The player must announce an additional or alternative additional cost
  (CR 601.2b), before targets (CR 601.2c). -/
  | chooseAdditionalCost (player : PlayerId)
  /-- The player announces how attacking (`forAttackers`) or blocking creatures
  assign combat damage (CR 510.1c–d). -/
  | assignCombatDamage (player : PlayerId) (forAttackers : Bool)
  /-- This player chooses which of these legendary permanents with the same
  name to keep; the rest are put into their owners' graveyards (CR 704.5j). -/
  | chooseLegend (player : PlayerId) (name : String) (ids : Array ObjectId)
  /-- This player chooses the order of their waiting triggered abilities
  for the current CR 603.3b part. -/
  | chooseTriggerToStack (player : PlayerId)
  /-- Pay this ward cost or let the targeting spell or ability be countered
  (CR 702.21). `chosen` holds objects already selected for multi-object ward
  costs (e.g., Ward—Sacrifice three permanents). -/
  | payWard (player : PlayerId) (spellId : ObjectId) (cost : CostSpec)
      (chosen : Array ObjectId := #[])
  /-- Announce whether to cast the proposed spell using an alternative cost
  (Morph face-down CR 702.37a or Impending CR 702.176a; CR 601.2b / 118.9a). -/
  | chooseAlternativeCast (player : PlayerId) (choice : AlternativeCastChoice)
  /-- Announce whether to pay the optional kicker cost (CR 702.33 / 601.2b). -/
  | chooseKicker (player : PlayerId)
  /-- Announce how many times to pay a repeatable optional additional cost
  (multikicker CR 702.33c, squad CR 702.157a, or replicate CR 702.56a). -/
  | chooseRepeatableCost (player : PlayerId) (tag : ParamKeywordTag)
  /-- Announce whether to promise a gift to an opponent (CR 702.174 / 601.2b). -/
  | chooseGift (player : PlayerId)
  /-- Announce whether to pay the optional teamwork cost (CR 702.194 / 601.2b). -/
  | chooseTeamwork (player : PlayerId)
  /-- Choose any number of permanents and players with counters to
  proliferate, `remaining` more times (CR 701.34). -/
  | chooseProliferate (player : PlayerId) (remaining : Nat)
  /-- Choose any number of permanents you control with one or more time counters
  and/or suspended cards you own in exile with one or more time counters, and for
  each put or remove a time counter, `remaining` more times (CR 701.56a). -/
  | chooseTimeTravel (player : PlayerId) (remaining : Nat)
  /-- An interactive choice made while an effect resolves or a proposal pays a non-mana cost. -/
  | resolutionChoice (player : PlayerId) (choice : ResolutionChoice)
  /-- Choose which applicable replacement or prevention effect to apply next
  (CR 616.1). -/
  | chooseReplacement (player : PlayerId) (choices : Array ReplacementId)
  /-- A random event must be resolved by supplying its result (`--norandom`). -/
  | resolveRandom (req : RandomRequest)
deriving Inhabited, BEq

/-- The prompt player stored directly on `p` (`none` when `p` does not store a
player id directly, such as `.none`, `.declareAttackers`, `.declareBlockers`, or
a `.resolveRandom` without a player zone). -/
def Pending.promptPlayer? : Pending → Option PlayerId
  | .none | .declareAttackers | .declareBlockers => Option.none
  | .activateManaAbilities q
  | .chooseMode q
  | .chooseX q
  | .chooseTargets q
  | .declareMulligan q
  | .putOnBottom q _
  | .scry q ..
  | .surveil q ..
  | .fateseal q ..
  | .chooseAdditionalCost q
  | .assignCombatDamage q _
  | .chooseLegend q ..
  | .chooseTriggerToStack q
  | .payWard q ..
  | .chooseAlternativeCast q _
  | .chooseKicker q
  | .chooseRepeatableCost q _
  | .chooseGift q
  | .chooseTeamwork q
  | .chooseProliferate q _
  | .chooseTimeTravel q _
  | .resolutionChoice q _
  | .chooseReplacement q _ => some q
  | .resolveRandom (.shuffleLibrary q) => some q
  | .resolveRandom (.orderInto _ (.library q) _ _)
  | .resolveRandom (.orderInto _ (.hand q) _ _)
  | .resolveRandom (.orderInto _ (.graveyard q) _ _)
  | .resolveRandom (.orderInto _ (.outside q) _ _)
  | .resolveRandom (.orderInto _ .battlefield _ (some (q, _))) => some q
  | .resolveRandom _ => Option.none

end Mtg.Engine
