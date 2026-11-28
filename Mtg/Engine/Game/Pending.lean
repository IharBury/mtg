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
`PendingReplacement`) store `StoredEvalEnv := EvalEnvOf Unit` while live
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
deriving Repr, Inhabited, BEq

/-- Snapshot-free `EvalEnv` stored inside serializable `Pending` / `PendingReplacement`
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
  / bottom). An empty result keeps their current relative order. -/
  | orderInto (ids : Array ObjectId) (dest : Zone) (cause : Option EventCause := none)
  /-- Choose one of these objects at random. -/
  | chooseObject (ids : Array ObjectId)
  /-- Choose a natural number `0 ≤ i < n` (a coin toss is `n = 2`). -/
  | chooseIndex (n : Nat)
deriving DecidableEq, Repr, Inhabited, BEq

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
deriving DecidableEq, Repr, Inhabited, BEq

/-- Work that still belongs to a resolving effect after a `--norandom` result is
applied. The RNG path runs the same work immediately. -/
inductive AfterRandom where
  | none
  /-- Draw `n` cards for `p`. -/
  | draw (p : PlayerId) (n : Nat)
  /-- `p` gains `n` life. -/
  | gainLife (p : PlayerId) (n : Nat)
  /-- Put the chosen creature from `revealed` onto the battlefield, then the
  other revealed cards on the bottom of `controller`'s library in a random
  order (Getaway Barrel). -/
  | revealRandomCreatureThenBottom (controller : PlayerId) (revealed : Array ObjectId)
  /-- Put these cards on top of `p`'s library after shuffling. -/
  | putOnTop (p : PlayerId) (ids : Array ObjectId)
  /-- Behold `subtype`; if you do, untap `landId` (Elven Passage). -/
  | beholdUntap (p : PlayerId) (landId : ObjectId) (subtype : CardSubtype)
/-- Discard a card at random after the shuffle (Curse-Marred Demon). -/
  | discardRandom (p : PlayerId)
  /-- Resume the unified `Instruction` interpreter stashed on `ContinuationFrame.interpWait?`. -/
  | continueInterpreter (p : PlayerId)
deriving DecidableEq, Repr, Inhabited, BEq

/-- Player whose in-game library, hand, life total, or target control this
`AfterRandom` follow-up acts on, or `none` for `.none` (CR 800.4a). -/
def AfterRandom.player? : AfterRandom → Option PlayerId
  | .none => Option.none
  | .draw q _ | .gainLife q _ | .revealRandomCreatureThenBottom q _
  | .putOnTop q _ | .beholdUntap q _ _ | .discardRandom q | .continueInterpreter q => some q

/-- Where cards found by a library search go (CR 701.23). -/
inductive SearchDest where
  | battlefield (tapped : Bool)
  | hand
  | graveyard
  /-- On top of the library after shuffling. -/
  | topAfterShuffle
  /-- Exiled, linked to the source. -/
  | exileLinked (sourceId : Option ObjectId)
  /-- The first chosen card onto the battlefield tapped, the second into the
  hand (Troop of Ponies). -/
  | battlefieldTappedThenHand
  /-- Onto the battlefield tapped; you may behold a `subtype`, and if you do,
  untap it (Elven Passage). -/
  | battlefieldTappedBeholdUntap (subtype : CardSubtype)
  /-- Onto the battlefield from the hand and/or library after choosing to search
  the library; always shuffles afterward (Last Light of Durin's Day). -/
  | battlefieldFromHandOrLibrary
  /-- Onto the battlefield from the hand only after declining to search the
  library; never looks at or shuffles the library (CR 701.23). -/
  | battlefieldFromHandOnly
  /-- Into the hand, then shuffle, then discard a card at random (Curse-Marred Demon). -/
  | handThenDiscardRandom
  /-- Reveal and put into the hand, requiring all chosen cards to have
  different names (Fblthp, Knows the Way; CR 701.23). -/
  | handDistinctNames
deriving DecidableEq, Repr, Inhabited, BEq

/-- Part of an activation cost that needs the player to choose what to pay
with (CR 601.2h / 602.2b). -/
inductive CostPick where
  /-- Sacrifice another permanent of this subtype, or another creature when
  the subtype is `Creature`. -/
  | sacrificeAnotherSubtype (subtype : CardSubtype)
  | sacrificeAnotherCreature
  | sacrificeArtifact
  | sacrificeLegendaryArtifact
  | sacrificeArtifactOrCreature
  | sacrificeAnotherArtifact
  | sacrificeAnotherCreatureOrPlaneswalker
  | sacrificeAnotherCreatureOrArtifact
  | sacrificeArtifactOrLand
  | sacrificeEquipmentAttachedToSource
  /-- Sacrifice an artifact, or discard a nonland card. -/
  | sacrificeArtifactOrDiscardNonland
  | discardACard
  /-- Discard a nonland card. -/
  | discardNonland
  | discardLegendaryCard
  /-- Discard a legendary card with the same name as a legendary permanent
  you control. -/
  | discardLegendarySameName
  | exileAnotherCreatureCardFromGraveyard
  | tapUntappedCreature
  | tapTwoUntappedArtifacts
  /-- General object-choosing cost item evaluated via `EvalExpr` (CR 118 / 601.2h). -/
  | custom (item : CostItem)
deriving Repr, Inhabited, BEq

/-- How many objects `pick` takes. -/
def CostPick.count : CostPick → Nat
  | .tapTwoUntappedArtifacts => 2
  | .custom item =>
    match item with
    | .sacrifice (.count (.const n)) _
    | .discard (.count (.const n)) _
    | .exile (.count (.const n)) _ _ _
    | .putOnLibrary (.count (.const n)) _ _ _
    | .removeCounters (.count (.const n)) _ _
    | .tapObjects (.count (.const n)) _
    | .returnToHand (.count (.const n)) _ => if n > 0 then n.toNat else 1
    | _ => 1
  | _ => 1

/-- The cost phrase of `pick`, for prompts and logs. -/
def CostPick.phrase : CostPick → String
  | .sacrificeAnotherSubtype t => s!"sacrifice another {t.englishName.toLower}"
  | .sacrificeAnotherCreature => "sacrifice another creature"
  | .sacrificeArtifact => "sacrifice an artifact"
  | .sacrificeLegendaryArtifact => "sacrifice a legendary artifact"
  | .sacrificeArtifactOrCreature => "sacrifice an artifact or creature"
  | .sacrificeAnotherArtifact => "sacrifice another artifact"
  | .sacrificeAnotherCreatureOrPlaneswalker => "sacrifice another creature or planeswalker"
  | .sacrificeAnotherCreatureOrArtifact => "sacrifice another creature or artifact"
  | .sacrificeArtifactOrLand => "sacrifice an artifact or land"
  | .sacrificeEquipmentAttachedToSource => "sacrifice an Equipment attached to the source"
  | .sacrificeArtifactOrDiscardNonland => "sacrifice an artifact or discard a nonland card"
  | .discardACard => "discard a card"
  | .discardNonland => "discard a nonland card"
  | .discardLegendaryCard => "discard a legendary card"
  | .discardLegendarySameName =>
    "discard a legendary card with the same name as a legendary permanent you control"
  | .exileAnotherCreatureCardFromGraveyard => "exile another creature card from your graveyard"
  | .tapUntappedCreature => "tap an untapped creature you control"
  | .tapTwoUntappedArtifacts => "tap two untapped artifacts you control"
  | .custom item => ToOracle.toOracle { capitalize := false } item

/-- Map one `CostItem` to a `CostPick` when paying it requires choosing objects
(CR 601.2h / 602.2b). `sacrificeAnotherCreatureOrArtifact` is appended separately
by `costPicksWithSacrificeOther`. -/
def costPickOfItem? : CostItem → Option CostPick
  | .discard (.count (.const 1)) .hand => some .discardACard
  | .discard (.count (.const 1)) (.matching (.not (.hasType .land))) => some .discardNonland
  | .discard (.count (.const 1)) (.matching (.hasSupertype .legendary)) => some .discardLegendaryCard
  | .discard (.count (.const 1)) (.matching (.all #[.hasSupertype .legendary, .shares .name _])) =>
    some .discardLegendarySameName
  | .sacrifice (.count (.const 1)) (.filter (.all #[.hasSupertype .legendary, .hasType .artifact])) =>
    some .sacrificeLegendaryArtifact
  | .sacrifice (.count (.const 1)) (.filter (.hasType .artifact)) => some .sacrificeArtifact
  | .sacrifice (.count (.const 1)) (.filter (.any #[.hasType .artifact, .hasType .creature]))
  | .sacrifice (.count (.const 1)) (.filter (.any #[.hasType .creature, .hasType .artifact])) =>
    some .sacrificeArtifactOrCreature
  | .sacrifice (.count (.const 1)) (.filter (.all #[.hasSubtype (.literal .equipment), .attachedTo .this])) =>
    some .sacrificeEquipmentAttachedToSource
  | .tapObjects (.count (.const 1)) (.all #[.hasType .creature, .tapped false, .controlledBy .you]) =>
    some .tapUntappedCreature
  | .tapObjects (.count (.const 2)) (.all #[.hasType .artifact, .tapped false, .controlledBy .you]) =>
    some .tapTwoUntappedArtifacts
  | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .hasType .creature])) =>
    some .sacrificeAnotherCreature
  | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .hasSubtype (.literal sub)])) =>
    some (.sacrificeAnotherSubtype sub)
  | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .hasType .artifact])) =>
    some .sacrificeAnotherArtifact
  | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .planeswalker]])) =>
    some .sacrificeAnotherCreatureOrPlaneswalker
  | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))
  | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .artifact, .hasType .creature]])) =>
    none -- handled by `costPicksWithSacrificeOther`
  | .sacrifice (.count (.const 1)) (.filter (.any #[.hasType .artifact, .hasType .land])) =>
    some .sacrificeArtifactOrLand
  | .exile (.count (.const 1)) _ (.filter (.all #[.otherThan .this, .hasType .creature, .isKind .card])) false =>
    some .exileAnotherCreatureCardFromGraveyard
  | .or #[c1, c2] =>
    if c1 == CostSpec.sacrificeArtifact && c2 == CostSpec.discardNonland then
      some .sacrificeArtifactOrDiscardNonland
    else
      some (.custom (.or #[c1, c2]))
  | item@(.sacrifice _ (.filter _))
  | item@(.discard _ .hand)
  | item@(.discard _ (.matching _))
  | item@(.exile _ _ (.filter _) false)
  | item@(.putOnLibrary _ _ (.filter _) _)
  | item@(.removeCounters (.count _) _ (.filter _))
  | item@(.tapObjects (.count _) _)
  | item@(.returnToHand _ (.filter _))
  | item@(.or _) =>
    -- Skip `totalManaSymbolsAtLeast` (Zemo boast handled separately) and self-items.
    match item with
    | .exile (.totalManaSymbolsAtLeast _ _) _ _ _ => none
    | _ => some (.custom item)
  | _ => none

/-- Parts of `ab`'s cost the player chooses what to pay with (CR 601.2h). -/
def costPicksOf (ab : ActivatedAbility) : Array CostPick :=
  ab.cost.items.filterMap costPickOfItem?

/-- What to do with cards chosen from a looked-at, milled, or battlefield set. -/
inductive CardChoice where
  /-- Put the chosen cards into your hand. `mustOne` requires exactly one
  when any card can be chosen. -/
  | toHand (mustOne : Bool)
  /-- Put the chosen creature cards onto the battlefield. -/
  | creaturesToBattlefield
  /-- Put the chosen lands onto the battlefield tapped, then shuffle and
  gain `life` life. -/
  | landsTappedGainLife (life : Nat)
  /-- The chosen creatures are kept. Every other creature is destroyed. -/
  | keepDestroyRest
  /-- Amass `subtype` `n` onto the chosen Army. `attach` is an Equipment to
  attach afterward (Goblin Plate Mail). -/
  | amassArmy (subtype : CardSubtype) (n : Nat) (attach : Option ObjectId)
  /-- Put `n` counters of `kind` on each chosen permanent (`minCount` required when enough exist). -/
  | putCounters (kind : CounterKind) (n : Nat) (minCount : Nat := 1)
deriving DecidableEq, Repr, Inhabited, BEq

/-- How to log a permanent after it enters the battlefield via `EnteringAttackItem.card`. -/
inductive EnteringAttackLog where
  | putOntoBattlefield
  | grimReaper
  | ownerGraveyard (losesAbilitiesAndHaste : Bool)
deriving DecidableEq, Repr, Inhabited, BEq

/-- A card or token waiting for its controller to choose what it enters
attacking (CR 508.4 / ruling 181). -/
inductive EnteringAttackItem where
  | token (controller : PlayerId) (kind : TokenSpec) (tapped : Bool)
      (options : Array AttackTarget) (tokenName : Option String := none)
  | card (cardId : ObjectId) (enteringController : PlayerId)
      (effectController : PlayerId) (tapped : Bool) (returnedAsArtifact : Bool)
      (extraEntersWith : CounterBag)
      (mods : List EnterMod)
      (logKind : EnteringAttackLog) (options : Array AttackTarget)
deriving Repr, Inhabited, BEq

namespace EnteringAttackItem

/-- The player who chooses what this permanent is attacking as it enters (CR 508.4). -/
def controller : EnteringAttackItem → PlayerId
  | .token c .. => c
  | .card _ c .. => c

/-- The legal attack targets to choose from (`options.size > 1` requires a player choice). -/
def options : EnteringAttackItem → Array AttackTarget
  | .token _ _ _ opts _ => opts
  | .card _ _ _ _ _ _ _ _ opts => opts

end EnteringAttackItem

/-- A choice made while an effect resolves. The player answers with
`Action.choosePermanents` (cards or permanents), `Action.accept`, or
`Action.decline`. -/
inductive ResolutionChoice where
  /-- Choose a card from `target`'s revealed hand for them to discard: a
  nonland permanent card if `permanentOnly`, else a nonland card. -/
  | discardFromRevealedHand (target : PlayerId) (permanentOnly : Bool)
  /-- The player may discard their hand and draw `n`; `rest` choose after, and
  `accepted` players discard simultaneously in one batch once all have answered. -/
  | mayWheel (n : Nat) (rest : Array PlayerId) (accepted : Array PlayerId := #[])
  /-- You may sacrifice a planeswalker to search for one (Entrust the Spark). -/
  | maySacrificePlaneswalker
  /-- The owner of `id` puts it on top (accept) or on the bottom (decline) of
  their library; on top, they are dealt `damage`. -/
  | topOrBottomDamage (id : ObjectId) (damage : Nat) (sourceId : Option ObjectId := none)
  /-- You may exile `spellId` and four other cards named Sphinx's Approach. -/
  | sphinxsApproach (spellId : ObjectId)
  /-- You may reveal two cards with different names from outside the game. -/
  | extrapolateReveal
  /-- Choose one of `ids` for `revealer` to put into their hand. -/
  | extrapolatePick (revealer : PlayerId) (ids : Array ObjectId)
  /-- You may put one of the milled permanent cards `ids` into your hand;
  then you gain `life` life. -/
  | mayPutMilledPermanent (ids : Array ObjectId) (life : Nat)
  /-- You may do `next` (accept or decline). -/
  | mayThen (next : Instruction) (sourceId : Option ObjectId)
  /-- You may pay `{n}`; if you do, do `next`. -/
  | mayPayThen (n : Nat) (next : Instruction) (sourceId : Option ObjectId)
  /-- You may discard a card; if you do, do `next`. -/
  | mayDiscardThen (next : Instruction) (sourceId : Option ObjectId)
  /-- Discard a card (required while you have one), then do `next`. -/
  | discardThen (next : Instruction) (sourceId : Option ObjectId)
    (causeId : Option ObjectId)
  /-- Discard `n` cards, then tap and stun up to as many target creatures as
  nonland cards were discarded (Seasoned Cryomancer). -/
  | discardThenStun (n : Nat) (sourceId : Option ObjectId)
  /-- You may sacrifice a permanent with one of `types` (land, creature or planeswalker);
  if you do, do `next`. -/
  | maySacrificeThen (types : Array CardType) (next : Instruction)
    (sourceId : Option ObjectId)
  /-- You may remove a +1/+1 counter from `sourceId` (Guiding Hydra). -/
  | mayMovePlusOne (sourceId : ObjectId)
  /-- Choose a nonland card from `victim`'s revealed hand to exile, linked to
  `sourceId` (Null Summoner). -/
  | exileFromRevealedHand (victim : PlayerId) (sourceId : Option ObjectId)
  /-- Cast up to `castsLeft` of the copies `ids` with total mana value at
  most `budget` without paying their mana costs (Uldaros Theorix, Baron
  Helmut Zemo). -/
  | castCopiesFree (ids : Array ObjectId) (budget : Nat) (castsLeft : Nat)
  /-- Choose an Alliance mode of `sourceId` that hasn't been chosen this turn.
  Answered with `Action.chooseMode` (0 add {G}{G}{G}, 1 +1/+1 counters,
  2 scry 2 then draw). -/
  | allianceMode (sourceId : ObjectId) (available : Array Nat)
  /-- Choose a Gollum mode that hasn't been chosen. Answered with
  `Action.chooseMode` (0 +1/+1, 1 each opponent loses 2 and you gain 2,
  2 draw). -/
  | gollumMode (sourceId : ObjectId) (available : Array Nat)
  /-- Choose `remaining` more modes for the triggered ability `objectId`
  from its `ModalSpec` modes on the stack object. -/
  | triggerModes (objectId : ObjectId) (remaining : Nat) (chosen : Array Nat)
  /-- Choose up to `remaining` more modes for the triggered ability `objectId`;
  declining finishes mode selection with `chosen` (CR 603.3c / 700.2). -/
  | upToTriggerModes (objectId : ObjectId) (remaining : Nat) (chosen : Array Nat)
  /-- Choose an available mode for the triggered ability `objectId` as it is
  put onto the stack (CR 603.3c / 700.2b,g). -/
  | stackTriggerUnusedMode (objectId : ObjectId) (sourceId : Option ObjectId)
      (available : Array Nat) (lifetime : Bool)
  /-- Mister Hyde stack-placement mode choice for `objectId`: mode 0 (+1/+1
  counter) or mode 1 (remove a counter and draw) (CR 603.3c / 700.2b). -/
  | stackHydeMode (objectId : ObjectId)
  /-- `objectId` gains your choice of the keywords in `options` until end of
  turn. Answered with the index of an option. -/
  | chooseKeyword (objectId : ObjectId) (options : Array KeywordAbility)
  /-- Each player sacrifices a creature of their choice; `controller` creates
  a 4/4 Beast if they sacrificed one (Garruk, Veiled Butcher). `chosen` are
  sacrificed together once everyone has chosen. -/
  | sacrificeCreatureEach (controller : PlayerId) (rest : Array PlayerId)
    (chosen : Array ObjectId)
  /-- The choosing opponent picks two cards to discard; all chosen cards are
  discarded simultaneously in one batch, then `controller` draws a card for
  each opponent who didn't discard two nonland cards. -/
  | discardTwo (controller : PlayerId) (rest : Array PlayerId) (draws : Nat)
      (chosen : Array (PlayerId × Array ObjectId) := #[])
  /-- You may move all counters from `fromId` onto `toId` (The Ozolith). -/
  | mayMoveAllCounters (fromId toId : ObjectId)
  /-- Tap untapped creatures with total power `power` or more to pay the crew
  cost of `vehicleId`'s ability `abilityId` (CR 702.122). Declining cancels
  the activation. -/
  | crew (abilityId vehicleId : ObjectId) (power : Nat)
  /-- Choose what to pay `picks[0]` of the proposed activation's cost with,
  then the rest (CR 601.2h). `paid` is true once one has been paid, after
  which the activation can no longer be cancelled. -/
  | costPicks (sourceId : ObjectId) (picks : Array CostPick) (paid : Bool)
  /-- Choose which counter kind to remove from `targetId` (out of `kinds`) while
  paying a `.removeCounters _ none _` `CostPick` (CR 601.2h; TRK ruling 1158),
  then continue resolving `remainingIds` and finishing `picks` (or `nextInstr?`). -/
  | chooseCostCounterKinds (sourceId : Option ObjectId) (picks : Array CostPick)
      (paid : Bool) (targetId : ObjectId) (kinds : Array CounterKind)
      (remainingIds : Array ObjectId) (chosen : Array (ObjectId × CounterKind))
      (nextInstr? : Option Instruction := none)
  /-- You may pay `pick` (sacrifice, discard, …) as an ability of `sourceId`
  resolves; when you do, do `next`. -/
  | mayPayPickThen (pick : CostPick) (next : Instruction) (sourceId : Option ObjectId)
  /-- Choose a creature type you control. `types` are offered by index
  (Orcrist). Answered with `Action.chooseMode` or `Action.chooseName`. -/
  | chooseCreatureType (types : Array CardSubtype)
  /-- You may sacrifice another creature. If you do, the source gets +1/+1
  counters equal to that creature's power (Rhovanion Rampager). -/
  | maySacrificeAnotherCreatureForPower (sourceId : ObjectId)
  /-- You may sacrifice another creature or artifact. If you do, draw a card
  and create a Treasure (The Sackville-Bagginses). -/
  | maySacrificeAnotherForDrawTreasure (sourceId : ObjectId)
  /-- You may sacrifice `n` of `ids`. Declining pays nothing. -/
  | maySacrificeThese (n : Nat) (ids : Array ObjectId)
  /-- You may pay `symbols`. If you do, do `next` (Silvan Reveler). -/
  | mayPaySymbolsThen (symbols : Array ManaSymbol) (next : Instruction) (sourceId : ObjectId)
  /-- Choose any number of Equipment to attach to `hostId`. Declining
  attaches none (Thorin, Mountain-king). -/
  | attachAnyEquipment (hostId : ObjectId) (eligible : Array ObjectId)
  /-- Choose one of the tied least-power creatures to sacrifice. -/
  | sacrificeLeastPower (ids : Array ObjectId)
  /-- Choose the color of each of `left` more mana to add, spendable only as
  `use` allows. Answered with `Action.chooseMode` (white, blue, black, red,
  green by index). -/
  | addManaColors (left : Nat) (use : ManaSpendRestriction)
  /-- Extort: you may pay {W/B}; if you do, drain each opponent for 1. -/
  | mayPayExtort (sourceId : Option ObjectId)
  /-- You may draw `draw` cards; if you do, discard `discard` cards. -/
  | mayDrawThenDiscard (draw discard : Nat)
  /-- Each player in turn sacrifices a nontoken creature of their choice;
  `chosen` are sacrificed together at the end (The Serpent Society). -/
  | sacrificeNontokenEach (rest : Array PlayerId) (chosen : Array ObjectId)
  /-- You may create `n` tokens of `kind`. -/
  | mayCreateTokens (kind : TokenSpec) (n : Nat) (env : StoredEvalEnv := {})
  /-- You may have `objectId`'s base power and toughness become `p`/`t`
  until end of turn. -/
  | mayBecomeBasePT (objectId : ObjectId) (p t : Int)
  /-- You may reveal one of `eligible` from among the looked-at `looked` and
  put it into your hand. The rest go on the bottom at random, or in an order
  you choose when `anyOrder` is true (Avengers Tower). -/
  | mayRevealToHand (looked eligible : Array ObjectId) (anyOrder : Bool)
  /-- You may put one of `eligible` onto the battlefield (Nick Fury). The rest
  of `looked` go on the bottom in a random order. -/
  | nickFuryPut (looked eligible : Array ObjectId)
  /-- You may transform the double-faced card just put onto the battlefield,
  then the other looked-at cards go on the bottom in a random order. -/
  | nickFuryMayTransform (permanentId : ObjectId) (rest : Array ObjectId)
  /-- Put these cards on the bottom of your library. The first card is the
  bottom. Every card must be included. -/
  | orderLibraryBottom (ids : Array ObjectId)
  /-- You may cast one of these artifact, instant, or sorcery cards from your
  graveyard, paying its cost (Bilbo, Thief in the Night). An instant or
  sorcery cast this way is exiled instead of going to the graveyard. -/
  | mayCastFromGraveyard (eligible : Array ObjectId)
  /-- You may cast one of these cards. `withoutPaying` skips the mana cost.
  An instant or sorcery is exiled instead of going to the graveyard when
  `exileInstead` is set. When `maxManaValue?` is `some n`, the resulting spell's
  mana value must be `≤ n` (CR 701.57a). -/
  | mayCastCards (eligible : Array ObjectId) (withoutPaying exileInstead : Bool)
      (maxManaValue? : Option Nat := none)
  /-- Search: choose up to `count` of `eligible` (or none, CR 701.23b), send
  them to `dest`, shuffle, then do `after`. `kind` is the logged card phrase. -/
  | searchLibrary (eligible : Array ObjectId) (count : Nat) (dest : SearchDest)
    (after : Option Instruction) (kind : String)
  /-- You may search (Old Thrush). Declining does not shuffle. Accepting
  continues as `searchLibrary`. -/
  | maySearchLibrary (eligible : Array ObjectId) (count : Nat) (dest : SearchDest)
    (after : Option Instruction) (kind : String)
  /-- You may pay `cost` up to `maxTimes` times (accept pays once; a mode
  index pays that many times); when you do, `reflexive` triggers (CR 603.12). -/
  | mayPayManaForReflexive (cost : Array ManaSymbol) (maxTimes : Nat)
    (reflexive : Effect) (sourceId : Option ObjectId)
  /-- You may tap the untapped source; if you do, do `next`. -/
  | mayTapSourceThen (next : Instruction) (sourceId : ObjectId)
  /-- Choose up to `left` more different modes of Hawkeye's Trick Arrows
  (0 Net, 1 Explosive, 2 Boomerang); decline to stop. -/
  | hawkeyeModes (left : Nat) (chosen : Array Nat) (sourceId : Option ObjectId)
  /-- Discard a card, then draw a card. -/
  | discardThenDraw
  /-- Choose the black cards to exile from your graveyard to pay the boast
  ability `abilityId` of `sourceId`. Declining cancels the activation. -/
  | zemoBoastExile (abilityId sourceId : ObjectId)
  /-- Cascade: you may cast `cardId` without paying its mana cost; `others`
  and an uncast `cardId` go on the bottom in a random order (CR 702.85a). -/
  | mayCastCascade (cardId : ObjectId) (others : Array ObjectId)
  /-- Gríma: you may cast `cardId` without paying its mana cost. `others`,
  and `cardId` if it isn't cast, go on the bottom of `victim`'s library
  in a random order. -/
  | mayCastGrima (cardId : ObjectId) (others : Array ObjectId) (victim : PlayerId)
  /-- Palantír of Orthanc: this opponent may have `controller` draw a card.
  Declining mills X cards and this player loses life equal to their mana values. -/
  | palantirMayDraw (controller : PlayerId) (sourceId : ObjectId)
  /-- You may cast this copy of an exiled card without paying its mana cost.
  Declining makes the copy cease to exist (Saruman of Many Colors). -/
  | mayCastCopy (copyId : ObjectId)
  /-- You may discard your hand. If you do, draw that many cards. With an
  enduring story, `sourceId` deals that much damage to each opponent (Balin). -/
  | mayDiscardHandBalin (sourceId : Option ObjectId)
  /-- You may discard your hand. If you do, draw `n` cards (Sauron). -/
  | mayDiscardHandDrawFixed (n : Nat)
  /-- Sacrifice one creature that dealt combat damage to `controller`. The
  other opponents in `rest` choose next, then the Ring tempts `controller`
  (Witch-king of Angmar). -/
  | sacrificeDamager (ids : Array ObjectId) (rest : Array PlayerId)
    (controller : PlayerId) (chosen : Array (PlayerId × ObjectId) := #[])
  /-- You may cast one of these instant or sorcery cards from your hand
  without paying its mana cost (Gandalf, Party Guest; Glamdring). -/
  | mayCastInstantSorceryFromHand (eligible : Array ObjectId)
  /-- You may cast up to `left` more of these exiled cards without paying
  their mana costs (Doom Reigns Supreme). -/
  | mayCastUpToFromExile (eligible : Array ObjectId) (left : Nat)
  /-- You may cast this suspended card from exile without paying its mana cost;
  if cast as a creature spell, it gains haste until you lose control of the spell
  or the permanent it becomes (CR 702.62a). -/
  | mayCastSuspended (cardId : ObjectId)
  /-- Mister Hyde: choose mode 0 (+1/+1 counter) or 1 (remove a counter
  and draw). -/
  | hydeMode (sourceId : Option ObjectId)
  /-- Remove one counter from one of these creatures, then draw (Mister Hyde). -/
  | hydeRemoveCounter (ids : Array ObjectId)
  /-- You may have The Sensational She-Hulk deal `amount` damage to `target`.
  Accepting is the once-each-turn action (MSH 448). -/
  | sheHulkMayDamage (amount : Int) (target : Target) (sourceId : Option ObjectId)
  /-- You may put a +1/+1 counter on Black Widow. If you don't, you may cast
  `exiled` until end of turn. -/
  | widowMayCounter (sourceId : Option ObjectId) (exiled : Option ObjectId)
  /-- You may pay {2} to copy the nontoken artifact that entered (Ultron). -/
  | ultronMayPay (artifactId : ObjectId)
  /-- Choose a Vision mode that hasn't been chosen this turn.
  0 double strike, 1 indestructible, 2 draw. -/
  | visionMode (sourceId : ObjectId) (available : Array Nat)
  /-- You may exile the discarded card and play it until the end of your next
  turn (Moonstone). -/
  | moonstoneMayExile (cardId : ObjectId)
  /-- The owner puts `creatureId` second from the top (accept / choose top)
  or on the bottom (decline / choose bottom), then `caster` connives
  `connive` (Trickster's Stratagem). -/
  | tricksterLibrary (caster : PlayerId) (creatureId : ObjectId)
      (connive : Option ObjectId) (sourceId : Option ObjectId := none)
  /-- You may draw `n` cards. If you do, each opponent draws a card (Armor Wars). -/
  | mayDrawThenEachOpponentDraws (n : Nat)
  /-- You may put one of these Hero cards from your hand onto the battlefield.
  If you don't, draw a card (Origin of the Avengers). -/
  | mayPutHeroFromHandOrDraw (ids : Array ObjectId)
  /-- Choose even (mode 0) or odd (mode 1), then destroy each other creature
  whose mana value has that quality (Thanos). -/
  | oddOrEvenDestroy (sourceId : Option ObjectId)
  /-- Search the library as well as the graveyard (accept), or only the
  graveyard (decline), for Vision Quest. -/
  | visionQuestZones (libIds gyIds : Array ObjectId) (x : Nat)
  /-- Put one of these artifact creatures onto the battlefield with `x`
  +1/+1 counters. Shuffle afterward when `shuffle` is true. -/
  | visionQuestPick (ids : Array ObjectId) (x : Nat) (shuffle : Bool)
  /-- You may pay 2 life so creatures you control assign combat damage equal
  to their toughness (The Kingpin of Crime). -/
  | kingpinMayPay2Life
  /-- You may exile the top card of your library (Daredevil). -/
  | daredevilMayExile (sourceId : Option ObjectId)
  /-- Explore (CR 701.44a): you may put the revealed top card `cardId` of your
  library into your graveyard. Declining leaves it on top. -/
  | exploreMayGraveyard (cardId : ObjectId)
  /-- You may choose a new target for one slot of `spellId`, or decline to
  keep it. `index` walks the spell's targets (Speedball). -/
  | mayChangeSpellTarget (spellId : ObjectId) (index : Nat) (staged : Array Target := #[])
  /-- Choose a new target for the first of `copies`, or decline to keep its
  target; then the rest. -/
  | newTargetsForCopies (copies : Array ObjectId)
  /-- Choose a new target for slot `slotIdx` (`> 0`) of `copies[0]`, or decline
  to keep that slot's target; then advance to the next slot or copy (CR 707.10c). -/
  | newTargetsForCopySlot (copies : Array ObjectId) (slotIdx : Nat) (staged : Array Target := #[])
  /-- Separate `looked` into a face-up pile (the chosen cards) and a face-down
  pile (Riddles in the Dark). An empty pile is legal. -/
  | riddlesSplit (looked : Array ObjectId)
  /-- An opponent chooses the face-up pile (accept) or the face-down pile
  (decline) for `controller`'s hand. -/
  | riddlesChoosePile (controller : PlayerId) (faceUp faceDown : Array ObjectId)
  /-- Choose one creature type among `types`, then return every creature that
  isn't that type (Raise the Palisade). -/
  | palisadeCreatureType (types : Array CardSubtype)
  /-- `eligible` are this player's creature cards in hand that may be put onto
  the battlefield (Worlds Within Worlds; continuation carried by `InterpCont`). -/
  | worldsPutCreatures (eligible : Array ObjectId)
  /-- Put creature cards from `creatures` onto the battlefield. At most one
  when `anyNumber` is false (Earth's Mightiest Heroes). The rest of `looked`
  go to the graveyard. -/
  | revealPutCreatures (looked creatures : Array ObjectId) (anyNumber : Bool)
  /-- Choose up to `max` of `ids`. `purpose` says what the chosen cards do. -/
  | chooseCards (ids : Array ObjectId) (max : Nat) (purpose : CardChoice)
  /-- Choose a player tied for most life. The creature can't be blocked by
  that player's creatures this turn (The Black Gate). -/
  | blackGatePlayer (creatureId : ObjectId) (players : Array PlayerId)
  /-- You may begin the game with the first of these cards on the battlefield
  (Quicksilver). The rest are asked next. -/
  | mayBeginOnBattlefield (ids : Array ObjectId)
  /-- Choose which player, planeswalker, or battle the first of `remaining` is
  attacking as it enters the battlefield, then the rest (CR 508.4; ruling 181).
  Answered with `Action.chooseMode` (index into `options`) or
  `Action.choosePermanents` (a planeswalker or battle id in `options`). -/
  | chooseEnteringAttackTarget
      (remaining : Array EnteringAttackItem)
      (chosen : Array (EnteringAttackItem × Option AttackTarget))
      (cause : Option EventCause := none)
  /-- Choose which of the tied candidate objects (`ids`) to copy when creating
  `count` copy tokens (CR 707.2 / 707.9; e.g. tied `ObjectExpr.extremum`). -/
  | chooseTokenCopyObject
      (ids : Array ObjectId)
      (mods : Array CopyModification)
      (count : Nat)
      (tapped attacking : Bool)
      (attackingTarget : Option AttackTarget := none)
      (extraCounters : CounterBag := #[])
      (cause : Option EventCause := none)
      (sourceId : Option ObjectId := none)
      (attackTargetOptions : Array AttackTarget := #[])
  /-- Replace a draw by choosing land (mode 0), nonland (mode 1), or declining
  if `optional` to draw normally (CR 614.6 / Pavel Chekov, First Posting). -/
  | replaceDrawRevealLandOrNonland
      (optional : Bool)
      (applied : Array ReplacementId)
      (firstOfYourDrawStep : Bool)
      (origCause : Option EventCause := none)
      (replacedCause : Option EventCause := none)
  /-- Put `ids` back on top of your library in any order (last listed on top). -/
  | orderLibraryTop (ids : Array ObjectId)
  /-- Choose one of the five colors during resolution (mode 0..4 or color name). -/
  | chooseColorForStep
  /-- Reselect which player, planeswalker, or battle each attacking creature in
  `remaining` is attacking (CR 506.3b; Tuvok). -/
  | reselectAttackTarget
      (remaining : Array ObjectId)
      (optional : Bool)
      (cause : Option EventCause := none)
deriving Repr, Inhabited, BEq

/-- Choice that must be made before priority proceeds. -/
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
  /-- After `pay`, choose an artifact or creature to sacrifice
  (another, when paying an activated ability). -/
  | sacrificePermanent (player : PlayerId) (sourceId : ObjectId)
  /-- After `pay`, discard a card to finish paying an additional cost
  (CR 601.2h / 601.2b), e.g. Titania. -/
  | discardForAdditionalCost (player : PlayerId)
  /-- A resolved trigger requires this player to sacrifice a creature
  of their choice (e.g. Crude Bent Blade). -/
  | sacrificeCreature (player : PlayerId)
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
  /-- This player may discard a card; if they do, they draw `drawCount` (CR 701.9). -/
  | mayDiscardDraw (player : PlayerId) (drawCount : Nat)
  /-- The player must announce an additional or alternative additional cost
  (CR 601.2b), before targets (CR 601.2c). -/
  | chooseAdditionalCost (player : PlayerId)
  /-- This player must sacrifice a creature they control. `chosen` are
  already-selected sacrifices; `remaining` are later players in APNAP order. -/
  | chooseSacrificeCreature (player : PlayerId) (chosen : Array ObjectId)
      (remaining : Array PlayerId)
  /-- This player must discard a card. `remaining` are later opponents. -/
  | chooseDiscardCard (player : PlayerId) (remaining : Array PlayerId)
  /-- The player announces how attacking (`forAttackers`) or blocking creatures
  assign combat damage (CR 510.1c–d). -/
  | assignCombatDamage (player : PlayerId) (forAttackers : Bool)
  /-- This player chooses which of these legendary permanents with the same
  name to keep; the rest are put into their owners' graveyards (CR 704.5j). -/
  | chooseLegend (player : PlayerId) (name : String) (ids : Array ObjectId)
  /-- This player chooses the order of their waiting triggered abilities
  for the current CR 603.3b part. -/
  | chooseTriggerToStack (player : PlayerId)
  /-- You may pay `{n}` generic mana; if you do, draw a card. -/
  | mayPayGeneric (player : PlayerId) (n : Nat)
  /-- Choose one alternative of a resolution-time branch choice (`InterpCont.chooseBranch`).
  For a library top-or-bottom choice, `id` is `some permanentId` and top/bottom name
  the side. Otherwise `id` is `none`, `chooseTop` is the first alternative, and
  `chooseBottom` the second. -/
  | chooseLibraryPlacement (player : PlayerId) (id : Option ObjectId)
  /-- You may attach an Equipment you control to this creature. -/
  | mayAttachEquipment (player : PlayerId) (hostId : ObjectId)
      (sourceId : Option ObjectId := none)
  /-- You may resolve the optional branch stashed in `InterpCont.branchOnChoice`. -/
  | mayResolve (player : PlayerId)
  /-- Tap any number of untapped Humans you control; the tapped count binds
  into `stepEnv` for the following draw instruction. -/
  | tapHumans (player : PlayerId)
  /-- Pay `{n}` or let the targeted spell (`some spellId`) be countered; when
  `spellId` is `none`, `InterpCont.unlessPays` resolves on decline instead. -/
  | payOrLetCounter (player : PlayerId) (n : Nat) (spellId : Option ObjectId)
  /-- Pay this ward cost or let the targeting spell or ability be countered
  (CR 702.21). `chosen` holds objects already selected for multi-object ward
  costs (e.g., Ward—Sacrifice three permanents). -/
  | payWard (player : PlayerId) (spellId : ObjectId) (cost : CostSpec)
      (chosen : Array ObjectId := #[])
  /-- Discard a card for recruit; if it is not a land, create a Human Soldier. -/
  | recruitDiscard (player : PlayerId)
  /-- Announce whether to pay the optional kicker cost (CR 702.33 / 601.2b). -/
  | chooseKicker (player : PlayerId)
  /-- Announce how many times to pay a repeatable optional additional cost
  (multikicker CR 702.33c, squad CR 702.157a, or replicate CR 702.56a). -/
  | chooseRepeatableCost (player : PlayerId) (tag : ParamKeywordTag)
  /-- Announce whether to promise a gift to an opponent (CR 702.174 / 601.2b). -/
  | chooseGift (player : PlayerId)
  /-- Announce whether to pay the optional teamwork cost (CR 702.194 / 601.2b). -/
  | chooseTeamwork (player : PlayerId)
  /-- Choose creatures to tap for a teamwork cost (CR 702.194). -/
  | chooseTeamworkCreatures (player : PlayerId) (need : Nat)
  /-- You may sacrifice another creature to Bolg's enters instruction. -/
  | maySacrificeAnotherBolg (player : PlayerId) (bolgId : ObjectId)
  /-- You may cast one of these looked-at library cards without paying its
  mana cost as the ability resolves (Cosmic Cube; MSH 356). `maxMv` is the
  greatest power among attacking creatures you control. -/
  | mayCastFromLooked (player : PlayerId) (ids : Array ObjectId) (maxMv : Int)
  /-- You may put a land from hand onto the battlefield tapped. -/
  | mayPutLandFromHand (player : PlayerId)
  /-- The controller chooses one alternative of a resolution-time modal trigger. -/
  | chooseTriggerOr (player : PlayerId)
  /-- You may sacrifice an artifact or discard a card. If you do, draw. -/
  | maySacArtifactOrDiscard (player : PlayerId) (draw : Nat)
  /-- You may put an artifact card from your hand onto the battlefield.
  `hostId` is the creature the following step attaches it to if it is Equipment. -/
  | mayPutArtifactFromHand (player : PlayerId) (hostId : Option ObjectId)
  /-- You may have this entering Villain connive (Baron Strucker; MSH 422). -/
  | mayHaveVillainConnive (player : PlayerId) (sourceId : ObjectId) (villainId : ObjectId)
  /-- You may cast exiled `cardId` as an ability resolves, paying its costs.
  If you don't, the ability deals `damage` to each opponent (Chandra, Torch
  of Defiance). -/
  | mayCastExiledElseDamage (player : PlayerId) (cardId : ObjectId) (damage : Nat)
      (sourceId : Option ObjectId := none)
      (maxManaValue? : Option Nat := none)
  /-- Choose any number of permanents and players with counters to
  proliferate, `remaining` more times (CR 701.34; Tam, the Possibility). -/
  | chooseProliferate (player : PlayerId) (remaining : Nat)
  /-- An interactive choice made while an effect resolves. -/
  | resolutionChoice (player : PlayerId) (choice : ResolutionChoice)
  /-- Choose which applicable replacement or prevention effect to apply next
  (CR 616.1). -/
  | chooseReplacement (player : PlayerId) (choices : Array ReplacementId)
  /-- A random event must be resolved by supplying its result (`--norandom`). -/
  | resolveRandom (req : RandomRequest)
deriving Repr, Inhabited, BEq

/-- The prompt player stored directly on `p` (`none` when `p` does not store a
player id directly, such as `.none`, `.declareAttackers`, `.declareBlockers`, or
a `.resolveRandom` without a player zone). -/
def Pending.promptPlayer? : Pending → Option PlayerId
  | .none | .declareAttackers | .declareBlockers => Option.none
  | .activateManaAbilities q
  | .chooseMode q
  | .chooseX q
  | .chooseTargets q
  | .sacrificePermanent q _
  | .discardForAdditionalCost q
  | .sacrificeCreature q
  | .declareMulligan q
  | .putOnBottom q _
  | .scry q ..
  | .surveil q ..
  | .mayDiscardDraw q _
  | .chooseAdditionalCost q
  | .chooseSacrificeCreature q ..
  | .chooseDiscardCard q _
  | .assignCombatDamage q _
  | .chooseLegend q ..
  | .chooseTriggerToStack q
  | .mayPayGeneric q _
  | .chooseLibraryPlacement q _
  | .mayAttachEquipment q ..
  | .mayResolve q
  | .tapHumans q
  | .payOrLetCounter q ..
  | .payWard q ..
  | .recruitDiscard q
  | .chooseKicker q
  | .chooseRepeatableCost q _
  | .chooseGift q
  | .chooseTeamwork q
  | .chooseTeamworkCreatures q _
  | .maySacrificeAnotherBolg q _
  | .mayCastFromLooked q ..
  | .mayPutLandFromHand q
  | .chooseTriggerOr q
  | .maySacArtifactOrDiscard q _
  | .mayPutArtifactFromHand q _
  | .mayHaveVillainConnive q ..
  | .mayCastExiledElseDamage q ..
  | .chooseProliferate q _
  | .resolutionChoice q _
  | .chooseReplacement q _ => some q
  | .resolveRandom (.shuffleLibrary q) => some q
  | .resolveRandom (.orderInto _ (.library q) _)
  | .resolveRandom (.orderInto _ (.hand q) _)
  | .resolveRandom (.orderInto _ (.graveyard q) _)
  | .resolveRandom (.orderInto _ (.outside q) _) => some q
  | .resolveRandom _ => Option.none

end Mtg.Engine
