import Mtg.Engine.Card.ExprTypes

/-!
# Pure Expression Algebra (Layer 1 — CR 107, 109.3, 113, 400.7, 608.2c/h, 611.2)

Pure, side-effect-free expression ASTs evaluated over `(Game, EvalEnv)` (and
`GameSnapshot` / `EventObject` for CR 603.10 / 608.2h last-known information),
anchored to the 6 November 2026 Comprehensive Rules:

- Leaf enums and operators live in `Mtg.Engine.Card.ExprTypes`
- `PlayerFilter` / `PlayerPred` / `PlayerExpr`
- `ObjectHistoryPred` / `ObjectPred` / `ObjectFilter` / `ObjectExpr`
- `ValueExpr`, `LibraryPosSpec`, `EventPattern`, `EventHistoryPred`, `Condition`, `DurationExpr`
- Derived functorial Layer 3 `HasTextChange` instances (CR 612.2 / 613.1c)
Total `ExprFold`/`ExprTransform` traversals live in `Mtg.Engine.Card.ExprTraverse`,
and `PrintCtx`/`ToOracle` canonical printers live in `Mtg.Engine.Card.ExprPrint`.

Every `inductive` in this module stays under `< 100` constructors (`< 42%` of the
Lean 4 C runtime `LeanMaxCtorTag = 243` ceiling).
-/

namespace Mtg.Engine

mutual

/-- Player relation paired with a player predicate (CR 102 / 810). -/
structure PlayerFilter where
  relation : PlayerRelation
  pred : PlayerPred

/-- Predicate over a player (`PlayerFilter`, `PlayerExpr.matching`, `Condition.playerPred`). -/
inductive PlayerPred where
  | any
  | all (preds : Array PlayerPred)
  | anyOf (preds : Array PlayerPred)
  | not (pred : PlayerPred)
  | hasDesignation (d : PlayerDesignation)
  | isMonarch
  | isActivePlayer
  | isDefendingPlayer
  | metric (m : PlayerMetric) (op : CmpOp) (rhs : ValueExpr)
  | controls (filter : ObjectFilter) (minCount : ValueExpr)
  | controlsMoreThan (who : PlayerExpr) (pred : ObjectPred)
  | isSeat (idx : Nat)
  | thatPlayer
  | matchesExpr (who : PlayerExpr)
  /-- Player has the most life or is tied for most life among all players in the game
  (CR 702.105a Dethrone). -/
  | mostLife
  | mostLifeAmongOpponents
  | moreLifeThanAnotherOpponent
  | lifeLeHalfStarting (strict : Bool := false)
  /-- Player chosen on the source permanent (CR 614.12 / 607.2d, e.g. Shinryu, Transcendent Rival). -/
  | isChosenPlayer
  /-- Player has a full party: controls four distinct creatures that fill Cleric, Rogue, Warrior,
  and Wizard (CR 700.8b). -/
  | hasFullParty
  /-- Player was dealt damage (or combat damage when `combatOnly`) this turn by at least
  `minDistinctSources` distinct source(s) matching `sourcePred?` (when `none`, any source;
  e.g. Estinien Varlineau, Admiral Beckett Brass). -/
  | wasDealtDamageThisTurn (combatOnly : Bool := false) (sourcePred? : Option ObjectPred)
      (minDistinctSources : Nat := 1)
  /-- Opponent that this creature didn't attack during controller's last combat (Territorial Hellkite). -/
  | notAttackedByThisLastCombat
  /-- Player's speed is strictly greater than each other player's speed (Spikeshell Harrier). -/
  | highestSpeedStrict
  /-- Player is an opponent of `who` (CR 102.2 / 810, e.g. Oath of Druids). -/
  | isOpponentOf (who : PlayerExpr)
  /-- Player was the starting player of the game (CR 103.2, e.g. Forsaken Crossroads). -/
  | isStartingPlayer
  /-- MB2 Knight of Lost Causes: at any point this turn, an opponent had ≥10 more life,
  controlled ≥3 more creatures, or had ≥3 more cards in hand than this player. -/
  | isWayBehind
  /-- MB2 Creepy Crawler: a Horror, Nightmare, enchantment, or face-down creature you control
  entered the battlefield or attacked this opponent this turn. -/
  | isAfraidOfYou
  /-- Player controls the most (or is tied for the most) permanents matching `pred` among all
  living players (e.g. No Witnesses). -/
  | controlsMost (pred : ObjectPred)
  /-- Player is currently being attacked directly by one or more attacking creatures
  (CR 508.5, e.g. Apothecary White, Dimir Strandcatcher, Suppressor Skyguard; excludes
  creatures attacking planeswalkers or battles that player controls/protects). -/
  | beingAttacked
  /-- Player is the opponent secretly chosen on the source permanent (Stalking Leonin). -/
  | isSecretChosenPlayer
  /-- Player declared one or more attackers targeting you or a planeswalker you control this turn
  (Sandswirl Wanderglyph; excludes battles and creatures entering attacking without being declared). -/
  | attackedYouOrPlaneswalkerThisTurn
  /-- Player declared one or more attackers targeting you directly this turn
  (Faramir, Prince of Ithilien; excludes planeswalkers and battles per ruling 12829). -/
  | attackedYouThisTurn
  /-- Player was dealt combat damage at any time this game by a source matching `sourcePred`
  (regardless of who controlled that source; CR 120 / Gollum, Obsessed Stalker ruling 13077). -/
  | wasDealtCombatDamageThisGameBy (sourcePred : ObjectPred)
  /-- Player currently has at least one attacking creature attacking you directly
  (excludes planeswalkers/battles; CR 508.5 / Mirkwood Trapper ruling 13101). -/
  | attackingYouDirectly
  /-- In the triggering vote event (`triggerVotes`), this player cast at least one vote for
  a choice that you also voted for (CR 701.38 / Erestor of the Council, Model of Unity). -/
  | votedForYourChoice
  /-- In the triggering vote event (`triggerVotes`), this player cast at least one vote for
  a choice that you did not vote for (CR 701.38 / Erestor of the Council ruling 13112). -/
  | votedAgainstYourChoice
  /-- Player has strictly more life than each other living player (no ties; Wild Dogs). -/
  | strictlyMostLife
  /-- Player cast a spell or put a nontoken permanent onto the battlefield during their most
  recent finished turn (Arboria; false if they haven't had a turn yet). -/
  | castOrPutNontokenDuringLastTurn
  /-- Player's last chosen named anchor equals `anchor` (Two Streams Facility). -/
  | lastChoseAnchor (anchor : String)

/-- Pure expression evaluating to zero, one, or more players (14 constructors). -/
inductive PlayerExpr where
  | you
  | activePlayer
  /-- The attacking player during combat (in 2HG, any player on the attacking team; Contested Game Ball). -/
  | attackingPlayer
  | defendingPlayer
  | monarch
  /-- The living player immediately to the right of `of` (previous in clockwise turn order;
  CR 800.5 / Hithlain Rope rulings 13166, 13168). -/
  | playerToRight (of : PlayerExpr)
  /-- The living player immediately to the left of `of` (next in clockwise turn order;
  CR 800.5 / Bowie Base One, Caught in a Parallel Universe). -/
  | playerToLeft (of : PlayerExpr)
  | target (slot : Nat := 0)
  /-- All announced player targets across slots (e.g. Officious Interrogation). -/
  | allTargets
  /-- Target player at `slot`, or controller of target permanent at `slot` (e.g. Chain Lightning). -/
  | targetOrController (slot : Nat := 0)
  | controllerOf (obj : ObjectExpr)
  | ownerOf (obj : ObjectExpr)
  | triggerPlayer (role : TriggerPlayerRole)
  | stepPlayers (v : VarId)
  | stepSecondaryPlayers (v : VarId)
  | matching (rel : PlayerRelation) (pred : PlayerPred)
  | chosenBy (chooser : PlayerExpr) (count : CountRange) (filter : PlayerFilter)
  | randomPlayer (filter : PlayerFilter)
  | enchantedPlayer
  /-- The other chosen player on a source permanent that chose two players (Sower of Discord). -/
  | otherChosenPlayer

/-- Combat role predicate for `ObjectPred.combatRole` (CR 508 / 509; 7 constructors). -/
inductive CombatRolePred where
  | attacking
  | attackingPlayer (who : PlayerExpr)
  | attackingPlayerOrPlaneswalker (who : PlayerExpr)
  /-- Attacking a battle (CR 310.8 / 508.1b, e.g. Rampaging Geoderm). -/
  | attackingBattle
  | attackingAlone
  | blocking
  | blockingAlone
  | blockingObject (attacker : ObjectExpr)
  | blockedByObject (blocker : ObjectExpr)
  | blocked
  | unblocked

/-- Target reference for `ObjectPred.targets` (CR 115). -/
inductive ObjectOrPlayerExpr where
  | object (obj : ObjectExpr)
  | player (who : PlayerExpr)
  | either (obj : ObjectExpr) (who : PlayerExpr)

/-- Damage recipient filter for `ObjectPred.dealtDamageThisTurn` and damage replacement
effects (CR 120). -/
inductive RecipientFilter where
  | player (filter : PlayerFilter)
  | object (filter : ObjectFilter)
  | playerOrObject (player : PlayerFilter) (object : ObjectFilter)
  /-- The owner of the damage source (e.g. The Beast, Deathless Prince: "deals combat damage to its owner"). -/
  | ownerOfSource
  | any

/-- Owner filter for owned zones (`library`, `hand`, `graveyard`, `outside`; CR 400.1). -/
inductive ZoneOwnerSpec where
  | any
  | matching (filter : PlayerFilter)
  | ofPlayer (who : PlayerExpr)

/-- Set of zones to query (CR 400.1). -/
structure ZoneSetSpec where
  zones : Array ZoneKind
  owner : ZoneOwnerSpec

/-- Turn-history predicate grouped under `ObjectPred.history` (CR 400.7d). -/
inductive ObjectHistoryPred where
  | enteredThisTurn
  | attackedThisTurn
  /-- This creature was declared as an attacker attacking a battle this turn (CR 310.8 / 508.1b, e.g. War Historian). -/
  | attackedBattleThisTurn
  | dealtDamageThisTurn (combatOnly : Bool := false) (recipient? : Option RecipientFilter)
      (thisTurnOnly : Bool := true)
  | wasDealtDamageThisTurn
  | wasDealtDamageByThisThisTurn
  | receivedCounterThisTurn (kind? : Option CounterKind) (byPlayer? : Option PlayerFilter)
  /-- True when counters (of `kind?`, or any kind when `none`) have been put on this object at most
  once this turn (the current counter-placement event is the first time such counters were put on it
  this turn; e.g. Stalwart Successor, Botanical Brawler). -/
  | firstCounterPutThisTurn (kind? : Option CounterKind := none)
  | putIntoGraveyardFromBattlefieldThisTurn
  | putIntoGraveyardFromAnywhereThisTurn
  | putIntoGraveyardFromLibraryThisTurn
  /-- Card was put into a graveyard from anywhere other than the battlefield this turn (e.g. Banon, the Returners' Leader). -/
  | putIntoGraveyardFromOtherThanBattlefieldThisTurn
  | enteredFrom (zone : ZoneKind) (yourZone : Bool := false)
  | drawnThisTurn
  | discardedThisTurn
  | crewedThisTurn (vehicle : ObjectExpr)
  /-- This creature saddled `mount` this turn (CR 702.171, e.g. Giant Beaver, The Gitrog, Ravenous Ride). -/
  | saddledThisTurn (mount : ObjectExpr)
  /-- This Vehicle was crewed by `crewer` this turn (CR 702.122, e.g. Balthier and Fran). -/
  | wasCrewedByThisTurn (crewer : ObjectExpr)
  /-- This Vehicle was crewed this turn by a creature that matched `pred` at the time it was tapped
  to pay the crew cost (CR 702.122 / 608.2h, e.g. Adrestia). -/
  | wasCrewedByMatchingThisTurn (pred : ObjectPred)
  /-- This land was played from its owner's hand (e.g. MB2 Fetching Garden). -/
  | playedFromHand
  /-- This permanent was put onto the battlefield by the resolving ability itself (e.g. Kodama of the East Tree). -/
  | enteredByThisAbility
  /-- This permanent was dealt excess damage this turn (CR 120.10, e.g. Overclocked Electromancer). -/
  | wasDealtExcessDamageThisTurn
  /-- This permanent was the source of an ability that was activated this turn (CR 700.10, e.g. Cut Short). -/
  | activatedThisTurn
  /-- This card in a graveyard was milled this turn (CR 701.17, e.g. Raul, Tato Farmer, The Master). -/
  | milledThisTurn
  /-- This creature enlisted a creature this combat (CR 702.154, e.g. Aradesh, the Founder). -/
  | enlistedThisCombat
  /-- This permanent was turned face up this turn (CR 708.8, e.g. Kaust, Eyes of the Glade). -/
  | turnedFaceUpThisTurn
  /-- This card in your graveyard was put there by you while surveilling this turn
  (CR 701.25 / Eye of Duskmantle ruling 1: excludes cards left on top and moved later). -/
  | surveilledIntoGraveyardThisTurn
  /-- This creature was dealt damage this turn by a source matching `sourcePred` (by the source's
  LKI characteristics at the time damage was dealt; e.g. Shelob, Child of Ungoliant). -/
  | wasDealtDamageByMatchingThisTurn (sourcePred : ObjectPred)
  /-- This creature blocked or was blocked by a creature matching `pred` this turn (by that other
  creature's LKI characteristics at the time of blocking; e.g. You Cannot Pass!). -/
  | blockedOrBlockedByMatchingThisTurn (pred : ObjectPred)

/-- Pure predicate over an object's Layer 1–7d characteristics, status, relations,
and turn/cast history (`< 100` tag budget). -/
inductive ObjectPred where
  -- Boolean combinators (3)
  | all (preds : Array ObjectPred)
  | any (preds : Array ObjectPred)
  | not (pred : ObjectPred)
  -- Layer 1–7d characteristics (CR 109.3 / 613) (9)
  | hasType (cardType : CardType)
  /-- True when this object has the card type chosen in resolution step `var` (e.g. Winding Way). -/
  | hasCardTypeFromStep (var : VarId)
  /-- True when this object matches the land/nonland choice made in resolution step `var` (Abundant Harvest). -/
  | matchesChosenLandOrNonland (var : VarId)
  | hasSupertype (supertype : Supertype)
  | hasSubtype (subtype : SubtypeRef)
  | hasColor (color : ColorRef)
  | colorCount (op : CmpOp) (n : Nat)
  /-- Number of distinct card types on this object (CR 205.2a, e.g. Rendmaw: "two or more card types"). -/
  | cardTypeCount (op : CmpOp) (n : Nat)
  | named (name : NameRef)
  | hasKeyword (kw : KeywordTag)
  | stat (kind : StatKind) (op : CmpOp) (rhs : ValueExpr) (baseOnly : Bool := false)
  | statParity (kind : StatKind) (parity : ParityRef)
  /-- True when this permanent has the greatest `kind` among permanents of `scopeType` its
  controller controls (or among all matching permanents on the battlefield when
  `allBattlefield := true`, e.g. Summon: Fenrir, Padeem, Consul of Innovation). -/
  | greatestStatAmongControllers (kind : StatKind) (allBattlefield : Bool := false)
      (scopeType : CardType := .creature)
  /-- Status & identity (CR 110.5 / 111 / 708) (10) -/
  | inZone (zone : ZoneKind)
  | isToken (v : Bool := true)
  | isFaceDown (v : Bool := true)
  | isCopy (v : Bool := true)
  | isCommander
  | isKind (kind : ObjectCategory)
  | tapped (v : Bool := true)
  | phasedOut (v : Bool := true)
  | combatRole (role : CombatRolePred)
  | hasDesignation (tag : PermanentDesignationTag)
  | isModified
  /-- CR 702.95a: This permanent is currently paired with another creature via soulbond. -/
  | isPaired
  /-- CR 702.95a: This permanent is currently paired via soulbond with `ref`. -/
  | pairedWith (ref : ObjectRef)
  | counterCount (kind? : Option CounterKind) (op : CmpOp) (rhs : ValueExpr)
  | counterParity (kind? : Option CounterKind) (parity : ParityRef)
  -- Relations (9)
  | sameAs (ref : ObjectRef)
  | otherThan (ref : ObjectRef)
  | controlledBy (filter : PlayerFilter)
  | ownedBy (filter : PlayerFilter)
  /-- Battle protected by a player matching `filter` (CR 310.8, e.g. Etched Host Doombringer,
  Portent Tracker, Joyful Stormsculptor, Rampaging Raptor). -/
  | protectedBy (filter : PlayerFilter)
  | attachedTo (host : ObjectExpr) (wasAttachedToLki : Bool := false)
  | attachedToPlayer (who : PlayerFilter)
  | hasAttachment (filter : ObjectFilter)
  | targets (target : ObjectOrPlayerExpr)
  | shares (char : SharedCharacteristic) (withObj : ObjectExpr) (withAll : Bool := false)
  -- Event & cast history (CR 400.7d) (4)
  | wasCast
  | castFrom (zone : ZoneKind)
  | history (pred : ObjectHistoryPred)
  | chosenAnchorIs (anchor : String)
  /-- Exact printed mana cost matches one of `costs` (CR 202.1, e.g. Urza's Saga III `{0}` or `{1}`). -/
  | manaCostOneOf (costs : Array ManaCost)
  /-- At least one creature subtype of this object is on controller's buddy list (MB2 Champion of the Hareish). -/
  | hasSubtypeOnBuddyList
  /-- Positioned immediately adjacent to `ref` in left-to-right creature order (MB2 Defender of the Queue). -/
  | adjacentTo (ref : ObjectRef)
  /-- Currently hosted at Realm permanent `ref` (MB2 Immersturm Battlefield). -/
  | hostedAt (ref : ObjectRef)
  /-- MB2 Multicleave: requires `pred` unless square-bracketed segment `idx` was removed while casting. -/
  | unlessBracketRemoved (idx : Nat) (pred : ObjectPred)
  /-- This object has at least one nonbasic land type (CR 205.3i, e.g. Wonderscape Sage). -/
  | hasNonbasicLandType
  /-- This permanent could legally be targeted by the triggering spell (`triggerSubject`, via LKI
  if it left the stack); when `otherOpponentOnly := true`, also requires its controller to be an
  opponent other than the controller of the triggering spell's original target (Exterminator Magmarch). -/
  | couldBeTargetedByTriggerSpell (otherOpponentOnly : Bool := true)
  /-- This object has one or more activated abilities (including mana abilities and keyword
  activated abilities in its current zone; CR 602.1 / The Enigma Jewel). -/
  | hasActivatedAbility
  /-- CR 715.4: This card, permanent, or permanent spell has an Adventure alternative
  characteristics set (false for an instant/sorcery spell currently cast as an Adventure). -/
  | hasAdventure

/-- Zone-scoped object predicate (used by continuous effects, filters, and noun phrases). -/
structure ObjectFilter where
  zones : ZoneSetSpec
  pred : ObjectPred

/-- Pure expression evaluating to a sequence of objects (live or LKI, 16 constructors). -/
inductive ObjectExpr where
  | this
  | grantor
  /-- The permanent that created this token, while it remains on the battlefield (e.g. Gutter Grime).
  Unbound (`none`) in printed/template AST; bound to the creating permanent's `ObjectId.raw` on token
  creation (`bindTokenCreatorId`) so CR 201.5a preserves the reference through all token and
  non-token copy effects (`Cackling Counterpart`, `Clone`, continuous copy effects). -/
  | tokenCreator (boundId? : Option Nat := none)
  | target (slot : Nat := 0)
  /-- Target from an enclosing spell/ability captured into a delayed trigger that defines its
  own inner target slots (e.g. Swooping Pteranodon: inner `target land` deals 3 damage to the
  outer targeted creature). -/
  | outerTarget (slot : Nat := 0)
  | allTargets
  | attachedHost
  | triggerSubject
  /-- Attachment object of a `becomesAttached` trigger when `triggerSubject` is the host permanent
  (e.g. Eriette, the Beguiler: "for as long as that Aura is attached to it"). -/
  | triggerAttachment
  | targetsOf (stackObj : ObjectExpr)
  /-- Source object(s) of stack ability object(s) in `objs` (CR 113.7, e.g. Tishana's Tidebinder). -/
  | sourceOf (objs : ObjectExpr)
  | stepObjects (v : VarId)
  | linkedExile (source : ObjectExpr)
  | linkedObjects (source : ObjectExpr)
  /-- Exiled cards used to craft `source` that are still in exile (CR 702.167c). -/
  | craftedWith (source : ObjectExpr)
  | costPaidObjects
  /-- Cards specifically discarded as a cost for this spell/ability (excluding other cost payments like escape exiles). -/
  | costPaidDiscards
  /-- Cards specifically exiled as a cost for this spell/ability (excluding other cost payments like sacrifices, e.g. Tawnos, Solemn Survivor). -/
  | costPaidExiled
  | convokedByThis
  | candidate
  | spellsCastThisTurn (who : PlayerFilter) (beforeTriggerSubject : Bool := false)
  /-- Permanents sacrificed by a player matching `who` this turn (LKI views; e.g. Korvold, Gleeful Glutton). -/
  | sacrificedThisTurn (who : PlayerFilter)
  | inZones (zones : ZoneSetSpec) (pred : ObjectPred)
  | topOfLibrary (owner : PlayerExpr) (count : ValueExpr)
  | bottomOfLibrary (owner : PlayerExpr) (count : ValueExpr)
  /-- Creatures in the attacking band that triggered this ability (MB2 Chatzuk, Mighty Guitarist). -/
  | triggerBand
  /-- Card(s) put into a graveyard as part of the triggering `manifest dread` action (CR 701.62, e.g. Paranormal Analyst). -/
  | manifestDreadGraveyard
  | extremum (dir : ExtremumDir) (metric : StatKind) (among : ObjectExpr)
  | filter (objs : ObjectExpr) (pred : ObjectPred)
  | union (exprs : Array ObjectExpr)
  | diff (lhs rhs : ObjectExpr)

/-- Pure integer-valued expression (CR 107 / 608.2h; 20 constructors). -/
inductive ValueExpr where
  | const (n : Int)
  | chosenX
  | eventAmount
  | targetCount
  | objectStat (kind : StatKind) (obj : ObjectExpr)
  | objectBaseStat (kind : StatKind) (obj : ObjectExpr)
  | counterCount (kind? : Option CounterKind) (obj : ObjectExpr)
  | aggregate (op : AggOp) (metric : ObjectMetric) (objs : ObjectExpr)
  | basicLandTypeCount (objs : ObjectExpr)
  | cardTypeCount (objs : ObjectExpr)
  /-- Number of distinct permanent types (artifact, battle, creature, enchantment, land,
  planeswalker) among objects in `objs` (CR 205.2a / 110.4a, e.g. Matzalantli, the Great Door). -/
  | permanentTypeCount (objs : ObjectExpr)
  | subtypeCount (category : SubtypeCategory) (objs : ObjectExpr)
  /-- Distinct subtypes other than creature types among `objs` (MB2 Subgoyf). -/
  | noncreatureSubtypeCount (objs : ObjectExpr)
  | colorCountAmong (objs : ObjectExpr)
  | playerMetric (metric : PlayerMetric) (who : PlayerExpr)
  /-- Maximum value of `metric` across living players matching `who` (0 when none; e.g. Sorin, Grim Nemesis). -/
  | maxPlayerMetric (metric : PlayerMetric) (who : PlayerFilter)
  | maxControlled (who : PlayerFilter) (pred : ObjectPred)
  /-- Conditional integer value based on a cast-context predicate (`if pred then thenVal else elseVal`; e.g. Avacyn's Judgment madness X vs 2). -/
  | ifCastPred (pred : CastContextPred) (thenVal elseVal : ValueExpr)
  | manaSymbols (colors : ColorSet) (objs : ObjectExpr) (fromStepColor? : Option VarId := none)
  | manaSpent (obj : ObjectExpr) (distinctColors : Bool := false) (fromArtifactOnly : Bool := false)
      (fromSubtype? : Option SubtypeRef := none) (fromCreatureOnly : Bool := false)
      (ofColor? : Option ColorRef := none)
  | castCount (kind : CastCountKind) (obj : ObjectExpr)
  | stepMetric (metric : StepMetric) (v : VarId)
  | chosenNumberOnSource
  /-- Amount of life paid as the source permanent entered the battlefield (CR 614.12, e.g. Phyrexian Processor). -/
  | etbLifePaidOnSource
  | countSacrificedThisTurn (who : PlayerExpr) (pred : ObjectPred) (excludeCostPaid : Bool := false)
  /-- Count of turn events (permanents entering or dying) matching `(who, pred)` this turn
  (CR 700.4 for deaths; e.g. Gravestorm CR 702.69a). -/
  | countTurnEvents (kind : TurnEventCountKind) (who : PlayerFilter) (pred : ObjectPred)
  /-- Value of `X` chosen for a spell/ability on the stack (CR 107.3, e.g. Unbound Flourishing, Brass Infiniscope). -/
  | spellChosenX (obj : ObjectExpr)
  /-- Largest count of objects in `objs` sharing any single non-empty name (e.g. Mechanized Production). -/
  | maxSameNameCount (objs : ObjectExpr)
  /-- Greatest number of objects in `objs` that share at least one creature subtype in common (e.g. White Lotus Tile). -/
  | maxSharingCreatureType (objs : ObjectExpr)
  /-- Number of distinct kinds of counters on `obj` (e.g. Blitzball Stadium). -/
  | counterKindCount (obj : ObjectExpr)
  /-- Greatest power among creatures you controlled as you cast this spell (locked at cast time, e.g. Lifestream's Blessing). -/
  | castTimeGreatestPower
  /-- Total number of targets chosen for stack object `obj` (CR 115.1, e.g. Voracious Bibliophile). -/
  | targetCountOf (obj : ObjectExpr)
  /-- Number of distinct mana values among objects in `objs` (CR 202.3, e.g. Sudden Insight). -/
  | distinctManaValueCount (objs : ObjectExpr)
  /-- Total number of unlocked doors among Rooms controlled by matching players (CR 709.5, e.g. Misty Salon, Rampaging Soulrager). -/
  | unlockedDoorCount (who : PlayerFilter)
  /-- Number of distinct unlocked door names among Rooms controlled by matching players (CR 709.5, e.g. Promising Stairs). -/
  | distinctUnlockedDoorNames (who : PlayerFilter)
  /-- Total damage dealt to `recipient` this turn by sources `byController` controlled (CR 120, e.g. Grothama). -/
  | damageDealtToByPlayerThisTurn (recipient : ObjectExpr) (byController : PlayerExpr)
  /-- Total damage dealt to `recipient` this turn from any source (CR 120, e.g. Tangled Colony). -/
  | damageDealtToThisTurn (recipient : ObjectExpr)
  /-- Number of players in the game who have lost the game (e.g. Rampant Frogantua). -/
  | playersWhoLostCount
  /-- Total excess damage dealt to `obj` this turn (CR 120.10, e.g. Overclocked Electromancer). -/
  | excessDamageDealtThisTurn (obj : ObjectExpr)
  /-- Number of distinct color pairs among objects in `objs` that are exactly two colors
  (Niv-Mizzet, Guildpact; up to 10 pairs). -/
  | distinctExactTwoColorPairs (objs : ObjectExpr)
  /-- Number of colors chosen on the source permanent that `obj` has (e.g. Seal of the Guildpact). -/
  | chosenColorsMatchingCount (obj : ObjectExpr)
  /-- Total damage dealt to any recipient this turn by sources controlled by a player matching `who`
  at the time the damage was dealt whose LKI characteristics matched `sourcePred` (CR 120 / Temple of Power). -/
  | damageDealtBySourcesThisTurn (who : PlayerFilter) (sourcePred : ObjectPred)
      (combatOnly : Bool := false) (noncombatOnly : Bool := false)
  /-- Sum of LKI powers of all creatures matching `pred` that died this turn (CR 700.4 / Genesis of the Daleks). -/
  | sumPowerDiedThisTurn (pred : ObjectPred)
  /-- Total number of counters of `kind?` (any kind when `none`) put on permanents matching `pred`
  controlled by a player matching `who` this turn (CR 122.6 / Iridescent Hornbeetle). -/
  | countersPutThisTurn (who : PlayerFilter) (kind? : Option CounterKind) (pred : ObjectPred)
  /-- Number of times `who` has cycled a card named `name` this game (CR 702.29 / Yidaro, Wandering Monster). -/
  | cycledNamedCountThisGame (who : PlayerExpr) (name : NameRef)
  | binary (op : ArithOp) (lhs rhs : ValueExpr)

end

-- Single `Inhabited` instances for the mutual block.
instance : Inhabited PlayerPred := ⟨.any⟩
instance : Inhabited PlayerFilter := ⟨{ relation := .anyPlayer, pred := .any }⟩
instance : Inhabited PlayerExpr := ⟨.you⟩
instance : Inhabited CombatRolePred := ⟨.attacking⟩
instance : Inhabited ObjectOrPlayerExpr := ⟨.object .this⟩
instance : Inhabited RecipientFilter := ⟨.any⟩
instance : Inhabited ZoneOwnerSpec := ⟨.any⟩
instance : Inhabited ZoneSetSpec := ⟨{ zones := #[.battlefield], owner := .any }⟩
instance : Inhabited ObjectHistoryPred := ⟨.enteredThisTurn⟩
instance : Inhabited ObjectPred := ⟨.all #[]⟩
instance : Inhabited ObjectFilter :=
  ⟨{ zones := { zones := #[.battlefield], owner := .any }, pred := .all #[] }⟩
instance : Inhabited ObjectExpr := ⟨.this⟩
instance : Inhabited ValueExpr := ⟨.const 0⟩

-- Derive the 13-way mutual `BEq` and `HasTextChange` instances ONCE
-- (`Repr` lives off `-O1` `CardModel` in `-O0` `Mtg.Engine.Card.CardRepr`).
deriving instance BEq, HasTextChange for PlayerFilter

instance : BEq PlayerPred := ⟨instBEqPlayerFilter.beq_2⟩
instance : BEq PlayerExpr := ⟨instBEqPlayerFilter.beq_3⟩
instance : BEq CombatRolePred := ⟨instBEqPlayerFilter.beq_4⟩
instance : BEq ObjectOrPlayerExpr := ⟨instBEqPlayerFilter.beq_5⟩
instance : BEq RecipientFilter := ⟨instBEqPlayerFilter.beq_6⟩
instance : BEq ZoneOwnerSpec := ⟨instBEqPlayerFilter.beq_7⟩
instance : BEq ZoneSetSpec := ⟨instBEqPlayerFilter.beq_8⟩
instance : BEq ObjectHistoryPred := ⟨instBEqPlayerFilter.beq_9⟩
instance : BEq ObjectPred := ⟨instBEqPlayerFilter.beq_10⟩
instance : BEq ObjectFilter := ⟨instBEqPlayerFilter.beq_11⟩
instance : BEq ObjectExpr := ⟨instBEqPlayerFilter.beq_12⟩
instance : BEq ValueExpr := ⟨instBEqPlayerFilter.beq_13⟩

/-- Symbolic library placement position (CR 401; symbolic counterpart of Layer-0
`LibraryPosition` where `.fromTop` takes a `ValueExpr`). -/
inductive LibraryPosSpec where
  | top
  | bottom
  | bottomRandom
  | fromTop (offset : ValueExpr)
  | shuffledIn
deriving Inhabited, BEq, HasTextChange

/-- Turn-history event pattern matched by `EventHistoryPred` against `Game.events`
(17 constructors). -/
inductive EventPattern where
  | permanentEntered (pred : ObjectPred) (minCount : Nat := 1)
  | permanentDied (pred : ObjectPred) (minCount : Nat := 1)
  | permanentLeftBattlefield (pred : ObjectPred)
  | sacrificedPermanent (pred : ObjectPred := .all #[])
  | permanentReturnedToHand (pred : ObjectPred) (intoMatchingHand : Bool := false)
  | attackedWith (pred : ObjectPred) (minCount : Nat := 1) (thisCombatOnly : Bool := false)
  | castSpell (pred : ObjectPred) (notFromZone? : Option ZoneKind := none) (warpedOnly : Bool := false)
      (fromZone? : Option ZoneKind := none)
  | castOrCopySpell (pred : ObjectPred)
  | playedLand (pred : ObjectPred := .hasType .land) (notFromZone? : Option ZoneKind := none)
  | drewCard (minCount : Nat := 1)
  | discardedCard (pred : ObjectPred := .all #[])
  | milledCard (minCount : Nat := 1)
  | gainedLife (minAmount : Nat := 1)
  | lostLife (minAmount : Nat := 1)
  | dealtDamage (combatOnly : Bool := false) (noncombatOnly : Bool := false)
      (minAmount : Nat := 1) (sourcePred? : Option ObjectPred := none)
      (toPlayerOnly : Bool := false)
  | activatedLoyalty
  | activatedExhaust
  | beheld (subtype : CardSubtype)
  | proliferated
  | facedDilemma (minCount : Nat := 1)
  | exerted (pred : ObjectPred)
  | cardExiled (pred : ObjectPred := .isKind .card)
  | cardLeftGraveyard (pred : ObjectPred := .isKind .card) (minCount : Nat := 1)
  | putCounter (pred : ObjectPred := .hasType .creature) (kind? : Option CounterKind := none)
  | bent (kind : BendingKind)
  /-- A permanent matching `pred` was turned face up this turn (CR 708.8, e.g. Oblivious Bookworm). -/
  | turnedFaceUp (pred : ObjectPred := .all #[])
  /-- At least `minCount` permanent cards were put into a matching player's graveyard from anywhere (CR 700.11). -/
  | descended (minCount : Nat := 1)
  /-- CR 700.13: Player committed a crime this turn (e.g. Nimble Brigand, Oko, the Ringleader). -/
  | committedCrime
  /-- CR 701.23: Player searched their own library this turn (e.g. Archive Trap). -/
  | searchedLibrary
  /-- A permanent matching `pred` was dealt damage (e.g. Wayta, Trainer Prodigy). -/
  | permanentDealtDamage (pred : ObjectPred)
  /-- A permanent matching `pred` entered or left the battlefield (e.g. Gandalf the White). -/
  | permanentEnteredOrLeft (pred : ObjectPred)
  /-- A player played a card (either played a land or cast a spell) from `zone` (e.g. Visions of Phyrexia). -/
  | playedCardFromZone (zone : ZoneKind)
deriving Inhabited, BEq, HasTextChange

/-- Turn-history predicate evaluated over `Game.events` (`Condition.turnHistory`). -/
inductive EventHistoryPred where
  | scriedThisTurn (who : PlayerFilter := { relation := .you, pred := .any })
  | surveilledThisTurn (who : PlayerFilter := { relation := .you, pred := .any })
  | eventOccurredThisTurn (who : PlayerFilter) (pattern : EventPattern)
  | eventOccurredLastTurn (who : PlayerFilter) (pattern : EventPattern)
  | playerAttackedYouLastTurn
  | nthResolutionThisTurn (n : Nat)
  | optionalOnceUnusedThisTurn
  /-- True when mana has already been added by resolving this source's ability this turn
  (e.g. Carpet of Flowers). -/
  | thisAbilityAddedManaThisTurn
  /-- True when there was a previous turn (`turnNumber > 1`) and no spells were cast during it
  (Innistrad front-face Werewolf transform trigger). -/
  | noSpellsCastLastTurn
  /-- True when there was a previous turn (`turnNumber > 1`) and a single player cast at least
  `minCount` spells during it (Innistrad back-face Werewolf transform trigger). -/
  | anyPlayerCastMinSpellsLastTurn (minCount : Nat := 2)
  /-- True when the resolving ability of this permanent has been activated at least `minCount`
  times this turn (e.g. Dragon Whelp). -/
  | thisAbilityActivatedAtLeastThisTurn (minCount : Nat)
  /-- True when a player matching `who` was the monarch as the current turn began
  (CR 726, e.g. Knights of the Black Rose). -/
  | wasMonarchAtTurnStart (who : PlayerFilter := { relation := .you, pred := .any })
  /-- True when a player matching `who` planeswalked to this plane during the current turn
  (CR 701.31 / 901.11, e.g. Unyaro). -/
  | planeswalkedToThisThisTurn (who : PlayerFilter := { relation := .you, pred := .any })
  /-- True when a player matching `who` was dealt combat damage since their last turn ended
  (e.g. Marchesa, Resolute Monarch). -/
  | dealtCombatDamageSinceLastTurn (who : PlayerFilter := { relation := .you, pred := .any })
  /-- True when a counter of `kind` was removed from a permanent controlled by `who` this turn
  (CR 122.1, e.g. Churning Reservoir). -/
  | counterRemovedFromControlledThisTurn (who : PlayerFilter := { relation := .you, pred := .any }) (kind : CounterKind)
deriving Inhabited, BEq, HasTextChange

/-- Pure boolean condition (CR 603.4 / 608.2 / 611; 15 constructors). -/
inductive Condition where
  | cmp (op : CmpOp) (lhs rhs : ValueExpr)
  | exists (objs : ObjectExpr)
  | forAll (objs : ObjectExpr) (pred : ObjectPred)
  | allShare (objs : ObjectExpr) (char : SharedCharacteristic)
  /-- True iff all evaluated objects in `objs` have the exact same set of colors (e.g. Dead Ringers). -/
  | sameColorSet (objs : ObjectExpr)
  /-- True iff all evaluated objects in `objs` share all their card types (identical card-type sets; e.g. Demonic Covenant). -/
  | sameCardTypeSet (objs : ObjectExpr)
  /-- True iff `obj`'s mana value matches an uncrossed digit recorded on the source permanent (MB2 DCI). -/
  | matchesUncrossedDigit (obj : ObjectExpr)
  | playerPred (who : PlayerExpr) (pred : PlayerPred)
  | castPred (pred : CastContextPred)
  | turnHistory (pred : EventHistoryPred)
  | stepSucceeded (v : VarId)
  | duringStep (step : Step)
  | beforeStep (step : Step)
  | afterStep (step : Step)
  | duringPhase (phase : Phase)
  | beforeFirstCombatAttackers
  | isFirstCombatPhaseOfTurn
  /-- True during the first `step` of the current turn (e.g. Y'shtola Rhul's first end step). -/
  | isFirstStepOfTurn (step : Step)
  | isYourTurn
  | isNight
  /-- True when `v` evaluates to a prime number (`2, 3, 5, 7, ...`; e.g. Zimone, All-Questioning). -/
  | isPrime (v : ValueExpr)
  /-- True when `obj` shares a color with the mana produced by the triggering tap-for-mana event (e.g. C.A.M.P.). -/
  | sharesColorWithTriggerMana (obj : ObjectExpr)
  | all (conds : Array Condition)
  | any (conds : Array Condition)
  | not (cond : Condition)
deriving Inhabited, BEq, HasTextChange

/-- Symbolic continuous-effect duration (CR 611.2a–b; `.whileInZone obj .battlefield`
corresponds to `EffectDuration.whileSourceOnBattlefield`). -/
inductive DurationExpr where
  | untilEndOfTurn
  | untilEndOfCombat
  | untilEndOfStepOrPhase (s : StepOrPhase)
  | untilStepOrPhase (s : StepOrPhase)
  | untilYourNextStep (step : Step)
  /-- Lasts until the affected permanent's controller's next untap step (CR 611.2a, e.g. Lorthos, Tangle). -/
  | untilControllersNextUntap
  | untilNextTurnOf (who : PlayerExpr)
  /-- Active only during `who`'s next turn and expires when that turn ends (Gideon Jura `+2`). -/
  | duringNextTurnOf (who : PlayerExpr)
  | untilEndOfNextTurnOf (who : PlayerExpr)
  /-- Lasts until the end of `step` on `who`'s next turn (CR 611.2a, e.g. Brazen Cannonade: "until end of combat on your next turn"). -/
  | untilEndOfStepOnNextTurnOf (who : PlayerExpr) (step : Step)
  | untilNextStepOf (who : PlayerExpr) (step : Step)
  | whileControlledBy (obj : ObjectExpr) (who : PlayerExpr)
  | untilLeavesBattlefield (obj : ObjectExpr)
  | whileHasCounter (obj : ObjectExpr) (kind : CounterKind)
  | whilePlayerHasCounter (who : PlayerExpr) (kind : CounterKind)
  | whileInZone (obj : ObjectExpr) (zone : ZoneKind)
  | whileTapped (obj : ObjectExpr)
  | whileFaceUp (obj : ObjectExpr)
  | untilAnotherExiledWith (source : ObjectExpr)
  /-- Lasts for as long as `who` is the monarch (CR 726, e.g. Garland, Royal Kidnapper). -/
  | whilePlayerIsMonarch (who : PlayerExpr)
  /-- Lasts until the effect's controller pays `cost` as a special action to end it (Licids, e.g. Flanking Licid). -/
  | untilControllerPaysToEnd (cost : ManaCost)
  /-- Lasts for as long as `attachment` remains attached to `host` (CR 611.2b, e.g. Assimilation Aegis, Eriette, the Beguiler). -/
  | whileAttached (attachment host : ObjectExpr)
  /-- Lasts through the next combat phase of the current turn (e.g. Illusionist's Gambit: "that combat"). -/
  | duringNextCombat
  /-- Lasts until a player planeswalks away from a Plane card (not a Phenomenon; CR 901.11, Chaotic Aether). -/
  | untilPlaneswalkAwayFromPlane
  | indefinite
  | perpetual
deriving Inhabited, BEq, HasTextChange

/-! ### Smart Constructors and Helpers -/

namespace PlayerFilter

def you : PlayerFilter := { relation := .you, pred := .any }
def opponent : PlayerFilter := { relation := .opponent, pred := .any }
def teammate : PlayerFilter := { relation := .teammate, pred := .any }
def yourTeam : PlayerFilter := { relation := .yourTeam, pred := .any }
def any : PlayerFilter := { relation := .anyPlayer, pred := .any }
def defendingPlayer : PlayerFilter := { relation := .anyPlayer, pred := .isDefendingPlayer }
def seat (idx : Nat) : PlayerFilter := { relation := .anyPlayer, pred := .isSeat idx }
def thatPlayer : PlayerFilter := { relation := .anyPlayer, pred := .thatPlayer }
def ofExpr (who : PlayerExpr) : PlayerFilter := { relation := .anyPlayer, pred := .matchesExpr who }

end PlayerFilter

namespace ZoneSetSpec

def battlefield : ZoneSetSpec := { zones := #[.battlefield], owner := .any }
def stack : ZoneSetSpec := { zones := #[.stack], owner := .any }
def exile : ZoneSetSpec := { zones := #[.exile], owner := .any }
def command : ZoneSetSpec := { zones := #[.command], owner := .any }
def yourGraveyard : ZoneSetSpec := { zones := #[.graveyard], owner := .matching .you }
def opponentGraveyard : ZoneSetSpec := { zones := #[.graveyard], owner := .matching .opponent }
def anyGraveyard : ZoneSetSpec := { zones := #[.graveyard], owner := .any }
def yourHand : ZoneSetSpec := { zones := #[.hand], owner := .matching .you }
def yourLibrary : ZoneSetSpec := { zones := #[.library], owner := .matching .you }
def ofPlayer (z : ZoneKind) (who : PlayerExpr) : ZoneSetSpec :=
  { zones := #[z], owner := .ofPlayer who }
def handOf (who : PlayerExpr) : ZoneSetSpec := ofPlayer .hand who
def graveyardOf (who : PlayerExpr) : ZoneSetSpec := ofPlayer .graveyard who
def libraryOf (who : PlayerExpr) : ZoneSetSpec := ofPlayer .library who
/-- All game zones (battlefield, stack, hand, library, graveyard, exile, command; e.g. Painter's Servant). -/
def allZones : ZoneSetSpec :=
  { zones := #[.battlefield, .stack, .hand, .library, .graveyard, .exile, .command], owner := .any }

end ZoneSetSpec

namespace PlayerExpr

def opponents : PlayerExpr := .matching .opponent .any
def eachPlayer : PlayerExpr := .matching .anyPlayer .any

end PlayerExpr

namespace ObjectPred

/-- Tautology predicate matching any object. -/
def anyObject : ObjectPred := .all #[]

/-- Represented by a card (not a token, stack ability, emblem, or non-card copy; CR 108.2 / 111.6). -/
def isCard : ObjectPred := .isKind .card

/-- A card with at least one permanent card type (CR 110.4a / 111.6). -/
def isPermanentCard : ObjectPred := .isKind .permanentCard

/-- A spell on the stack (never an ability; CR 112.1). -/
def isSpell : ObjectPred := .isKind .spell

/-- Outlaw: Assassin, Mercenary, Pirate, Rogue, or Warlock (CR 700.12a / 612.2). -/
def outlaw : ObjectPred := .isKind .outlaw

/-- Historic: artifact, legendary, or Saga (CR 700.6). -/
def historic : ObjectPred :=
  .any #[.hasType .artifact, .hasSupertype .legendary, .hasSubtype (.literal .saga)]

/-- Storied permanent filter (HOB): artifact, legendary, or Saga. -/
def storied : ObjectPred := historic

/-- Worthy creature (MSH Equip worthy, CR 702.6c): legendary non-Villain red or white creature. -/
def worthy : ObjectPred :=
  .all #[
    .hasSupertype .legendary,
    .not (.hasSubtype (.literal .villain)),
    .any #[.hasColor (.literal .red), .hasColor (.literal .white)],
    .hasType .creature
  ]

/-- Flatten nested `.all` conjunctions into a single canonical `ObjectPred`. -/
def andAll (ps : Array ObjectPred) : ObjectPred :=
  let flat := ps.foldl (fun acc p =>
    match p with
    | .all inner => acc ++ inner
    | other => acc.push other) #[]
  match flat.toList with
  | [p] => p
  | _ => .all flat

/-- Canonical disjunction of predicates. -/
def orAny (ps : Array ObjectPred) : ObjectPred :=
  match ps.toList with
  | [p] => p
  | _ => .any ps

end ObjectPred

namespace ObjectFilter

def onBattlefield (pred : ObjectPred := .anyObject) : ObjectFilter :=
  { zones := .battlefield, pred }

def creaturesYouControl : ObjectFilter :=
  onBattlefield (.all #[.hasType .creature, .controlledBy .you])

def landsYouControl : ObjectFilter :=
  onBattlefield (.all #[.hasType .land, .controlledBy .you])

def landsOpponentsControl : ObjectFilter :=
  onBattlefield (.all #[.hasType .land, .controlledBy .opponent])

def legendaryCreaturesAndPlaneswalkersYouControl : ObjectFilter :=
  onBattlefield (.all #[
    .hasSupertype .legendary,
    .any #[.hasType .creature, .hasType .planeswalker],
    .controlledBy .you
  ])

/-- Canonical battlefield filter matching the creature equipped by this Equipment. -/
def equippedCreature : ObjectFilter :=
  onBattlefield (.all #[
    .hasType .creature,
    .hasAttachment { zones := .battlefield
                     pred := .all #[.sameAs .this, .hasSubtype (.literal .equipment)] }
  ])

/-- Canonical battlefield filter matching the land fortified by this Fortification (CR 301.6). -/
def fortifiedLand : ObjectFilter :=
  onBattlefield (.all #[
    .hasType .land,
    .hasAttachment { zones := .battlefield
                     pred := .all #[.sameAs .this, .hasSubtype (.literal .fortification)] }
  ])

/-- Canonical battlefield filter matching the creature enchanted by this Aura. -/
def enchantedCreature : ObjectFilter :=
  onBattlefield (.all #[
    .hasType .creature,
    .hasAttachment { zones := .battlefield
                     pred := .all #[.sameAs .this, .hasSubtype (.literal .aura)] }
  ])

/-- Canonical battlefield filter matching the permanent enchanted by this Aura. -/
def enchantedPermanent : ObjectFilter :=
  onBattlefield (.hasAttachment { zones := .battlefield
                                  pred := .all #[.sameAs .this, .hasSubtype (.literal .aura)] })

def toExpr (f : ObjectFilter) : ObjectExpr :=
  .inZones f.zones f.pred

end ObjectFilter

namespace ObjectExpr

/-- Creatures you control on the battlefield. -/
def creaturesYouControl : ObjectExpr := ObjectFilter.creaturesYouControl.toExpr

/-- Lands you control on the battlefield. -/
def landsYouControl : ObjectExpr := ObjectFilter.landsYouControl.toExpr

/-- Lands opponents control on the battlefield. -/
def landsOpponentsControl : ObjectExpr := ObjectFilter.landsOpponentsControl.toExpr

/-- Other lands you control on the battlefield (e.g. Reflecting Pool). -/
def otherLandsYouControl : ObjectExpr :=
  .inZones .battlefield (.all #[.otherThan .this, .hasType .land, .controlledBy .you])

/-- Legendary creatures and planeswalkers you control (e.g. Mox Amber). -/
def legendaryCreaturesAndPlaneswalkersYouControl : ObjectExpr :=
  ObjectFilter.legendaryCreaturesAndPlaneswalkersYouControl.toExpr

/-- Permanents of `subtype` you control on the battlefield. -/
def controlledOfSubtype (subtype : CardSubtype) : ObjectExpr :=
  .inZones .battlefield (.all #[.hasSubtype (.literal subtype), .controlledBy .you])

end ObjectExpr

namespace ValueExpr

/-- Count of objects matching `objs`. -/
def count (objs : ObjectExpr) : ValueExpr :=
  .aggregate .count .one objs

/-- Pure evaluation for context-independent `ValueExpr`s (`.const`, `.chosenX`,
and `.binary` over them). Returns `none` when game state is required. -/
def evalConst? (x : Nat := 0) : ValueExpr → Option Int
  | .const n => some n
  | .chosenX => some (Int.ofNat x)
  | .binary op a b =>
    match evalConst? x a, evalConst? x b with
    | some va, some vb => some (op.eval va vb)
    | _, _ => none
  | _ => none

/-- True when `v` directly or arithmetically references `{X}` (`ValueExpr.chosenX`, CR 107.3a). -/
def usesChosenX : ValueExpr → Bool
  | .chosenX => true
  | .binary _ a b => usesChosenX a || usesChosenX b
  | _ => false

end ValueExpr

namespace Condition

/-- Combine an array of conditions into a canonical `Option Condition`, flattening
nested `.all` conjunctions. -/
def andAll (cs : Array Condition) : Option Condition :=
  let flat := cs.foldl (fun acc c =>
    match c with
    | .all inner => acc ++ inner
    | other => acc.push other) #[]
  match flat.toList with
  | [] => none
  | [c] => some c
  | _ => some (.all flat)

/-- Conjoin two optional conditions. -/
def andOpt (a b : Option Condition) : Option Condition :=
  match a, b with
  | none, x | x, none => x
  | some c1, some c2 => andAll #[c1, c2]

/-- True iff the source object (`ObjectExpr.this`) exists and satisfies `pred`. -/
def thisMatches (pred : ObjectPred) : Condition :=
  .all #[.exists .this, .forAll .this pred]

/-- True iff the triggering subject (`ObjectExpr.triggerSubject`) exists and satisfies `pred`. -/
def triggerSubjectMatches (pred : ObjectPred) : Condition :=
  .all #[.exists .triggerSubject, .forAll .triggerSubject pred]

end Condition

end Mtg.Engine
