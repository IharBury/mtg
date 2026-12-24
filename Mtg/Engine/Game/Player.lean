import Mtg.Engine.Deck
import Mtg.Engine.Game.Pending

/-!
# Players, actions, and setup (CR 102 / 103)

`GameResult`, `Player` — life, zones, mulligan bookkeeping, designations,
and per-turn flags — `Seat` and `StartConfig` for starting a game, and
the `Action` interface players use to act.
-/

namespace Mtg.Engine

inductive GameResult where
  | won (player : PlayerId)
  | draw
deriving DecidableEq, Inhabited, BEq

structure Player where
  id : PlayerId
  name : String
  life : Int := 20
  /-- Starting life total for this game (CR 103.4 / 810.4 / 903.7). -/
  startingLife : Int := 20
  maxHandSize : Option Nat := some 7
  /-- Cards drawn as the game begins (CR 103.5); normally seven. -/
  startingHandSize : Nat := 7
  manaPool : ManaPool := {}
  /-- Counters on this player, including poison counters (CR 122.1 / 122.1f). -/
  counters : Array (CounterKind × Nat) := #[]
  lost : Bool := false
  /-- CR 800.4a has already been performed for this player. -/
  leftTheGame : Bool := false
  /-- Completed London mulligans this game (CR 103.5). The first may not
  count toward bottoming or the zero-card limit (CR 103.5c). -/
  mulligansTaken : Nat := 0
  /-- Set once this player declines further mulligans (CR 103.5). -/
  keptOpeningHand : Bool := false
  library : Array ObjectId := #[]
  hand : Array ObjectId := #[]
  graveyard : Array ObjectId := #[]
  /-- Storied: enduring story for the rest of the game. -/
  enduringStory : Bool := false
  /-- Number of The Ring emblem abilities gained (0 = no emblem). Max 4. -/
  theRingAbilities : Nat := 0
  /-- Current Ring-bearer, if any. -/
  ringBearerId : Option ObjectId := none
  /-- Ascend: the city's blessing for the rest of the game. -/
  citysBlessing : Bool := false
  /-- Initiative designation (CR 725). -/
  hasInitiative : Bool := false
  /-- Creature types written on this player's buddy list (MB2 playtest Buddy list). -/
  buddyList : Array CardSubtype := #[]
  /-- True when this player's team currently has the ball (MB2 playtest *Play Ball!*). -/
  hasTheBall : Bool := false
  /-- True when this player has a commander (Commander / Oathbreaker). -/
  hasCommander : Bool := false
  /-- Combined color identity of this player's commander(s). Empty when they
  have no commander or the commander is colorless (CR 903.4). -/
  commanderColorIdentity : ColorSet := {}
  /-- Sideboard cards not yet brought into play as objects outside the game
  (CR 400.11b). -/
  sideboard : Array CardDef := #[]
  /-- Two-Headed Giant teammate (MSH 57 / 236). -/
  teammate : Option PlayerId := none
  /-- This player is the monarch (CR 726). -/
  isMonarch : Bool := false
  /-- Creature types of this player's commander, for Path of Ancestry. -/
  commanderCreatureTypes : Array CardSubtype := #[]
  /-- Player's speed (CR 702.179 / Start your engines!): `none` = no speed (treated as 0), `some 1..4`. -/
  speed : Option Nat := none
  /-- Number of cards in this player's starting deck (Whtz, the Bibliophile). -/
  startingDeckSize : Nat := 0
  /-- Number of upcoming turns this player will skip (CR 614.10a, Ral Zarek). -/
  skippedTurns : Nat := 0
  /-- Names of spells with Paradigm this player has already resolved this game (CR 702.192a). -/
  paradigmResolvedNames : Array String := #[]
  /-- Revealed companion card remaining outside the game until put into hand (CR 702.139a). -/
  companion? : Option CardDef := none
  /-- True once this player has taken the `{3}` special action to put their companion into hand (CR 702.139a). -/
  companionUsed : Bool := false
  /-- True when this player will skip all combat phases of their next turn (CR 614.10a, Empty City Ruse). -/
  skipAllCombatNextTurn : Bool := false
  /-- True when all combat phases (including extra combat phases) of this player's current turn are skipped (CR 614.10a). -/
  skipAllCombatThisTurn : Bool := false
  /-- Named anchor last chosen by this player (Two Streams Facility: `"green anchor"` / `"red waterfall"`). -/
  lastChosenAnchor : Option String := none
deriving Inhabited, BEq

namespace Player

/-- Numeric speed of `pl` (`0` when `pl` has no speed; CR 702.179 / MBC ruling). -/
@[inline] def speedValue (pl : Player) : Nat :=
  pl.speed.getD 0

/-- Number of counters of `kind` on `pl` (CR 122.1). -/
def counterCount (pl : Player) (kind : CounterKind) : Nat :=
  match pl.counters.find? (·.1 == kind) with
  | some (_, n) => n
  | none => 0

/-- Number of poison counters on `pl` (CR 122.1f). -/
@[inline] def poison (pl : Player) : Nat :=
  pl.counterCount .poison

/-- Set the count of `kind` counters on `pl` (dropping zero entries, CR 122.1). -/
def setCounter (pl : Player) (kind : CounterKind) (count : Nat) : Player :=
  let without := pl.counters.filter (·.1 != kind)
  { pl with counters := if count == 0 then without else without.push (kind, count) }

end Player

/-- A seat at the table before objects are created. -/
structure Seat where
  name : String
  deck : Array CardDef
  /-- Cards outside the game the player may use, such as a sideboard
  (CR 400.11b). -/
  sideboard : Array CardDef := #[]
  /-- Commander cards starting in the command zone (CR 903.3 / 903.6). -/
  commanders : Array CardDef := #[]
  /-- Whether this seat has a commander in this game (CR 903.3). -/
  hasCommander : Bool := false
  /-- Combined color identity of this seat's commander(s) (CR 903.4). -/
  commanderColorIdentity : ColorSet := {}
  /-- Creature types of this seat's commander(s), for Path of Ancestry. -/
  commanderCreatureTypes : Array CardSubtype := #[]
  /-- Two-Headed Giant teammate (CR 810 / MSH 57 / 236). -/
  teammate : Option PlayerId := none
  /-- Optional revealed companion card outside the game (CR 702.139a). -/
  companion : Option CardDef := none
deriving Inhabited

structure StartConfig where
  seats : Array Seat
  format : Format := .constructed
  /-- CR 903.12 Brawl option. The first mulligan is free (CR 103.5c / 903.12g). -/
  brawl : Bool := false
  seed : UInt64 := 20260807
  /-- Index into `seats`. `none` means the RNG chooses. -/
  startingPlayer : Option Nat := none
  /-- When true, never shuffle or roll; leave a `Pending.resolveRandom`. -/
  norandom : Bool := false

inductive Action where
  | pass
  | playLand (id : ObjectId)
  /-- Play the land back face of this modal double-faced card (CR 712.9 / 712.11–12). -/
  | playBackFaceLand (id : ObjectId)
  | tapForMana (id : ObjectId) (mana : ManaType)
  /-- Activate mana ability `idx` of `id` (CR 605.3), adding exactly `mana`
  and paying costs that need chosen objects with `costIds`, in order. -/
  | activateManaAbility (id : ObjectId) (idx : Nat) (mana : Array ManaType)
      (costIds : Array ObjectId := #[])
  /-- Pay `amount` life to add `amount` `{C}` via a Channel-style special mana ability (CR 605.3). -/
  | payLifeForColorless (amount : Nat := 1)
  | cast (id : ObjectId)
  /-- Cast this adventurer card as its Adventure (CR 716.3). -/
  | castAdventure (id : ObjectId)
  /-- Cast this omen card as its Omen (CR 721.3). -/
  | castOmen (id : ObjectId)
  /-- Cast the back face of this modal double-faced card (CR 712.8b). -/
  | castBackFace (id : ObjectId)
  /-- Cast this prototype card as a prototyped spell using its alternative prototype
  mana cost, color, and power/toughness (CR 702.160 / 719.3). -/
  | castPrototyped (id : ObjectId)
  /-- Cast the right half of this split card (CR 709.3a). -/
  | castSplitRight (id : ObjectId)
  /-- Cast both halves of this split card with fuse from hand (CR 702.102a). -/
  | castFused (id : ObjectId)
  /-- Cast this card for its sneak cost, returning the unblocked attacker
  `attackerId` you control to hand as part of the cost (MSH sneak). -/
  | castWithSneak (id attackerId : ObjectId)
  /-- Cast this instant or sorcery card from your graveyard for its beam me up
  cost, returning creature `creatureId` you control to its owner's hand as part
  of the cost (CR 702.196a). -/
  | castWithBeamMeUp (id creatureId : ObjectId)
  /-- Choose a mode of a modal spell or ability (CR 601.2b). -/
  | chooseMode (idx : Nat)
  /-- Announce a value for `{X}` (CR 107.3a / 601.2b). -/
  | chooseX (n : Nat)
  /-- Announce a target for the current instance of the word “target”
  (CR 601.2c). For a divided-damage ability, assigns all remaining damage
  to this one target (CR 601.2d). For “one or two target creatures”, this
  chooses exactly that one creature. -/
  | target (t : Target)
  /-- Announce every target of one instance of the word “target” together
  (CR 601.2c), e.g. both creatures of “one or two target creatures”. -/
  | targets (ts : Array Target)
  /-- Announce every target of one instance of the word “target” on a
  “divided as you choose” effect, together with the damage assigned to each
  (CR 601.2c / 601.2d). -/
  | divideDamage (assignments : Array (Target × Nat))
  /-- Activate a non-mana activated ability of a permanent (CR 602). -/
  | activate (id : ObjectId) (abilityIdx : Nat)
  /-- Unlock a locked door of a Room permanent you control as a special action (CR 116.2m / 709.5). -/
  | unlockDoor (id : ObjectId) (rightDoor : Bool)
  /-- Pay the locked-in cost of a proposed spell or ability (CR 601.2h / 602.2b). -/
  | pay
  /-- After `pay`, sacrifice an artifact or creature to finish paying
  (CR 601.2h / 602.2b), a creature a resolved trigger requires, or a creature
  as a resolving effect. -/
  | sacrifice (id : ObjectId)
  /-- Choose to pay extra generic mana rather than the non-mana option
  (sacrifice or discard) as an additional cost (CR 601.2b). `true` pays
  the generic alternative; `false` sacrifices or discards. -/
  | chooseAdditionalCost (payGeneric : Bool)
  /-- `defender` is the destination when `each` is omitted or an entry is
  `none`. `each[i]` is the player `ids[i]` attacks (CR 508.1).
  `planeswalkers[i]`, when set, is the planeswalker `ids[i]` attacks instead
  (CR 506.3 / 508.1b). -/
  | declareAttackers (ids : Array ObjectId) (defender : Option PlayerId := none)
      (each : Array (Option PlayerId) := #[])
      (planeswalkers : Array (Option ObjectId) := #[])
      (exert : Array ObjectId := #[])
  | declareBlockers (assignments : Array (ObjectId × ObjectId))
  /-- Announce combat damage assignment (CR 510.1). Omitted sources use a
  legal default; listed sources must divide their power among legal creature
  recipients (and leftover to the defending player only with trample). -/
  | assignCombatDamage (assignments : Array CreatureCombatAssignment)
  /-- Keep this hand as the opening hand (CR 103.5). -/
  | keep
  /-- Choose which legendary permanent to keep under the legend rule (CR 704.5j). -/
  | keepLegend (id : ObjectId)
  /-- Put waiting triggered abilities on the stack in this candidate index order
  (0-based indices into the controller's waiting trigger batch; first listed is
  put first, so it is farthest from the top) (CR 603.3b). -/
  | stackTriggers (order : Array Nat)
  /-- Declare a London mulligan; it is taken after every remaining player has
  declared (CR 103.5). -/
  | takeMulligan
  /-- Put these cards on the bottom after a mulligan, first listed = new bottom. -/
  | putOnBottom (ids : Array ObjectId)
  /-- Finish scrying: `top` (last = new top) go on top of the library in that
  order; `bottom` (first = new bottom) go to the bottom (CR 701.22). -/
  | scry (top : Array ObjectId) (bottom : Array ObjectId)
  /-- Finish surveilling: `top` (last = new top) go on top of the library in
  that order; `graveyard` go to the graveyard in that order (CR 701.25). -/
  | surveil (top : Array ObjectId) (graveyard : Array ObjectId)
  /-- Finish fatesealing: `top` (last = new top) go on top of the chosen opponent's
  library in that order; `bottom` (first = new bottom) go to the bottom of that
  opponent's library in that order (CR 701.29a). -/
  | fateseal (top : Array ObjectId) (bottom : Array ObjectId)
  /-- Finish one time travel (CR 701.56a): put a time counter on each object in
  `addIds` and remove a time counter from each object in `removeIds` simultaneously. -/
  | timeTravel (addIds : Array ObjectId) (removeIds : Array ObjectId)
  /-- Discard this card from hand; if a pending “may discard, then draw” is
  waiting, draw afterward (CR 701.9). -/
  | discard (id : ObjectId)
  /-- Decline an optional “you may discard a card”, or choose no target for an
  “up to one” trigger (CR 608.2d / 601.2c). -/
  | decline
  /-- Agree to an optional action offered while an effect resolves. -/
  | accept
  /-- Pay a pending generic-mana “you may pay” or “unless pays” cost. -/
  | payGeneric
  /-- Put the pending card on top of its owner's library. -/
  | chooseTop
  /-- Put the pending card on the bottom of its owner's library. -/
  | chooseBottom
  /-- Attach this Equipment, or tap these Humans. -/
  | choosePermanents (ids : Array ObjectId)
  /-- Pay (`true`) or decline (`false`) an alternative casting cost (Morph CR 702.37a
  or Impending CR 702.176a). -/
  | announceAlternativeCast (pay : Bool)
  /-- Pay (`true`) or decline (`false`) the optional kicker cost. -/
  | announceKicker (kick : Bool)
  /-- Announce how many times to pay a repeatable optional additional cost
  (multikicker CR 702.33c, squad CR 702.157a, or replicate CR 702.56a). -/
  | announceRepeatableCost (times : Nat)
  /-- Exile this card from hand using its Suspend special action (CR 702.62a / 116.2f). -/
  | suspend (id : ObjectId)
  /-- Pay `{2}` and exile this card with Foretell from hand face down as a special action (CR 702.143a / 116.2h). -/
  | foretell (id : ObjectId)
  /-- Pay the plot cost and exile this card face up as a plotted card at sorcery speed (CR 702.170a / 116.2k).
  When `useLibraryPlotCost := none` (default), automatically selects the sole payable plot cost or
  prompts via `OptionChoiceKind.plotCost` when multiple distinct plot costs are payable (Fblthp ruling 10618).
  Pass `some false` / `some true` to explicitly select the printed or library-granted plot cost. -/
  | plot (id : ObjectId) (useLibraryPlotCost : Option Bool := none)
  /-- Pay `{3}` at sorcery speed to put your revealed companion from outside the game into hand (CR 702.139a / 116.2g). -/
  | companionToHand
  /-- Promise a gift to this opponent, or `none` to decline. -/
  | announceGift (to : Option PlayerId)
  /-- Pay (`true`) or decline (`false`) the optional teamwork cost. -/
  | announceTeamwork (pay : Bool)
  | concede
  /-- Supply the order or chosen object for a pending random event
  (`--norandom`). An empty list keeps the current order of a shuffle. -/
  | supplyOrder (ids : Array ObjectId)
  /-- Supply an index for a pending `chooseIndex` random event (`--norandom`). -/
  | supplyIndex (i : Nat)
  /-- Name a card (CR 201.4), e.g. for Meddling Mage. -/
  | chooseName (name : String)
  /-- Choose which applicable replacement or prevention effect to apply next (CR 616.1). -/
  | chooseReplacement (id : ReplacementId)

end Mtg.Engine
