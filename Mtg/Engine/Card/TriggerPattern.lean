import Mtg.Engine.Card.Expr

/-!
# Unified trigger patterns and batch groupings (CR 603 / 605.1b / 700.1 / 715.2b)

Declarative trigger matching over `RulesEvent` families using the Layer-1
expression algebra (`ObjectPred`, `PlayerFilter`, `RecipientFilter`,
`Condition`).

Includes:
- `TriggerWord` (`.when` / `.whenever` / `.at`, CR 603.1);
- `BatchGrouping` (CR 603.2c / 700.1 / 715.2b counter thresholds);
- `TriggerLimit` (CR 603.2h per-turn caps);
- `TriggerPattern` (`< 100` constructors), with structural:
  - `usesLookBack` (exact CR 603.10a–f look-back classification),
  - `triggersOnActivatedManaAbilityOrManaAdded` (CR 605.1b criterion 2),
  - `isAnotherAbilityTriggering` (CR 603.3b part 2),
  - functorial `HasTextChange` (canonical `ToOracle` lives in `Mtg.Engine.Card.TargetTriggerPrint`);
- Roman numeral chapter helpers (`parseRomanNumeral`, `parseChapterNumbers`,
  `romanNumeral`, `formatChapterRoman`, CR 715.2).
-/

namespace Mtg.Engine

/-! ## Roman numeral helpers for Saga chapters (CR 715.2) -/

/-- Parse one Roman chapter numeral (`I`–`X`). Returns `0` when unrecognized. -/
def parseRomanNumeral (s : String) : Nat :=
  match s.replace " " "" with
  | "I" => 1
  | "II" => 2
  | "III" => 3
  | "IV" => 4
  | "V" => 5
  | "VI" => 6
  | "VII" => 7
  | "VIII" => 8
  | "IX" => 9
  | "X" => 10
  | _ => 0

/-- Chapter numbers on a printed Saga line (`I`, `III, IV`, `I, II, III, IV`). -/
def parseChapterNumbers (roman : String) : Array Nat :=
  (roman.splitOn ",").toArray |>.map parseRomanNumeral |>.filter (· != 0)

/-- Roman numeral for a chapter count (`4` → `IV`). `0` is empty. -/
def romanNumeral (n : Nat) : String :=
  Id.run do
    let mut n := n
    let mut acc : String := ""
    let digits : Array (Nat × String) := #[
      (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")
    ]
    for (v, s) in digits do
      while n >= v do
        acc := acc ++ s
        n := n - v
    return acc

/-- Format a chapter number list as `"I"` or `"II, III"` (CR 715.2). -/
def formatChapterRoman (ns : Array Nat) : String :=
  String.intercalate ", " (ns.toList.map romanNumeral)

/-! ## Core trigger metadata enums -/

/-- Leading word of a triggered ability (CR 603.1). -/
inductive TriggerWord where
  | when
  | whenever
  | at
deriving DecidableEq, Inhabited, BEq

/-- How a triggered ability batches simultaneous occurrences in a rules-event
batch (CR 603.2c / 700.1 / 715.2b). -/
inductive BatchGrouping where
  /-- Triggers once per matching event occurrence (CR 603.2c). -/
  | perOccurrence
  /-- Triggers once per batch when one or more matching events occur (CR 700.1 / 603.2c). -/
  | oncePerBatch
  /-- Triggers once per distinct matching player in the batch (CR 700.1). -/
  | perPlayerInBatch
  /-- Triggers once per distinct matching source/object in the batch (CR 603.2c). -/
  | perSourceInBatch
  /-- CR 715.2b counter-threshold trigger (Sagas / Plans): fires for each `n ∈ chapters`
  such that the permanent had `< n` `kind` counters before the event and `≥ n` after. -/
  | counterThreshold (kind : CounterKind) (chapters : Array Nat)
deriving Inhabited, BEq

/-- Per-turn frequency cap on a triggered ability (CR 603.2h). -/
inductive TriggerLimit where
  | unlimited
  /-- "This ability triggers only once each turn." -/
  | onceEachTurn
  /-- "This ability triggers only once." (once for this permanent's lifetime on the battlefield). -/
  | once
  /-- "Do this only once each turn." (keeps triggering until the controller chooses
  to perform the optional action, MSH 69). -/
  | optionalOnceEachTurn
  /-- Triggers only on the `n`th occurrence of the event each turn (e.g. second card drawn). -/
  | nthEachTurn (n : Nat)
  /-- "This ability triggers only `n` times each turn." (CR 603.2i, e.g. Nadu, Winged Wisdom: `n = 2`). -/
  | timesEachTurn (n : Nat)
deriving DecidableEq, Inhabited, BEq

/-! ## Stratified sub-specs for `TriggerPattern` -/

/-- Whose turn a step/phase trigger watches (CR 500 / 603.1). -/
inductive TurnOwnerSpec where
  | player (who : PlayerFilter)
  | controllerOf (obj : ObjectExpr)
  | enchantedPlayer
deriving Inhabited, BEq, HasTextChange

/-- Endpoint zone constraint for `TriggerPattern.zoneChange`. -/
inductive ZoneEndpointSpec where
  | any
  | inZones (zones : ZoneSetSpec)
  | notIn (zone : ZoneKind)
deriving Inhabited, BEq, HasTextChange

namespace ZoneEndpointSpec

/-- Convenience constructor for a single zone kind with unrestricted owner. -/
def ofZone (z : ZoneKind) : ZoneEndpointSpec :=
  .inZones { zones := #[z], owner := .any }

/-- Convenience constructor for a single zone kind owned by `who`. -/
def ofOwnedZone (z : ZoneKind) (who : PlayerFilter) : ZoneEndpointSpec :=
  .inZones { zones := #[z], owner := .matching who }

def battlefield : ZoneEndpointSpec := ofZone .battlefield
def stack : ZoneEndpointSpec := ofZone .stack
def graveyard : ZoneEndpointSpec := ofZone .graveyard
def yourGraveyard : ZoneEndpointSpec := ofOwnedZone .graveyard .you
def hand : ZoneEndpointSpec := ofZone .hand
def library : ZoneEndpointSpec := ofZone .library
def exile : ZoneEndpointSpec := ofZone .exile

/-- True iff this endpoint matches exclusively `.battlefield`. -/
def isBattlefieldOnly : ZoneEndpointSpec → Bool
  | .inZones zs => !zs.zones.isEmpty && zs.zones.all (· == .battlefield)
  | _ => false

/-- True iff this endpoint matches exclusively `.stack`. -/
def isStackOnly : ZoneEndpointSpec → Bool
  | .inZones zs => !zs.zones.isEmpty && zs.zones.all (· == .stack)
  | _ => false

/-- True iff this endpoint matches exclusively `.graveyard`. -/
def isGraveyardOnly : ZoneEndpointSpec → Bool
  | .inZones zs => !zs.zones.isEmpty && zs.zones.all (· == .graveyard)
  | _ => false

/-- True iff every zone permitted by this endpoint is a public zone (CR 400.2). -/
def isPublicOnly : ZoneEndpointSpec → Bool
  | .inZones zs => !zs.zones.isEmpty && zs.zones.all ZoneKind.isPublic
  | _ => false

/-- True iff this endpoint can target a hand or library zone (CR 603.10a). -/
def targetsHandOrLibrary : ZoneEndpointSpec → Bool
  | .inZones zs => zs.zones.any (fun z => z == .hand || z == .library)
  | _ => false

end ZoneEndpointSpec

/-- Attack destination filter for `TriggerPattern.attacks` (CR 508.3). -/
inductive AttackTargetFilter where
  | any
  | player (who : PlayerFilter)
  | playerOrPlaneswalker (who : PlayerFilter)
  /-- Attacking any battle (CR 310.8 / 508.1b, e.g. Thrashing Frontliner, War-Trained Slasher). -/
  | battle
deriving Inhabited, BEq, HasTextChange

/-- Player action watched by `TriggerPattern.playerAction`. -/
inductive PlayerActionTrigger where
  | scry
  /-- CR 701.22 (The Temporal Anchor): Player chooses to put one or more cards on the bottom of their library while scrying (binds `eventAmount` to the number put on bottom). -/
  | scryToBottom
  | surveil
  | proliferate
  /-- CR 701.56a: Player time travels. -/
  | timeTravel
  | ringTempts
  | chooseRingBearer
  | manaAdded
  | losesGame
  | faceDilemma
  | randomAction
  | searchOwnLibrary
  /-- CR 700.13: Player commits a crime by targeting an opponent, something an opponent controls, or a card in an opponent's graveyard. -/
  | commitCrime
  /-- CR 726: Player becomes the monarch (e.g. Garland, Royal Kidnapper). -/
  | becomesMonarch
  /-- CR 705.2: Player wins a coin flip (e.g. Setzer, Wandering Gambler). -/
  | winCoinFlip
  /-- CR 701.62: Player manifests dread (triggers even if 0 or 1 cards in library, e.g. Paranormal Analyst). -/
  | manifestDread
  /-- CR 700.14: Player expends `threshold` (cumulative mana spent to cast spells this turn crosses from `< threshold` to `≥ threshold`). -/
  | expend (threshold : Nat)
  /-- CR 701.61: Player forages (exiles three cards from graveyard or sacrifices a Food). -/
  | forage
  /-- CR 702.174c: Player gives a gift (instant/sorcery with promised gift resolves, or permanent's gift ETB trigger resolves). -/
  | giveGift
  /-- CR 701.59: Player collects evidence (as a cost or effect, even for X = 0; Evidence Examiner, Surveillance Monitor). -/
  | collectEvidence
  /-- CR 701.16: Player investigates (Erdwal Illuminator). -/
  | investigate
  /-- CR 701.30: Player wins a clash (Marvo, Deep Operative). -/
  | winClash
  /-- CR 701.57: Player finishes discovering (Curator of Sun's Creation; binds `eventAmount` to the discover value). -/
  | discover
  /-- CR 701.38: Players finish voting (Erestor of the Council, Model of Unity; binds `triggerVotes`). -/
  | finishVoting
deriving DecidableEq, Inhabited, BEq

/-- Activated-ability category watched by `TriggerPattern.activateAbility`. -/
inductive ActivatedTriggerKind where
  | any
  | loyalty (minRemoved : Nat := 0)
  | manaAbility
  | nonMana
  /-- CR 106.12 / 605.1b: activating a mana ability that includes `{T}` in its cost
  (or any ability of a matching permanent producing mana when `requireTap := false`, e.g. Caged Sun),
  optionally filtering to a specific produced mana type (e.g. `{C}` on Forsaken Monument)
  or to the color chosen on the trigger source (`chosenColor := true`, e.g. Gauntlet of Power / Caged Sun). -/
  | tappedForMana (manaType? : Option ManaType := none) (chosenColor : Bool := false)
      (requireTap : Bool := true)
  /-- Activating a power-up ability (CR 702.193, e.g. Marvel Boy, Noh-Varr). -/
  | powerUp
  /-- Activating an exhaust ability (CR 702.177, e.g. Afterburner Expert, Rangers' Refueler). -/
  | exhaust
  /-- Activating an exhaust ability that isn't a mana ability (CR 702.177 / 605.1a, e.g. Pit Automaton). -/
  | exhaustNonMana
deriving DecidableEq, Inhabited, BEq

/-- Stack source category watched by `TriggerPattern.becomesTarget`. -/
inductive TargetingSourceKind where
  | spellOrAbility
  | spell
  | ability
  | activatedAbility
  /-- CR 702.165a backup ETB triggered ability (e.g. Mirror-Shield Hoplite). -/
  | backupAbility
deriving DecidableEq, Inhabited, BEq

/-- Target subject watched by `TriggerPattern.becomesTarget`. -/
inductive TargetSubjectFilter where
  | object (pred : ObjectPred)
  | playerOrPermanent
deriving Inhabited, BEq, HasTextChange

/-! ## Unified `TriggerPattern` (`< 100` tag budget) -/

/-- Declarative trigger condition matching `RulesEvent` families (CR 603). -/
inductive TriggerPattern where
  /-- An object moves between zones (CR 603.6a, 603.6c, 603.10a, 700.4).
  When `enteredTapped?` is `some true`, matches only permanents that entered tapped
  (e.g. Amulet of Vigor); when `some false`, only permanents that entered untapped
  (e.g. Charismatic Conqueror). -/
  | zoneChange (subject : ObjectPred) (fromZone toZone : ZoneEndpointSpec)
      (verb? : Option ZoneVerb := none) (actor? : Option PlayerFilter := none)
      (causedBySpellOrAbilityOf? : Option PlayerFilter := none)
      (enteredTapped? : Option Bool := none)
  /-- A player creates one or more matching tokens (CR 111 / 701.7). -/
  | createTokens (who : PlayerFilter) (tokenPred : ObjectPred := .anyObject)
  /-- A player sacrifices a matching permanent (CR 603.10a / 701.21). -/
  | sacrifice (who : PlayerFilter) (subject : ObjectPred)
  /-- A player draws a card (CR 121). `exceptFirstDrawStep` excludes the first
  card drawn in each of that player's draw steps. `nthEachTurn?` restricts to
  the Nth card drawn by that player in a turn (e.g. Emerald Collector). -/
  | drawCard (who : PlayerFilter) (exceptFirstDrawStep : Bool := false)
      (nthEachTurn? : Option Nat := none)
  /-- A player discards a matching card (CR 701.9). `mustBeCycle := true` matches
  only discards paying a cycling cost (CR 702.29a). -/
  | discard (who : PlayerFilter) (cardPred : ObjectPred := .anyObject)
      (mustBeCycle : Bool := false)
  /-- A matching permanent becomes tapped (CR 603.2e). When `byPlayer?` is `some pf`, matches only
  when an effect instructs a player matching `pf` to tap an untapped permanent (WOE *Hylda of the
  Icy Crown*, *Icewrought Sentry*, *Sharae of Numbing Depths*, *Solitary Sanctuary*). -/
  | becomesTapped (subject : ObjectPred) (onlyDuringYourTurn : Bool := false)
      (firstTimeThisTurn : Bool := false) (costKind? : Option CostKind := none)
      (byPlayer? : Option PlayerFilter := none)
  /-- A matching permanent becomes untapped (CR 603.2e). When `duringYourUntapStep := true`
  (The Millennium Calendar), matches only during the controller's untap step. -/
  | becomesUntapped (subject : ObjectPred) (duringYourUntapStep : Bool := false)
  /-- A matching permanent phases out (CR 603.10b / 702.26). -/
  | phasesOut (subject : ObjectPred)
  /-- A matching permanent phases in (CR 702.26, e.g. King of the Oathbreakers). -/
  | phasesIn (subject : ObjectPred)
  /-- An attachment becomes unattached (CR 603.10c). -/
  | becomesUnattached (attachment : ObjectPred) (fromHost : ObjectPred := .anyObject)
  /-- An attachment becomes attached to a matching permanent (CR 701.3 / 303.4, e.g. Assimilation Aegis,
  Eriette, the Beguiler). When `hostMvLeAttachmentMv := true`, requires the host permanent's mana value
  to be less than or equal to the attachment's mana value. -/
  | becomesAttached (attachment : ObjectPred) (toHost : ObjectPred := .anyObject)
      (hostMvLeAttachmentMv : Bool := false)
  /-- A matching card becomes plotted (CR 702.170b, e.g. Aloe Alchemist, Longhorn Sharpshooter). -/
  | becomesPlotted (subject : ObjectPred := .sameAs .this)
  /-- A player loses control of a permanent (CR 603.10d), optionally restricting to `newController?` gaining control. -/
  | controlLost (subject : ObjectPred) (formerController : PlayerFilter := .you)
      (newController? : Option PlayerFilter := none)
  /-- One or more counters are put on a matching permanent (or player when `includePlayers := true`,
  e.g. All Will Be One) (CR 122.6 / 715.2b). -/
  | putCounters (putter? : Option PlayerFilter) (counterKind? : Option CounterKind)
      (subject : ObjectPred) (includePlayers : Bool := false)
  /-- A player matching `who` gets one or more counters of `kind` (e.g. `"Whenever you get one or more {E}"`,
  CR 122.6, Aether Revolt). Binds `eventAmount` to the number of counters received. -/
  | getPlayerCounters (who : PlayerFilter) (kind : CounterKind)
  /-- A player matching `who` rolls a die with result `≥ minResult` (CR 706, e.g. Mr. House).
  Binds `eventAmount` to the die result. -/
  | rollDie (who : PlayerFilter) (minResult : Nat := 1)
  /-- The last counter of `kind` is removed from a matching permanent (CR 702.63a Vanishing). -/
  | lastCounterRemoved (kind : CounterKind) (subject : ObjectPred := .sameAs .this)
  /-- A counter (of `counterKind?`, or any kind when `none`) is removed from a matching object
  (in any zone, e.g. Watcher of Hours while exiled), optionally by `remover?` (CR 122.1 / 702.62). -/
  | counterRemoved (remover? : Option PlayerFilter := none) (counterKind? : Option CounterKind := none)
      (subject : ObjectPred := .sameAs .this)
  /-- Damage that would be dealt to `recipient` is prevented (CR 615, e.g. Selfless Squire).
  Binds `eventAmount` to the amount of damage prevented. -/
  | damagePrevented (recipient : RecipientFilter := .any)
  /-- A matching permanent is championed with `byObj` (CR 702.72c, e.g. Mistbind Clique). -/
  | championed (subject : ObjectPred) (byObj : ObjectPred := .sameAs .this)
  /-- One or more matching creatures are declared as attackers (CR 508.3). When `otherAttackerPred?`
  is `some p`, requires at least one other creature matching `p` to be declared as an attacker
  alongside `attacker` (e.g. Valor's Reach Tag Team: "this token and at least one other creature token"). -/
  | attacks (attacker : ObjectPred) (target : AttackTargetFilter := .any)
      (alone : Bool := false) (minAttackers : Nat := 1)
      (minTotalPower? : Option Int := none)
      (mustIncludeSelf : Bool := false)
      (exactAttackers? : Option Nat := none)
      (firstTimeEachTurn : Bool := false)
      (otherAttackerPred? : Option ObjectPred := none)
  /-- A matching creature and at least one other creature with power greater than that creature's
  power attack (CR 702.149a Training). -/
  | attacksWithGreaterPower (subject : ObjectPred)
  /-- One or more matching creatures attack and aren't blocked in declare blockers step (CR 509.1h, e.g. Coveted Jewel). -/
  | attackersUnblocked (attacker : ObjectPred := .hasType .creature)
      (target : AttackTargetFilter := .any)
  /-- A matching creature connives (CR 701.50, e.g. Glorious Purpose, Iron Monger, Ultron Unlimited). -/
  | connives (subject : ObjectPred)
  /-- A matching creature explores (CR 701.44, e.g. Merfolk Cave-Diver, Nicanzil). When
  `revealedCardPred?` is `some p`, triggers only if a card was revealed and matched `p` as revealed. -/
  | explores (subject : ObjectPred) (revealedCardPred? : Option ObjectPred := none)
  /-- A matching creature evolves (CR 702.100b, e.g. Renegade Krasis). -/
  | evolves (subject : ObjectPred)
  /-- A matching creature trains — a resolving training ability puts one or more +1/+1 counters on
  it (CR 702.149c, e.g. Savior of Ollenbock). -/
  | trains (subject : ObjectPred)
  /-- A matching creature mentors a matching creature — a mentor ability of `mentor` resolves
  targeting `mentored` (CR 702.134, e.g. Aegis of the Legion). Binds `triggerSubject` to `mentored`. -/
  | mentors (mentor : ObjectPred) (mentored : ObjectPred := .hasType .creature)
  /-- A matching creature mutates (CR 702.140d, e.g. Gemrazer). -/
  | mutates (subject : ObjectPred)
  /-- A matching creature is declared as a blocker (CR 509.1). -/
  | blocks (blocker : ObjectPred)
  /-- A matching creature blocks a matching attacking creature (CR 509.3a, e.g. Brimaz, King of Oreskos).
  Triggers once per matching blocked attacker with `triggerSubject` bound to that attacking creature. -/
  | blocksCreature (blocker : ObjectPred) (attacker : ObjectPred := .hasType .creature)
  /-- A matching attacking creature becomes blocked (by at least `minBlockers` creatures; CR 509.3c). -/
  | becomesBlocked (attacker : ObjectPred) (minBlockers : Nat := 1)
  /-- A matching attacking creature becomes blocked by a matching blocking creature
  (CR 509.3d / 702.25a Flanking). Triggers once per matching blocking creature with
  `triggerSubject` bound to that blocking creature. -/
  | becomesBlockedBy (attacker : ObjectPred) (blocker : ObjectPred)
  /-- A matching permanent gains a designation (e.g. `"When this Class becomes level 2"`, CR 717.2a;
  `"becomes saddled for the first time each turn"`, Stubborn Burrowfiend). -/
  | becomesDesignation (subject : ObjectPred) (tag : PermanentDesignationTag)
      (firstTimeEachTurn : Bool := false)
  /-- A matching creature saddles a Mount or crews a Vehicle (CR 702.171 / 702.122,
  e.g. Canyon Vaulter, Reckless Velocitaur). Binds `triggerSubject` to the Mount or Vehicle. -/
  | saddlesOrCrews (crewMember : ObjectPred) (targetPred : ObjectPred := .any #[.hasSubtype (.literal .mount), .hasSubtype (.literal .vehicle)])
      (duringYourMainPhase : Bool := false)
  /-- A matching permanent is exerted by a player matching `who` (CR 701.43a–d).
  When `asItAttacksOnly = true`, models the linked `"You may exert [this creature] as it attacks.
  When you do, ..."` triggered ability (CR 701.43d / 607.2h), matching only attack-declaration
  exertions (`EventCause.turnBased .declareAttackers`). -/
  | exerts (subject : ObjectPred) (who : PlayerFilter := .you) (asItAttacksOnly : Bool := false)
  /-- A matching creature exploits a matching creature (CR 702.110b, e.g. Overcharged Amalgam). -/
  | exploits (exploiter : ObjectPred) (sacrificed : ObjectPred := .hasType .creature)
  /-- A matching permanent transforms or converts (optionally into face named `faceName?`
  or into an object matching `intoPred?`, CR 701.27f / 701.28a / 712). -/
  | transformsInto (subject : ObjectPred) (faceName? : Option String := none)
      (intoPred? : Option ObjectPred := none)
  /-- A matching face-down permanent is turned face up (CR 702.37e / 708.8).
  When `actor?` is `some who`, restricts to a player matching `who` turning it face up
  (e.g. Growing Dread: `"Whenever you turn a permanent face up"`). -/
  | turnedFaceUp (subject : ObjectPred) (actor? : Option PlayerFilter := none)
  /-- Damage is dealt from `source` to `recipient` (CR 120 / 510.2). When `equalToToughness := true`
  (Taii Wakeen, Perfect Shot), requires damage dealt to that creature in this event to equal its toughness.
  When `sourceOnlySingleTarget?` is `some p` (Imodane, the Pyrohammer), requires the source spell to
  target only a single permanent matching `p` (and that permanent is the recipient). -/
  | damageDealt (source : ObjectPred := .anyObject) (recipient : RecipientFilter := .any)
      (combatOnly : Bool := false) (noncombatOnly : Bool := false)
      (duringYourTurn : Bool := false) (exactAmount? : Option Nat := none)
      (minAmount? : Option Nat := none) (equalToToughness : Bool := false)
      (sourceOnlySingleTarget? : Option ObjectPred := none)
      (firstTimeEachTurn : Bool := false)
  /-- Excess damage (CR 120.10, `excess > 0`) is dealt from `source` to `recipient`
  (e.g. Magmatic Galleon). -/
  | excessDamageDealt (source : ObjectPred := .anyObject) (recipient : RecipientFilter := .any)
      (noncombatOnly : Bool := false)
  /-- A matching object is exiled from `fromZone` while its controller is activating an ability
  whose cost carries `costKind` (e.g. Market Gnome exiled while activating a craft ability). -/
  | exiledWhileActivating (subject : ObjectPred) (fromZone : ZoneEndpointSpec) (costKind : CostKind)
  /-- A player gains life (CR 119). When `causedBySpell?` is `some pred` (e.g. Firesong and
  Sunspeaker), triggers only when a spell matching `pred` (its cost, effect, replacement-modified
  cost/effect, or lifelink damage it caused, not a triggered ability of that card) caused that
  life gain. -/
  | gainLife (who : PlayerFilter) (causedBySpell? : Option ObjectPred := none)
  /-- A player loses life (CR 119). When `duringTheirTurnOnly`, restricts to life lost during that
  player's own turn; when `firstTimeEachTurn`, triggers only on the first life-loss event for that
  player during that turn (e.g. Valgavoth, Harrower of Souls). -/
  | loseLife (who : PlayerFilter) (exactAmount? : Option Nat := none)
      (fromSpellOrAbilityOf? : Option PlayerFilter := none)
      (duringTheirTurnOnly : Bool := false) (firstTimeEachTurn : Bool := false)
  /-- A player casts a matching spell (CR 601.2i). -/
  | castSpell (caster : PlayerFilter) (spell : ObjectPred := .anyObject)
      (fromZone? : Option ZoneKind := none) (manaSpent? : Option ManaSpentPred := none)
      (mustBePrepared : Bool := false) (nthOfFilter? : Option Nat := none)
      (targets? : Option RecipientFilter := none)
      (manaSymbolColor? : Option Color := none)
      (duringTurnOf? : Option PlayerFilter := none)
      (hasXInManaCost : Bool := false)
      (notFromZone? : Option ZoneKind := none)
      (onlySingleTarget : Bool := false)
      (requireTargets : Bool := false)
      (notOwnedByCaster : Bool := false)
      (otherThanFirst : Bool := false)
  /-- A player copies a matching spell on the stack (CR 707.10, e.g. Kalamax, Archmage Emeritus). -/
  | copySpell (copier : PlayerFilter) (spell : ObjectPred := .anyObject)
  /-- A player plays a matching land (CR 305.1, e.g. Burgeoning — does not fire on put-onto-battlefield). -/
  | playLand (who : PlayerFilter) (land : ObjectPred := .hasType .land)
      (fromZone? : Option ZoneKind := none) (notFromZone? : Option ZoneKind := none)
  /-- A player activates an ability of a matching source (CR 602 / 605.1b).
  When `permanentOnly := true` (e.g. Wizened Mentor), requires the source to be a permanent on the battlefield.
  When `fromZone? := some z` (e.g. Neerdiv, Devious Diver), requires the source to be in zone `z`.
  When `targets? := some rf` (e.g. Ertha Jo, Frontier Mentor), requires the activated ability to target a matching recipient. -/
  | activateAbility (activator : PlayerFilter) (source : ObjectPred := .anyObject)
      (kind : ActivatedTriggerKind := .any) (hasXInManaCost : Bool := false)
      (permanentOnly : Bool := false) (fromZone? : Option ZoneKind := none)
      (targets? : Option RecipientFilter := none)
      (onlySingleTarget : Bool := false)
      (sacrificedPermanent : Bool := false)
  /-- A permanent or player becomes the target of a spell or ability (CR 603.2).
  When `firstTimeEachTurn := true` (Valiant, BLB), matches only the first time that
  permanent became the target of a spell or ability controlled by `byController` this turn.
  When `onlyTarget := true` (Agrus Kos, Eternal Soldier), matches only when the targeting
  spell or ability targets this subject and no other object or player. -/
  | becomesTarget (subject : TargetSubjectFilter) (byController : PlayerFilter)
      (sourceKind : TargetingSourceKind := .spellOrAbility)
      (firstTimeEachTurn : Bool := false)
      (onlyTarget : Bool := false)
  /-- A spell is countered (CR 603.10e). When `bySpellOrAbilityOf?` is `some pf` (e.g. Baral,
  Chief of Compliance), triggers only when a spell or ability controlled by a player matching `pf`
  countered the spell. -/
  | spellCountered (spell : ObjectPred := .anyObject)
      (bySpellOrAbilityOf? : Option PlayerFilter := none)
  /-- A player performs a keyword/resource action (scry, surveil, investigate, win a clash,
  proliferate, Ring, mana added, loses the game per CR 603.10f, faces a dilemma, random action, or
  searches their library). When `firstTimeEachTurn := true`, triggers only the first time that
  player performs that action during the turn (e.g. Whispering Snitch, Erdwal Illuminator). -/
  | playerAction (who : PlayerFilter) (action : PlayerActionTrigger)
      (duringYourTurn : Bool := false) (firstTimeEachTurn : Bool := false)
  /-- A player performs one of the specified bending actions (CR 701.65–67 / 702.189). -/
  | bend (who : PlayerFilter) (kinds : Array BendingKind)
  /-- Beginning of a step on a matching player's turn (CR 500 / 603.1).
  When `firstOnly := true`, matches only the first such step each turn (e.g. Paradox Haze).
  When `firstOfGame := true`, matches only the first such step of the game (Two Streams Facility). -/
  | stepBegins (step : Step) (whoseTurn : TurnOwnerSpec) (firstOnly : Bool := false)
      (firstOfGame : Bool := false)
  /-- The final chapter ability of a matching Saga resolves (CR 715.2). -/
  | stackObjectResolves (pred : ObjectPred)
  /-- Another triggered ability triggers (CR 603.3b part 2). When `causeAttacking := true`,
  matches only triggered abilities caused by a creature attacking (e.g. Firebender Ascension). -/
  | abilityTriggers (source : ObjectPred := .anyObject) (causeAttacking : Bool := false)
  /-- State-triggered ability (CR 603.8, e.g. Nine Lives: triggers whenever `cond`
  holds and an instance of this ability isn't already on the stack). -/
  | stateCondition (cond : Condition)
  /-- Two or more creatures controlled by `controller` attack in a band (CR 702.22, MB2 Chatzuk). -/
  | attacksInBand (controller : PlayerFilter := .you) (minCreatures : Nat := 2)
  /-- A player matching `payer` pays a mana tax from a spell or permanent controlled by `sourceController` (MB2 Tax Taker). -/
  | paysTax (payer : PlayerFilter := .opponent) (sourceController : PlayerFilter := .you)
  /-- A player matching `who` plays a land or casts a spell matching `cardPred` (MB2 DCI, Rendmaw). -/
  | playLandOrCastSpell (who : PlayerFilter := .you) (cardPred : ObjectPred := .anyObject)
  /-- A spell controlled by `who` resolves and causes them to gain card advantage (MB2 Toofer). -/
  | gainCardAdvantage (who : PlayerFilter := .you)
  /-- One or more cards enter or leave the zone enchanted by this Aura (MB2 Zone of Flame). -/
  | enchantedZoneCardMove
  /-- CR 709.5h: This specific door of a Room permanent becomes unlocked (either on the battlefield
  or as it enters from casting that half). -/
  | unlockThisDoor
  /-- CR 709.5i: A player matching `who` fully unlocks a Room (unlocking a door while the other
  door is already unlocked, or unlocking both simultaneously; Eerie). -/
  | fullyUnlockRoom (who : PlayerFilter := .you)
  /-- CR 701.32 / 904: A player sets this scheme (when `thisScheme`) or any (non-ongoing when
  `nonOngoingOnly`) scheme in motion (DSC Archenemy schemes). -/
  | setSchemeInMotion (thisScheme : Bool := true) (nonOngoingOnly : Bool := false)
  /-- CR 702.55c: The creature haunted by this exiled card dies. -/
  | hauntedCreatureDies
  /-- CR 702.138c / 603.11: This permanent enters the battlefield after its linked
  `"[This permanent] escapes with [counters]"` replacement effect was applied
  (even if that replacement effect had no effect). -/
  | entersViaEscapeReplacement
  /-- CR 701.31 / 901.11: When a player planeswalks to this plane. -/
  | planeswalkToThis
  /-- CR 701.31 / 901.14: When a player planeswalks away from this plane (e.g. Inys Haen). -/
  | planeswalkAwayFromThis
  /-- CR 701.31 / 901.11: When a player planeswalks. -/
  | planeswalk
  /-- CR 311.7 / 901.9b: Whenever chaos ensues. -/
  | chaosEnsues
  /-- CR 312.5 / 901.11: When a player encounters this phenomenon. -/
  | encounterThis
  /-- CR 901.9: Whenever `who` rolls the planar die (optionally only a blank face when `blankOnly`). -/
  | rollPlanarDie (who : PlayerFilter := .you) (blankOnly : Bool := false)
  /-- Non-intervening trigger-time condition (CR 603.2: checked when the event
  occurs, NOT rechecked on resolution — e.g. `"while you control..."`,
  `"while you're the monarch"`, CR 702.186 `∞` harnessed). -/
  | whenCond (inner : TriggerPattern) (cond : Condition)
  /-- Disjunction of trigger patterns (e.g., `"enters or attacks"`, `"enters or dies"`).
  Each disjunct consults `pre` or `post` according to its own `usesLookBack`. -/
  | or (left right : TriggerPattern)
deriving Inhabited, BEq, HasTextChange

namespace TriggerPattern

/-! ### Structural CR queries -/

/-- Exact CR 603.10a–f look-back classification plus stack-exit resolution triggers:
- **603.10a**: leaves the battlefield (including `"dies"`), is sacrificed,
  leaves a graveyard, or a public object is put into a hand or library;
- **603.10b**: phases out;
- **603.10c**: becomes unattached;
- **603.10d**: a player loses control of an object;
- **603.10e**: a spell is countered;
- **603.10f**: a player loses the game;
- **702.55a / 113.6**: an instant or sorcery spell is put into a graveyard during
  its resolution (whose Haunt ability functions on the stack and therefore inspects
  the departing spell's stack identity, types, abilities, and controller on `pre`).

Becoming tapped/untapped (**CR 603.2e**), damage dealt, entering the battlefield,
drawing/discarding cards, and casting spells are **not** look-back triggers and
evaluate `post`. For `.or a b`, callers should flatten disjuncts via `flattenOr`
so each disjunct evaluates on `pre` or `post` independently. -/
def usesLookBack : TriggerPattern → Bool
  | .zoneChange _ fromZ toZ verb? _ _ _ =>
    let fromBfOrGy : Bool :=
      match fromZ with
      | .inZones zs => !zs.zones.isEmpty && zs.zones.all (fun z => z == .battlefield || z == .graveyard)
      | _ => false
    verb? == some .sacrifice ||
      (fromZ.isBattlefieldOnly && !toZ.isBattlefieldOnly) ||
      (fromZ.isGraveyardOnly && !toZ.isGraveyardOnly && !toZ.isBattlefieldOnly) ||
      (fromBfOrGy && !toZ.isBattlefieldOnly && !toZ.isGraveyardOnly) ||
      (fromZ.isPublicOnly && toZ.targetsHandOrLibrary) ||
      (fromZ.isStackOnly && toZ.isGraveyardOnly && verb? == some .resolve)
  | .sacrifice _ _ => true
  | .exploits _ _ => true
  | .phasesOut _ => true
  | .becomesUnattached _ _ => true
  | .controlLost _ _ _ => true
  | .spellCountered _ _ => true
  | .playerAction _ .losesGame _ _ => true
  | .hauntedCreatureDies => true
  | .planeswalkAwayFromThis => true
  | .exiledWhileActivating _ fromZ _ => fromZ.isBattlefieldOnly || fromZ.isGraveyardOnly
  | .whenCond inner _ => inner.usesLookBack
  | .or a b => a.usesLookBack || b.usesLookBack
  | _ => false

/-- CR 605.1b criterion 2: true iff this trigger pattern triggers exclusively
from the activation or resolution of an activated mana ability or from mana
being added to a player's mana pool. -/
def triggersOnActivatedManaAbilityOrManaAdded : TriggerPattern → Bool
  | .activateAbility _ _ .manaAbility false _ none none false false => true
  | .activateAbility _ _ (.tappedForMana _ _ _) false _ none none false false => true
  | .playerAction _ .manaAdded _ _ => true
  | .whenCond inner _ => inner.triggersOnActivatedManaAbilityOrManaAdded
  | .or a b =>
    a.triggersOnActivatedManaAbilityOrManaAdded &&
      b.triggersOnActivatedManaAbilityOrManaAdded
  | _ => false

/-- CR 603.3b part 2: true when this trigger's condition is another ability triggering. -/
def isAnotherAbilityTriggering : TriggerPattern → Bool
  | .abilityTriggers _ _ => true
  | .whenCond inner _ => inner.isAnotherAbilityTriggering
  | .or a b => a.isAnotherAbilityTriggering || b.isAnotherAbilityTriggering
  | _ => false

/-- True when this trigger is caused by a creature attacking (e.g. Windcrag Siege Mardu). -/
def isAttackTrigger : TriggerPattern → Bool
  | .attacks .. | .attacksWithGreaterPower .. | .attacksInBand .. => true
  | .whenCond inner _ => inner.isAttackTrigger
  | .or a b => a.isAttackTrigger || b.isAttackTrigger
  | _ => false

/-- Collect all outermost CR 603.2 `.whenCond` conditions wrapping a pattern. -/
def outerWhenConds : TriggerPattern → Array Condition
  | .whenCond inner c => inner.outerWhenConds.push c
  | _ => #[]

/-- Flatten `.or` disjunctions into atomic `(pattern, whenConds)` branches,
recursively distributing any enclosing `.whenCond` over `.or` so each atomic
branch can independently check `usesLookBack` (`pre` vs `post`) and evaluate
every attached CR 603.2 condition. -/
def flattenDisjuncts : TriggerPattern → Array (TriggerPattern × Array Condition)
  | .or a b => a.flattenDisjuncts ++ b.flattenDisjuncts
  | .whenCond inner c =>
    inner.flattenDisjuncts.map fun (atom, conds) => (atom, conds.push c)
  | other => #[(other, #[])]

/-- Flatten `.or` disjunctions into individual branch patterns, distributing
any enclosing `.whenCond` over `.or` so each branch can independently check
`usesLookBack` (`pre` vs `post`). -/
def flattenOr : TriggerPattern → Array TriggerPattern
  | .or a b => a.flattenOr ++ b.flattenOr
  | .whenCond inner c => inner.flattenOr.map (TriggerPattern.whenCond · c)
  | other => #[other]

/-- Default leading trigger word for canonical Oracle rendering (CR 603.1). -/
def defaultWord : TriggerPattern → TriggerWord
  | .stepBegins _ _ _ _ => .at
  | .zoneChange (.sameAs .this) _ _ _ _ _ _
  | .zoneChange (.all #[.sameAs .this, .hasType .creature]) _ _ _ _ _ _
  | .zoneChange (.all #[.sameAs .this, .any #[.hasType .instant, .hasType .sorcery]]) _ _ _ _ _ _
  | .zoneChange (.sameAs .attachedHost) _ (.inZones { zones := #[.graveyard], .. }) _ _ _ _
  | .castSpell _ (.sameAs .this) ..
  | .spellCountered (.sameAs .this) none
  | .discard _ (.sameAs .this) _
  | .putCounters none (some .lore) (.sameAs .this) _
  | .putCounters none (some .plan) (.sameAs .this) _
  | .lastCounterRemoved _ (.sameAs .this)
  | .championed _ (.sameAs .this)
  | .becomesDesignation (.sameAs .this) _ _
  | .becomesPlotted (.sameAs .this)
  | .unlockThisDoor
  | .setSchemeInMotion true _
  | .hauntedCreatureDies
  | .entersViaEscapeReplacement
  | .planeswalkToThis
  | .planeswalkAwayFromThis
  | .planeswalk
  | .encounterThis
  | .exiledWhileActivating (.sameAs .this) _ _
  | .stateCondition _ => .when
  | .whenCond inner _ => inner.defaultWord
  | .or a b =>
    match a.defaultWord, b.defaultWord with
    | .when, .when => .when
    | _, _ => .whenever
  | _ => .whenever

/-- Human-readable stack log label for this trigger pattern. -/
def label : TriggerPattern → String
  | .zoneChange subj fromZ toZ verb? _ _ _ =>
    if toZ.isBattlefieldOnly then
      match subj with
      | .sameAs .this => "enters trigger"
      | .all #[.hasType .land, .controlledBy .you] => "landfall trigger"
      | .all #[.otherThan .this, .hasSubtype (.literal s), .controlledBy .you] =>
        s!"{s.englishName}-enters trigger"
      | .all #[.hasSubtype (.literal s), .controlledBy .you] =>
        if s == .forest then "forest-enters trigger"
        else if s == .mountain then "mountain-enters trigger"
        else s!"{s.englishName}-enters trigger"
      | .all #[.hasType .artifact, .controlledBy .you] => "artifact-enters trigger"
      | .all #[.isToken true, .controlledBy .you] => "token-enters trigger"
      | .all #[.hasType .creature, .controlledBy .you] => "creature-enters trigger"
      | .all #[.otherThan .this, .hasType .creature, .controlledBy .you] => "creature-enters trigger"
      | _ => "enters trigger"
    else if fromZ.isBattlefieldOnly && toZ.isGraveyardOnly then
      match subj with
      | .sameAs .this | .all #[.sameAs .this, .hasType .creature]
      | .sameAs .attachedHost => "dies trigger"
      | _ => "dies trigger"
    else if fromZ.isStackOnly && toZ.isGraveyardOnly && verb? == some .resolve then "haunt trigger"
    else if fromZ.isBattlefieldOnly && toZ == .hand then "return trigger"
    else if fromZ.isBattlefieldOnly then "leaves trigger"
    else if fromZ.isGraveyardOnly then "leaves-graveyard trigger"
    else if toZ.isGraveyardOnly then "graveyard trigger"
    else "zone-change trigger"
  | .createTokens _ _ => "token-creation trigger"
  | .sacrifice _ _ => "sacrifice trigger"
  | .drawCard _ _ _ => "draw trigger"
  | .discard _ _ true => "cycle trigger"
  | .discard _ _ false => "discard trigger"
  | .becomesTapped _ _ _ (some .teamwork) _ => "teamwork-tap trigger"
  | .becomesTapped (.sameAs .this) _ _ _ _ => "becomes-tapped trigger"
  | .becomesTapped (.sameAs .attachedHost) _ _ _ _ => "equipped-tapped trigger"
  | .becomesTapped _ _ _ _ _ => "tap trigger"
  | .becomesUntapped _ _ => "untap trigger"
  | .exerts _ _ _ => "exert trigger"
  | .exploits _ _ => "exploit trigger"
  | .transformsInto _ _ _ => "transform trigger"
  | .turnedFaceUp _ _ => "turn-face-up trigger"
  | .connives _ => "connive trigger"
  | .explores _ _ => "explore trigger"
  | .evolves _ => "evolve trigger"
  | .trains _ => "train trigger"
  | .mentors _ _ => "mentor trigger"
  | .mutates _ => "mutate trigger"
  | .phasesOut _ => "phases-out trigger"
  | .phasesIn _ => "phases-in trigger"
  | .becomesDesignation _ (.classLevel n) _ => s!"level-{n} trigger"
  | .becomesDesignation _ .monstrous _ => "becomes-monstrous trigger"
  | .becomesDesignation _ .renowned _ => "becomes-renowned trigger"
  | .becomesDesignation _ .saddled _ => "becomes-saddled trigger"
  | .becomesDesignation _ _ _ => "designation trigger"
  | .saddlesOrCrews _ _ _ => "saddle-or-crew trigger"
  | .becomesUnattached _ _ => "unattach trigger"
  | .becomesAttached _ _ _ => "attach trigger"
  | .becomesPlotted _ => "becomes-plotted trigger"
  | .controlLost _ _ _ => "control-lost trigger"
  | .putCounters _ (some .lore) (.sameAs .this) _ => "saga chapter"
  | .putCounters _ (some .plan) (.sameAs .this) _ => "plan trigger"
  | .putCounters _ _ _ _ => "put-counters trigger"
  | .getPlayerCounters _ _ => "get-counters trigger"
  | .rollDie _ _ => "roll-die trigger"
  | .lastCounterRemoved _ _ => "last-counter-removed trigger"
  | .counterRemoved _ _ _ => "counter-removed trigger"
  | .damagePrevented _ => "damage-prevented trigger"
  | .championed _ _ => "champion trigger"
  | .attacks _ _ true _ _ _ _ _ _ => "attacks-alone trigger"
  | .attacks _ _ _ _ (some _) _ _ _ _ => "total-power-attack trigger"
  | .attacks .. => "attack trigger"
  | .attacksWithGreaterPower _ => "training-attack trigger"
  | .attackersUnblocked _ _ => "attackers-unblocked trigger"
  | .blocks _ | .blocksCreature _ _ => "blocks trigger"
  | .becomesBlocked _ _ | .becomesBlockedBy _ _ => "becomes-blocked trigger"
  | .damageDealt _ (.object { pred := .sameAs .this, .. }) false true _ _ _ _ _ _ => "noncombat-damage trigger"
  | .damageDealt _ (.object _) _ _ _ _ _ _ _ _ => "dealt-damage trigger"
  | .damageDealt _ _ true _ _ _ _ _ _ _ => "combat-damage trigger"
  | .damageDealt _ _ _ _ _ _ _ _ _ _ => "damage trigger"
  | .excessDamageDealt _ _ _ => "excess-damage trigger"
  | .exiledWhileActivating _ _ .craft => "craft-exile trigger"
  | .exiledWhileActivating _ _ _ => "cost-exile trigger"
  | .gainLife _ _ => "gain-life trigger"
  | .loseLife _ _ _ _ _ => "lose-life trigger"
  | .castSpell _ (.sameAs .this) .. => "cast trigger"
  | .castSpell _ _ _ (some .fromTreasure) .. => "treasure-cast trigger"
  | .castSpell .. => "cast trigger"
  | .copySpell _ _ => "copy-spell trigger"
  | .playLand _ _ _ _ => "play-land trigger"
  | .activateAbility _ _ (.loyalty _) _ _ _ _ _ _ => "loyalty trigger"
  | .activateAbility _ _ _ _ _ _ _ _ _ => "activate-ability trigger"
  | .becomesTarget .playerOrPermanent _ _ _ _ => "you-target trigger"
  | .becomesTarget _ _ _ _ _ => "becomes-target trigger"
  | .spellCountered _ _ => "countered-spell trigger"
  | .playerAction _ .scry _ _ => "scry trigger"
  | .playerAction _ .scryToBottom _ _ => "scry-bottom trigger"
  | .playerAction _ .surveil _ _ => "surveil trigger"
  | .playerAction _ .investigate _ _ => "investigate trigger"
  | .playerAction _ .winClash _ _ => "clash-win trigger"
  | .playerAction _ .discover _ _ => "discover trigger"
  | .playerAction _ .proliferate _ _ => "proliferate trigger"
  | .playerAction _ .timeTravel _ _ => "time-travel trigger"
  | .playerAction _ .ringTempts _ _ => "Ring-tempts trigger"
  | .playerAction _ .chooseRingBearer _ _ => "Ring-bearer trigger"
  | .playerAction _ .manaAdded _ _ => "mana trigger"
  | .playerAction _ .losesGame _ _ => "player-loses trigger"
  | .playerAction _ .faceDilemma _ _ => "face-dilemma trigger"
  | .playerAction _ .randomAction _ _ => "random-action trigger"
  | .playerAction _ .searchOwnLibrary _ _ => "search-library trigger"
  | .playerAction _ .commitCrime _ _ => "commit-crime trigger"
  | .playerAction _ .becomesMonarch _ _ => "becomes-monarch trigger"
  | .playerAction _ .winCoinFlip _ _ => "win-coin-flip trigger"
  | .playerAction _ .manifestDread _ _ => "manifest-dread trigger"
  | .playerAction _ (.expend n) _ _ => s!"expend-{n} trigger"
  | .playerAction _ .forage _ _ => "forage trigger"
  | .playerAction _ .giveGift _ _ => "give-gift trigger"
  | .playerAction _ .collectEvidence _ _ => "collect-evidence trigger"
  | .playerAction _ .finishVoting _ _ => "vote trigger"
  | .bend _ _ => "bending trigger"
  | .stepBegins .upkeep _ _ _ => "upkeep trigger"
  | .stepBegins .draw _ _ _ => "draw-step trigger"
  | .stepBegins .precombatMain _ _ _ => "main-phase trigger"
  | .stepBegins .postcombatMain _ _ _ => "second-main-phase trigger"
  | .stepBegins .beginningOfCombat _ _ _ => "begin-combat trigger"
  | .stepBegins .end _ _ _ => "end-step trigger"
  | .stepBegins _ _ _ _ => "step trigger"
  | .stackObjectResolves _ => "saga-chapter trigger"
  | .abilityTriggers _ _ => "ability-trigger trigger"
  | .stateCondition _ => "state trigger"
  | .attacksInBand .. => "band-attack trigger"
  | .paysTax .. => "tax-paid trigger"
  | .playLandOrCastSpell _ _ => "play-or-cast trigger"
  | .gainCardAdvantage _ => "card-advantage trigger"
  | .enchantedZoneCardMove => "enchanted-zone trigger"
  | .unlockThisDoor => "unlock-door trigger"
  | .fullyUnlockRoom _ => "eerie trigger"
  | .setSchemeInMotion _ _ => "scheme trigger"
  | .hauntedCreatureDies => "haunt trigger"
  | .entersViaEscapeReplacement => "escape-enters trigger"
  | .planeswalkToThis => "planeswalk-to trigger"
  | .planeswalkAwayFromThis => "planeswalk-away trigger"
  | .planeswalk => "planeswalk trigger"
  | .chaosEnsues => "chaos trigger"
  | .encounterThis => "encounter trigger"
  | .rollPlanarDie _ _ => "planar-die trigger"
  | .whenCond inner _ => inner.label
  | .or a _ => a.label

/-! ### Canonical smart constructors -/

/-- Shorthand for a battlefield `ObjectFilter` over `pred`. -/
def bfFilter (pred : ObjectPred) : ObjectFilter :=
  { zones := .battlefield, pred }

/-- Enters the battlefield from any non-battlefield zone (CR 603.6a). -/
def permanentEnters (subject : ObjectPred) : TriggerPattern :=
  .zoneChange subject (.notIn .battlefield) .battlefield

/-- Dies (moves from battlefield to a graveyard, CR 700.4 / 603.10a). -/
def permanentDies (subject : ObjectPred) : TriggerPattern :=
  .zoneChange subject .battlefield .graveyard

/-- Leaves the battlefield (CR 603.6c / 603.10a). -/
def permanentLeaves (subject : ObjectPred) : TriggerPattern :=
  .zoneChange subject .battlefield (.notIn .battlefield)

def thisEnters : TriggerPattern := permanentEnters (.sameAs .this)
def thisDies : TriggerPattern := permanentDies (.sameAs .this)
/-- Instant or sorcery spell put into a graveyard during its resolution (CR 608.2n / 702.55a). -/
def thisSpellResolvedToGraveyard : TriggerPattern :=
  .zoneChange (.all #[.sameAs .this, .any #[.hasType .instant, .hasType .sorcery]])
    .stack .graveyard (some .resolve)
def thisAttacks : TriggerPattern := .attacks (.sameAs .this)
def thisDealtDamage : TriggerPattern := .damageDealt .anyObject (.object (bfFilter (.sameAs .this)))
def thisDealtNoncombatDamage : TriggerPattern :=
  .damageDealt .anyObject (.object (bfFilter (.sameAs .this))) (noncombatOnly := true)
def thisDealsCombatDamageToPlayer : TriggerPattern :=
  .damageDealt (.sameAs .this) (.player .any) (combatOnly := true)
def thisBecomesTargetByOpponent : TriggerPattern :=
  .becomesTarget (.object (.sameAs .this)) .opponent .spellOrAbility
def thisCast : TriggerPattern := .castSpell .you (.sameAs .this)
def equippedAttacksAlone : TriggerPattern := .attacks (.sameAs .attachedHost) .any (alone := true)
def landYouControlEnters : TriggerPattern :=
  permanentEnters (.all #[.hasType .land, .controlledBy .you])
def anotherSubtypeYouControlEnters (sub : CardSubtype) : TriggerPattern :=
  permanentEnters (.all #[.otherThan .this, .hasSubtype (.literal sub), .controlledBy .you])
def youAttack : TriggerPattern :=
  .attacks (.all #[.hasType .creature, .controlledBy .you])
def creaturesAttackYourOpponent : TriggerPattern :=
  .attacks (.hasType .creature) (.player .opponent)
def combatDamageToYou : TriggerPattern :=
  .damageDealt (.hasType .creature) (.player .you) (combatOnly := true)
def youCastSpell : TriggerPattern := .castSpell .you .anyObject
def youCastNoncreature : TriggerPattern := .castSpell .you (.not (.hasType .creature))
def youCastInstantOrSorcery : TriggerPattern :=
  .castSpell .you (.any #[.hasType .instant, .hasType .sorcery])
def youCastColor (c : Color) : TriggerPattern := .castSpell .you (.hasColor (.literal c))
def putCountersOnSelf (kind : CounterKind) : TriggerPattern :=
  .putCounters none (some kind) (.sameAs .this)
def youSacrificeOtherCreature : TriggerPattern :=
  .sacrifice .you (.all #[.otherThan .this, .hasType .creature])
def stepYourUpkeep : TriggerPattern := .stepBegins .upkeep (.player .you)
def stepEachUpkeep : TriggerPattern := .stepBegins .upkeep (.player .any)
def stepEachOpponentDrawStep : TriggerPattern := .stepBegins .draw (.player .opponent)
def stepYourFirstMain : TriggerPattern := .stepBegins .precombatMain (.player .you)
def stepYourBeginCombat : TriggerPattern := .stepBegins .beginningOfCombat (.player .you)
def stepEachBeginCombat : TriggerPattern := .stepBegins .beginningOfCombat (.player .any)
def stepOpponentBeginCombat : TriggerPattern := .stepBegins .beginningOfCombat (.player .opponent)
def stepYourEndStep : TriggerPattern := .stepBegins .end (.player .you)
def stepEachEndStep : TriggerPattern := .stepBegins .end (.player .any)
def stepEnchantedControllerUpkeep : TriggerPattern :=
  .stepBegins .upkeep (.controllerOf .attachedHost)

end TriggerPattern

end Mtg.Engine
