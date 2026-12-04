import Mtg.Engine.Card.Primitives
import Mtg.Engine.Card.TextChangeDerive
import Mtg.Engine.Card.ManaTypes
import Mtg.Engine.Mana
import Mtg.Engine.Card.Counter

/-!
# Pure Expression Algebra (Layer 1 — CR 107, 109.3, 113, 400.7, 608.2c/h, 611.2)

Pure, side-effect-free expression ASTs evaluated over `(Game, EvalEnv)` (and
`GameSnapshot` / `EventObject` for CR 603.10 / 608.2h last-known information),
anchored to the 6 November 2026 Comprehensive Rules:

- `VarId`, `CmpOp`, `ArithOp`, `AggOp`, `LibraryPosSpec`
- `SimpleKeyword`, `ParamKeywordTag`, `KeywordTag`
- `PlayerFilter` / `PlayerPred` / `PlayerExpr`
- `ObjectHistoryPred` / `ObjectPred` / `ObjectFilter` / `ObjectExpr`
- `ValueExpr`, `Condition`, `DurationExpr`
- Derived functorial Layer 3 `HasTextChange` instances (CR 612.2 / 613.1c)
Total `ExprFold`/`ExprTransform` traversals live in `Mtg.Engine.Card.ExprTraverse`,
and `PrintCtx`/`ToOracle` canonical printers live in `Mtg.Engine.Card.ExprPrint`.

Every `inductive` in this module stays at < 40 constructors (`< 17%` of the
Lean 4 C runtime `LeanMaxCtorTag = 243` ceiling).
-/

namespace Mtg.Engine

/-- Lexical binding slot for an earlier step's post-replacement outcome
(CR 608.2c / 614.6). -/
structure VarId where
  idx : Nat
deriving DecidableEq, Repr, Inhabited, BEq

/-- Comparison operator for numeric conditions and predicates (CR 107.1). -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
deriving DecidableEq, Repr, Inhabited, BEq

namespace CmpOp

/-- Evaluate `op` on two integers. -/
def eval : CmpOp → Int → Int → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b

end CmpOp

/-- Binary arithmetic operator for `ValueExpr.binary` (CR 107.1a). -/
inductive ArithOp where
  | add | sub | mul | divFloor | max | min
deriving DecidableEq, Repr, Inhabited, BEq

namespace ArithOp

/-- Evaluate `op` on two integers. Floor division by zero yields `0` (CR 107.1a). -/
def eval : ArithOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .divFloor, a, b => if b == 0 then 0 else Int.fdiv a b
  | .max, a, b => Max.max a b
  | .min, a, b => Min.min a b

end ArithOp

/-- Aggregation operator over an evaluated set of objects (`ValueExpr.aggregate`). -/
inductive AggOp where
  | count | sum | max | min | countDistinct
deriving DecidableEq, Repr, Inhabited, BEq

/-- Numeric object characteristic (CR 109.3 / 202.3 / 208 / 209 / 210). -/
inductive StatKind where
  | power
  | toughness
  | manaValue
  | loyalty
  | defense
deriving DecidableEq, Repr, Inhabited, BEq

namespace StatKind

def oracleWord : StatKind → String
  | .power => "power"
  | .toughness => "toughness"
  | .manaValue => "mana value"
  | .loyalty => "loyalty"
  | .defense => "defense"

def pluralOracleWord : StatKind → String
  | .power => "powers"
  | .toughness => "toughnesses"
  | .manaValue => "mana values"
  | .loyalty => "loyalties"
  | .defense => "defenses"

end StatKind

/-- Per-object numeric or distinctness metric aggregated by `ValueExpr.aggregate`. -/
inductive ObjectMetric where
  | one
  | stat (kind : StatKind)
  | counterCount (kind? : Option CounterKind := none)
  | colorCount
  | name
deriving DecidableEq, Repr, Inhabited, BEq

/-- Numeric metric queried on a player (`ValueExpr.playerMetric` / `PlayerPred.metric`). -/
inductive PlayerMetric where
  | one
  | life
  | handSize
  | librarySize
  | graveyardSize
  | landsPlayedThisTurn
  | spellsCastThisTurn
  | cardsDrawnThisTurn
  | cardsDiscardedThisTurn
  | cardsMilledThisTurn
  | otherSpellsManaValueThisTurn
  | lifeGainedThisTurn
  | lifeLostThisTurn
  | unspentMana
  | poisonCounters
  | opponentsCount
  | dilemmasFacedThisTurn
  | spellsCastThisGame
  | extraTurnsBegunThisGame
  | opponentsAttackedThisTurn
  | opponentsAttackedThisCombat
deriving DecidableEq, Repr, Inhabited, BEq

/-- Multiplicity kind queried by `ValueExpr.castCount` (CR 702.33c / 702.56 / 702.157). -/
inductive CastCountKind where
  | kicked
  | squad
  | replicate
deriving DecidableEq, Repr, Inhabited, BEq

/-- Post-replacement numeric outcome read from a bound step (`ValueExpr.stepMetric`, CR 614.6). -/
inductive StepMetric where
  | movedCount
  | createdCount
  | damageDealt
  | excessDamage
  | lifeChanged
  | countersChanged
  | sumPower
  | chosenNumber
deriving DecidableEq, Repr, Inhabited, BEq

/-- Named player role carried by a triggering event (`PlayerExpr.triggerPlayer`). -/
inductive TriggerPlayerRole where
  | actor
  | caster
  | damagedPlayer
  | controllerOfSubject
  | ownerOfSubject
  | giftOpponent
deriving DecidableEq, Repr, Inhabited, BEq

/-- Relationship of a player to the evaluating controller (CR 102 / 810). -/
inductive PlayerRelation where
  | you
  | opponent
  | teammate
  | anyPlayer
deriving DecidableEq, Repr, Inhabited, BEq

/-- Count / arity range for selections and target slots (CR 115.1 / 601.2c). -/
inductive CountRange where
  | exact (n : Nat)
  | exactX
  | upToX
  | upTo (n : Nat)
  | between (lo hi : Nat)
  | anyNumber
deriving DecidableEq, Repr, Inhabited, BEq

/-- Subtype reference: printed literal, creature type chosen on the source (CR 614.12),
or creature type chosen by an earlier step (`VarId`). -/
inductive SubtypeRef where
  | literal (subtype : CardSubtype)
  | chosenOnSource
  | fromStep (v : VarId)
deriving DecidableEq, Repr, Inhabited, BEq, HasTextChange

/-- Color reference: printed literal, color chosen on the source, commander color identity,
or color chosen by an earlier step (`VarId`) (CR 105 / 614.12 / 903.4). -/
inductive ColorRef where
  | literal (color : Color)
  | chosenOnSource
  | commanderIdentity
  | fromStep (v : VarId)
deriving DecidableEq, Repr, Inhabited, BEq, HasTextChange

/-- Card name reference: printed literal or card name chosen on the source (CR 201.4 / 614.12). -/
inductive NameRef where
  | literal (name : String)
  | chosenOnSource
deriving DecidableEq, Repr, Inhabited, BEq

/-- Parity reference: literal odd/even, parity chosen on the source (CR 614.12),
or parity chosen by an earlier step (`VarId`). -/
inductive ParityRef where
  | odd
  | even
  | chosenOnSource
  | fromStep (v : VarId)
deriving DecidableEq, Repr, Inhabited, BEq

/-- Parameter-free CR 702 keyword abilities (37 unit constructors). -/
inductive SimpleKeyword where
  /-- CR 702.9 -/
  | flying
  /-- CR 702.7 -/
  | firstStrike
  /-- CR 702.4 -/
  | doubleStrike
  /-- CR 702.2 -/
  | deathtouch
  /-- CR 702.147: can't block; when it attacks, sacrifice it at end of combat. -/
  | decayed
  /-- CR 702.3 -/
  | defender
  /-- CR 702.83: whenever a creature you control attacks alone, it gets +1/+1 until EOT. -/
  | exalted
  /-- CR 702.8 -/
  | flash
  /-- CR 702.10 -/
  | haste
  /-- CR 702.12 -/
  | indestructible
  /-- CR 702.15 -/
  | lifelink
  /-- CR 702.111 -/
  | menace
  /-- CR 702.17 -/
  | reach
  /-- CR 702.19 -/
  | trample
  /-- CR 702.20 -/
  | vigilance
  /-- CR 702.28 -/
  | shadow
  /-- CR 702.73 -/
  | changeling
  /-- CR 702.61 -/
  | splitSecond
  /-- CR 702.51 -/
  | convoke
  /-- CR 702.126 -/
  | improvise
  /-- CR 702.131 -/
  | ascend
  /-- HOB keyword ability granting `PlayerDesignation.enduringStory`. -/
  | storied
  /-- CR 702.145 -/
  | daybound
  /-- CR 702.145 -/
  | nightbound
  /-- CR 702.108 -/
  | prowess
  /-- CR 702.85 -/
  | cascade
  /-- CR 702.116 -/
  | myriad
  /-- CR 702.93 -/
  | undying
  /-- CR 702.101 -/
  | extort
  /-- CR 702.184 -/
  | station
  /-- CR 702.44 -/
  | sunburst
  /-- CR 702.18 -/
  | shroud
  /-- CR 702.36 -/
  | fear
  /-- CR 702.91 -/
  | battleCry
  /-- CR 702.121 -/
  | melee
  /-- CR 702.88 -/
  | rebound
  /-- CR 702.125 -/
  | undaunted
deriving DecidableEq, Repr, Inhabited, BEq

namespace SimpleKeyword

/-- Lowercase Oracle name of `kw`. -/
def oracleName : SimpleKeyword → String
  | .flying => "flying"
  | .firstStrike => "first strike"
  | .doubleStrike => "double strike"
  | .deathtouch => "deathtouch"
  | .decayed => "decayed"
  | .defender => "defender"
  | .exalted => "exalted"
  | .flash => "flash"
  | .haste => "haste"
  | .indestructible => "indestructible"
  | .lifelink => "lifelink"
  | .menace => "menace"
  | .reach => "reach"
  | .trample => "trample"
  | .vigilance => "vigilance"
  | .shadow => "shadow"
  | .changeling => "changeling"
  | .splitSecond => "split second"
  | .convoke => "convoke"
  | .improvise => "improvise"
  | .ascend => "ascend"
  | .storied => "storied"
  | .daybound => "daybound"
  | .nightbound => "nightbound"
  | .prowess => "prowess"
  | .cascade => "cascade"
  | .myriad => "myriad"
  | .undying => "undying"
  | .extort => "extort"
  | .station => "station"
  | .sunburst => "sunburst"
  | .shroud => "shroud"
  | .fear => "fear"
  | .battleCry => "battle cry"
  | .melee => "melee"
  | .rebound => "rebound"
  | .undaunted => "undaunted"

/-- Every `SimpleKeyword` in canonical display order. -/
def all : List SimpleKeyword := [
  .flash, .haste, .vigilance, .flying, .menace, .shroud, .indestructible, .reach,
  .trample, .deathtouch, .decayed, .defender, .exalted, .lifelink,
  .firstStrike, .doubleStrike, .fear, .storied, .prowess, .ascend, .shadow,
  .changeling, .splitSecond, .convoke, .improvise, .daybound, .nightbound,
  .cascade, .myriad, .undying, .extort, .station, .sunburst,
  .battleCry, .melee, .rebound, .undaunted
]

/-- Parse a case-insensitive Oracle name into a `SimpleKeyword`. -/
def ofName? (s : String) : Option SimpleKeyword :=
  match s.trimAscii.copy.map Char.toLower with
  | "flying" => some .flying
  | "first strike" => some .firstStrike
  | "double strike" => some .doubleStrike
  | "deathtouch" => some .deathtouch
  | "decayed" => some .decayed
  | "defender" => some .defender
  | "exalted" => some .exalted
  | "flash" => some .flash
  | "haste" => some .haste
  | "indestructible" => some .indestructible
  | "lifelink" => some .lifelink
  | "menace" => some .menace
  | "reach" => some .reach
  | "trample" => some .trample
  | "vigilance" => some .vigilance
  | "shadow" => some .shadow
  | "changeling" => some .changeling
  | "split second" => some .splitSecond
  | "convoke" => some .convoke
  | "improvise" => some .improvise
  | "ascend" => some .ascend
  | "storied" => some .storied
  | "daybound" => some .daybound
  | "nightbound" => some .nightbound
  | "prowess" => some .prowess
  | "cascade" => some .cascade
  | "myriad" => some .myriad
  | "undying" => some .undying
  | "extort" => some .extort
  | "station" => some .station
  | "sunburst" => some .sunburst
  | "shroud" => some .shroud
  | "fear" => some .fear
  | "battle cry" => some .battleCry
  | "melee" => some .melee
  | "rebound" => some .rebound
  | "undaunted" => some .undaunted
  | _ => none

/-- True when multiple instances of `kw` trigger or apply separately
(CR 702.44d / 702.83b / 702.85 / 702.91b / 702.101b / 702.108b / 702.116b /
702.121b / 702.125b). -/
def isCumulative : SimpleKeyword → Bool
  | .sunburst | .prowess | .cascade | .exalted | .myriad | .extort
  | .battleCry | .melee | .undaunted => true
  | _ => false

instance : ToString SimpleKeyword := ⟨oracleName⟩

end SimpleKeyword

/-- Parameterized CR 702 keyword tag matched by `KeywordTag.param`. -/
inductive ParamKeywordTag where
  | hexproof
  | ward
  | toxic
  | protection
  | landwalk (subtype? : Option CardSubtype := none)
  | affinity
  | equip
  | cycling
  | kicker
  | gift
  | flashback
  | morph
  | impending
  | sneak
  | crew
  | teamwork
  | beamMeUp
  | squad
  | multikicker
  | suspend
  | replicate
  | hideaway
deriving DecidableEq, Repr, Inhabited, BEq, HasTextChange

namespace ParamKeywordTag

def oracleName : ParamKeywordTag → String
  | .hexproof => "hexproof"
  | .ward => "ward"
  | .toxic => "toxic"
  | .protection => "protection"
  | .landwalk (some sub) => s!"{sub.englishName.map Char.toLower}walk"
  | .landwalk none => "landwalk"
  | .affinity => "affinity"
  | .equip => "equip"
  | .cycling => "cycling"
  | .kicker => "kicker"
  | .gift => "gift"
  | .flashback => "flashback"
  | .morph => "morph"
  | .impending => "impending"
  | .sneak => "sneak"
  | .crew => "crew"
  | .teamwork => "teamwork"
  | .beamMeUp => "beam me up"
  | .squad => "squad"
  | .multikicker => "multikicker"
  | .suspend => "suspend"
  | .replicate => "replicate"
  | .hideaway => "hideaway"

/-- Parse a case-insensitive Oracle keyword name into its `ParamKeywordTag`. -/
def ofOracle? (raw : String) : Option ParamKeywordTag :=
  let low := raw.trimAscii.copy.map Char.toLower
  match low with
  | "hexproof" => some .hexproof
  | "ward" => some .ward
  | "toxic" => some .toxic
  | "protection" => some .protection
  | "landwalk" => some (.landwalk none)
  | "affinity" => some .affinity
  | "equip" => some .equip
  | "cycling" => some .cycling
  | "kicker" => some .kicker
  | "gift" => some .gift
  | "flashback" => some .flashback
  | "morph" => some .morph
  | "impending" => some .impending
  | "sneak" => some .sneak
  | "crew" => some .crew
  | "teamwork" => some .teamwork
  | "beam me up" => some .beamMeUp
  | "squad" => some .squad
  | "multikicker" => some .multikicker
  | "suspend" => some .suspend
  | "replicate" => some .replicate
  | "hideaway" => some .hideaway
  | _ =>
    if low.endsWith "walk" && low.length > 4 then
      let stem := (low.dropEnd 4).copy
      match CardSubtype.ofOracle? stem with
      | some sub => if sub.kind == .land then some (.landwalk (some sub)) else none
      | none => none
    else none

end ParamKeywordTag

/-- Keyword identity tested by `ObjectPred.hasKeyword` (CR 702), wrapping
`SimpleKeyword` and `ParamKeywordTag` without duplicating keyword constructors. -/
inductive KeywordTag where
  | simple (k : SimpleKeyword)
  | param (k : ParamKeywordTag)
deriving DecidableEq, Repr, Inhabited, BEq, HasTextChange

/-- Matching Layer-1 `KeywordTag` for `ObjectPred.hasKeyword`. -/
@[inline] def SimpleKeyword.toTag (k : SimpleKeyword) : KeywordTag := .simple k

namespace KeywordTag

def oracleName : KeywordTag → String
  | .simple k => k.oracleName
  | .param k => k.oracleName

/-- Parse an Oracle keyword name into its `KeywordTag` (case-insensitive). -/
def ofOracle? (raw : String) : Option KeywordTag :=
  match SimpleKeyword.ofName? raw with
  | some k => some (.simple k)
  | none => (ParamKeywordTag.ofOracle? raw).map .param

end KeywordTag

/-- Bound single-object reference for `ObjectPred.sameAs` / `ObjectPred.otherThan`. -/
inductive ObjectRef where
  | this
  | target (slot : Nat := 0)
  | attachedHost
  | triggerSubject
  | stepVar (v : VarId)
deriving DecidableEq, Repr, Inhabited, BEq

/-- Shared characteristic queried by `ObjectPred.shares` (CR 105.2c / 201.2a / 205). -/
inductive SharedCharacteristic where
  | color
  | cardType
  | creatureType
  | subtype
  | name
deriving DecidableEq, Repr, Inhabited, BEq

/-- Direction for `ObjectExpr.extremum`. -/
inductive ExtremumDir where
  | max
  | min
deriving DecidableEq, Repr, Inhabited, BEq

/-- Predicate over mana spent to cast a spell (`CastContextPred.manaSpentMatches`, CR 106.6 / 400.7d). -/
inductive ManaSpentPred where
  | fromTreasure
  | fromSource
  | ofColor (color : Color)
  | amount (op : CmpOp) (n : Nat)
  | colorCount (op : CmpOp) (n : Nat)
  | withRider (rider : SpellRiderSpec)
deriving DecidableEq, Repr, Inhabited, BEq, HasTextChange

/-- Predicate over a spell's CR 400.7d cast history (`Condition.castPred`). -/
inductive CastContextPred where
  | wasKicked (obj : ObjectRef := .this)
  | giftPromised (obj : ObjectRef := .this)
  | impendingPaid (obj : ObjectRef := .this)
  | teamworkPaid (obj : ObjectRef := .this)
  | sneakPaid (obj : ObjectRef := .this)
  | beamMeUpPaid (obj : ObjectRef := .this)
  | castFrom (zone : ZoneKind) (obj : ObjectRef := .this)
  | castDuringYourMainPhase (obj : ObjectRef := .this)
  | manaSpentMatches (pred : ManaSpentPred) (obj : ObjectRef := .this)
deriving DecidableEq, Repr, Inhabited, BEq, HasTextChange

namespace CastContextPred

/-- Object reference inspected by `pred` (exhaustive across all variants). -/
def objRef : CastContextPred → ObjectRef
  | .wasKicked obj => obj
  | .giftPromised obj => obj
  | .impendingPaid obj => obj
  | .teamworkPaid obj => obj
  | .sneakPaid obj => obj
  | .beamMeUpPaid obj => obj
  | .castFrom _ obj => obj
  | .castDuringYourMainPhase obj => obj
  | .manaSpentMatches _ obj => obj

/-- Replace the `ObjectRef` carried by `pred` (exhaustive across all variants). -/
def mapObjRef (f : ObjectRef → ObjectRef) : CastContextPred → CastContextPred
  | .wasKicked obj => .wasKicked (f obj)
  | .giftPromised obj => .giftPromised (f obj)
  | .impendingPaid obj => .impendingPaid (f obj)
  | .teamworkPaid obj => .teamworkPaid (f obj)
  | .sneakPaid obj => .sneakPaid (f obj)
  | .beamMeUpPaid obj => .beamMeUpPaid (f obj)
  | .castFrom z obj => .castFrom z (f obj)
  | .castDuringYourMainPhase obj => .castDuringYourMainPhase (f obj)
  | .manaSpentMatches mp obj => .manaSpentMatches mp (f obj)

end CastContextPred

/-- Object category tested by `ObjectPred.isKind` (CR 108.2 / 110.4a / 111.6 / 112.1). -/
inductive ObjectCategory where
  /-- Represented by a card (not a token, stack ability, emblem, or non-card copy; CR 108.2 / 111.6). -/
  | card
  /-- A card with at least one permanent card type (CR 110.4a / 111.6). -/
  | permanentCard
  /-- A spell on the stack (card or copy of a card on the stack, never an ability; CR 112.1). -/
  | spell
deriving DecidableEq, Repr, Inhabited, BEq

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
  | isSeat (idx : Nat)
  | thatPlayer
  | matchesExpr (who : PlayerExpr)

/-- Pure expression evaluating to zero, one, or more players (12 constructors). -/
inductive PlayerExpr where
  | you
  | activePlayer
  | defendingPlayer
  | monarch
  | target (slot : Nat := 0)
  | controllerOf (obj : ObjectExpr)
  | ownerOf (obj : ObjectExpr)
  | triggerPlayer (role : TriggerPlayerRole)
  | stepPlayers (v : VarId)
  | matching (rel : PlayerRelation) (pred : PlayerPred)
  | chosenBy (chooser : PlayerExpr) (count : CountRange) (filter : PlayerFilter)
  | randomPlayer (filter : PlayerFilter)

/-- Combat role predicate for `ObjectPred.combatRole` (CR 508 / 509; 7 constructors). -/
inductive CombatRolePred where
  | attacking
  | attackingPlayer (who : PlayerExpr)
  | attackingAlone
  | blocking
  | blockingObject (attacker : ObjectExpr)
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
  | dealtDamageThisTurn (combatOnly : Bool := false) (recipient? : Option RecipientFilter)
      (thisTurnOnly : Bool := true)
  | wasDealtDamageThisTurn
  | receivedCounterThisTurn (kind? : Option CounterKind) (byPlayer? : Option PlayerFilter)
  | putIntoGraveyardFromBattlefieldThisTurn
  | putIntoGraveyardFromAnywhereThisTurn

/-- Pure predicate over an object's Layer 1–7d characteristics, status, relations,
and turn/cast history (34 constructors, < 40 tag budget). -/
inductive ObjectPred where
  -- Boolean combinators (3)
  | all (preds : Array ObjectPred)
  | any (preds : Array ObjectPred)
  | not (pred : ObjectPred)
  -- Layer 1–7d characteristics (CR 109.3 / 613) (9)
  | hasType (cardType : CardType)
  | hasSupertype (supertype : Supertype)
  | hasSubtype (subtype : SubtypeRef)
  | hasColor (color : ColorRef)
  | colorCount (op : CmpOp) (n : Nat)
  | named (name : NameRef)
  | hasKeyword (kw : KeywordTag)
  | stat (kind : StatKind) (op : CmpOp) (rhs : ValueExpr)
  | statParity (kind : StatKind) (parity : ParityRef)
  -- Status & identity (CR 110.5 / 111 / 708) (10)
  | isToken (v : Bool := true)
  | isFaceDown (v : Bool := true)
  | isCopy (v : Bool := true)
  | isCommander
  | isKind (kind : ObjectCategory)
  | tapped (v : Bool := true)
  | phasedOut (v : Bool := true)
  | combatRole (role : CombatRolePred)
  | hasDesignation (tag : PermanentDesignationTag)
  | counterCount (kind? : Option CounterKind) (op : CmpOp) (rhs : ValueExpr)
  -- Relations (8)
  | sameAs (ref : ObjectRef)
  | otherThan (ref : ObjectRef)
  | controlledBy (filter : PlayerFilter)
  | ownedBy (filter : PlayerFilter)
  | attachedTo (host : ObjectExpr)
  | hasAttachment (filter : ObjectFilter)
  | targets (target : ObjectOrPlayerExpr)
  | shares (char : SharedCharacteristic) (withObj : ObjectExpr)
  -- Event & cast history (CR 400.7d) (4)
  | wasCast
  | castFrom (zone : ZoneKind)
  | history (pred : ObjectHistoryPred)
  | chosenAnchorIs (anchor : String)

/-- Zone-scoped object predicate (used by continuous effects, filters, and noun phrases). -/
structure ObjectFilter where
  zones : ZoneSetSpec
  pred : ObjectPred

/-- Pure expression evaluating to a sequence of objects (live or LKI, 16 constructors). -/
inductive ObjectExpr where
  | this
  | target (slot : Nat := 0)
  | allTargets
  | attachedHost
  | triggerSubject
  | targetsOf (stackObj : ObjectExpr)
  | stepObjects (v : VarId)
  | linkedExile (source : ObjectExpr)
  | linkedObjects (source : ObjectExpr)
  | costPaidObjects
  | inZones (zones : ZoneSetSpec) (pred : ObjectPred)
  | topOfLibrary (owner : PlayerExpr) (count : ValueExpr)
  | extremum (dir : ExtremumDir) (metric : StatKind) (among : ObjectExpr)
  | filter (objs : ObjectExpr) (pred : ObjectPred)
  | union (exprs : Array ObjectExpr)
  | diff (lhs rhs : ObjectExpr)

/-- Pure integer-valued expression (CR 107 / 608.2h; 18 constructors). -/
inductive ValueExpr where
  | const (n : Int)
  | chosenX
  | eventAmount
  | objectStat (kind : StatKind) (obj : ObjectExpr)
  | counterCount (kind? : Option CounterKind) (obj : ObjectExpr)
  | aggregate (op : AggOp) (metric : ObjectMetric) (objs : ObjectExpr)
  | basicLandTypeCount (objs : ObjectExpr)
  | cardTypeCount (objs : ObjectExpr)
  | subtypeCount (category : SubtypeCategory) (objs : ObjectExpr)
  | colorCountAmong (objs : ObjectExpr)
  | playerMetric (metric : PlayerMetric) (who : PlayerExpr)
  | maxControlled (who : PlayerFilter) (pred : ObjectPred)
  | manaSymbols (color? : Option Color) (objs : ObjectExpr)
  | manaSpent (obj : ObjectExpr) (distinctColors : Bool := false)
  | castCount (kind : CastCountKind) (obj : ObjectExpr)
  | stepMetric (metric : StepMetric) (v : VarId)
  | chosenNumberOnSource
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

-- Derive the 13-way mutual `BEq`, `Repr`, and `HasTextChange` instances ONCE.
deriving instance BEq, Repr, HasTextChange for PlayerFilter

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

instance : Repr PlayerPred := ⟨instReprPlayerFilter.repr_2⟩
instance : Repr PlayerExpr := ⟨instReprPlayerFilter.repr_3⟩
instance : Repr CombatRolePred := ⟨instReprPlayerFilter.repr_4⟩
instance : Repr ObjectOrPlayerExpr := ⟨instReprPlayerFilter.repr_5⟩
instance : Repr RecipientFilter := ⟨instReprPlayerFilter.repr_6⟩
instance : Repr ZoneOwnerSpec := ⟨instReprPlayerFilter.repr_7⟩
instance : Repr ZoneSetSpec := ⟨instReprPlayerFilter.repr_8⟩
instance : Repr ObjectHistoryPred := ⟨instReprPlayerFilter.repr_9⟩
instance : Repr ObjectPred := ⟨instReprPlayerFilter.repr_10⟩
instance : Repr ObjectFilter := ⟨instReprPlayerFilter.repr_11⟩
instance : Repr ObjectExpr := ⟨instReprPlayerFilter.repr_12⟩
instance : Repr ValueExpr := ⟨instReprPlayerFilter.repr_13⟩

/-- Symbolic library placement position (CR 401; symbolic counterpart of Layer-0
`LibraryPosition` where `.fromTop` takes a `ValueExpr`). -/
inductive LibraryPosSpec where
  | top
  | bottom
  | bottomRandom
  | fromTop (offset : ValueExpr)
  | shuffledIn
deriving Repr, Inhabited, BEq, HasTextChange

/-- Turn-history event pattern matched by `EventHistoryPred` against `Game.events`
(17 constructors). -/
inductive EventPattern where
  | permanentEntered (pred : ObjectPred)
  | permanentDied (pred : ObjectPred) (minCount : Nat := 1)
  | permanentLeftBattlefield (pred : ObjectPred)
  | permanentReturnedToHand (pred : ObjectPred)
  | attackedWith (pred : ObjectPred) (minCount : Nat := 1)
  | castSpell (pred : ObjectPred)
  | drewCard (minCount : Nat := 1)
  | discardedCard (pred : ObjectPred := .all #[])
  | milledCard (minCount : Nat := 1)
  | gainedLife (minAmount : Nat := 1)
  | lostLife (minAmount : Nat := 1)
  | dealtDamage (combatOnly : Bool := false) (noncombatOnly : Bool := false)
  | activatedLoyalty
  | beheld (subtype : CardSubtype)
  | proliferated
  | facedDilemma (minCount : Nat := 1)
  | exerted (pred : ObjectPred)
deriving Repr, Inhabited, BEq, HasTextChange

/-- Turn-history predicate evaluated over `Game.events` (`Condition.turnHistory`). -/
inductive EventHistoryPred where
  | scriedThisTurn (who : PlayerFilter := { relation := .you, pred := .any })
  | surveilledThisTurn (who : PlayerFilter := { relation := .you, pred := .any })
  | eventOccurredThisTurn (who : PlayerFilter) (pattern : EventPattern)
  | eventOccurredLastTurn (who : PlayerFilter) (pattern : EventPattern)
  | nthResolutionThisTurn (n : Nat)
  | optionalOnceUnusedThisTurn
deriving Repr, Inhabited, BEq, HasTextChange

/-- Pure boolean condition (CR 603.4 / 608.2 / 611; 15 constructors). -/
inductive Condition where
  | cmp (op : CmpOp) (lhs rhs : ValueExpr)
  | exists (objs : ObjectExpr)
  | forAll (objs : ObjectExpr) (pred : ObjectPred)
  | allShare (objs : ObjectExpr) (char : SharedCharacteristic)
  | playerPred (who : PlayerExpr) (pred : PlayerPred)
  | castPred (pred : CastContextPred)
  | turnHistory (pred : EventHistoryPred)
  | stepSucceeded (v : VarId)
  | duringStep (step : Step)
  | duringPhase (phase : Phase)
  | isYourTurn
  | isNight
  | all (conds : Array Condition)
  | any (conds : Array Condition)
  | not (cond : Condition)
deriving Repr, Inhabited, BEq, HasTextChange

/-- Symbolic continuous-effect duration (CR 611.2a–b; `.whileInZone obj .battlefield`
corresponds to `EffectDuration.whileSourceOnBattlefield`). -/
inductive DurationExpr where
  | untilEndOfTurn
  | untilEndOfCombat
  | untilEndOfStepOrPhase (s : StepOrPhase)
  | untilStepOrPhase (s : StepOrPhase)
  | untilNextTurnOf (who : PlayerExpr)
  | untilEndOfNextTurnOf (who : PlayerExpr)
  | whileControlledBy (obj : ObjectExpr) (who : PlayerExpr)
  | untilLeavesBattlefield (obj : ObjectExpr)
  | whileHasCounter (obj : ObjectExpr) (kind : CounterKind)
  | whileInZone (obj : ObjectExpr) (zone : ZoneKind)
  | whileTapped (obj : ObjectExpr)
  | indefinite
deriving Repr, Inhabited, BEq, HasTextChange

/-! ### Smart Constructors and Helpers -/

namespace PlayerFilter

def you : PlayerFilter := { relation := .you, pred := .any }
def opponent : PlayerFilter := { relation := .opponent, pred := .any }
def teammate : PlayerFilter := { relation := .teammate, pred := .any }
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
