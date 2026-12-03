import Mtg.Engine.Card.Primitives
import Mtg.Engine.Card.TextChangeDerive
import Mtg.Engine.Card.ManaTypes
import Mtg.Engine.Mana
import Mtg.Engine.Card.Text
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
- Total `ExprFold` / `ExprTransform` traversals over all Layer-1 AST nodes
- `PrintCtx` and `ToOracle` canonical Oracle printers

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

/-! ### Total Layer-1 Expression Fold & Transform -/

/-- Exhaustive accumulator fold over all Layer-1 expression AST nodes (`Expr.lean`).
Every caller supplies only the leaf/node hooks it needs; recursion through every
sub-expression is total (no wildcard fallthroughs on AST types). -/
structure ExprFold (α : Type) where
  shortCircuit : α → Bool := fun _ => false
  onVar : VarId → α → α := fun _ acc => acc
  onObjectRef : ObjectRef → α → α := fun _ acc => acc
  onPlayerExpr : PlayerExpr → α → α := fun _ acc => acc
  onObjectPred : ObjectPred → α → α := fun _ acc => acc
  onObjectExpr : ObjectExpr → α → α := fun _ acc => acc
  onValueExpr : ValueExpr → α → α := fun _ acc => acc
  onManaSpentPred : ManaSpentPred → α → α := fun _ acc => acc
  onEventHistoryPred : EventHistoryPred → α → α := fun _ acc => acc
  onCondition : Condition → α → α := fun _ acc => acc
  skipObjectPred : ObjectPred → Bool := fun _ => false
  skipZoneOwner : ZoneOwnerSpec → Bool := fun _ => false

namespace ExprFold

@[inline] def foldArray {α β : Type} (f : ExprFold α) (step : α → β → α) (acc : α)
    (xs : Array β) : α :=
  Id.run do
    let mut a := acc
    for x in xs do
      if f.shortCircuit a then return a
      a := step a x
    return a

@[inline] def foldOption {α β : Type} (f : ExprFold α) (step : α → β → α) (acc : α)
    (x? : Option β) : α :=
  match x? with
  | none => acc
  | some x => if f.shortCircuit acc then acc else step acc x

def foldSubtypeRef {α : Type} (f : ExprFold α) (acc : α) : SubtypeRef → α
  | .literal _ | .chosenOnSource => acc
  | .fromStep v => f.onVar v acc

def foldColorRef {α : Type} (f : ExprFold α) (acc : α) : ColorRef → α
  | .literal _ | .chosenOnSource | .commanderIdentity => acc
  | .fromStep v => f.onVar v acc

def foldParityRef {α : Type} (f : ExprFold α) (acc : α) : ParityRef → α
  | .odd | .even | .chosenOnSource => acc
  | .fromStep v => f.onVar v acc

def foldObjectRef {α : Type} (f : ExprFold α) (acc : α) (r : ObjectRef) : α :=
  let acc := f.onObjectRef r acc
  if f.shortCircuit acc then acc
  else
    match r with
    | .stepVar v => f.onVar v acc
    | .this | .target _ | .attachedHost | .triggerSubject => acc

def foldCastContextPred {α : Type} (f : ExprFold α) (acc : α) (cp : CastContextPred) : α :=
  let acc := f.foldObjectRef acc cp.objRef
  if f.shortCircuit acc then acc
  else
    match cp with
    | .manaSpentMatches mp _ => f.onManaSpentPred mp acc
    | .wasKicked _ | .giftPromised _ | .impendingPaid _ | .teamworkPaid _
    | .sneakPaid _ | .beamMeUpPaid _ | .castFrom _ _ | .castDuringYourMainPhase _ => acc

mutual

partial def foldPlayerFilter {α : Type} (f : ExprFold α) (acc : α) (pf : PlayerFilter) : α :=
  foldPlayerPred f acc pf.pred

partial def foldPlayerPred {α : Type} (f : ExprFold α) (acc : α) : PlayerPred → α
  | .any | .hasDesignation _ | .isMonarch | .isActivePlayer
  | .isDefendingPlayer | .isSeat _ | .thatPlayer => acc
  | .all ps | .anyOf ps => f.foldArray (foldPlayerPred f) acc ps
  | .not p => foldPlayerPred f acc p
  | .metric _ _ rhs => foldValueExpr f acc rhs
  | .controls flt minC =>
    let acc := foldObjectFilter f acc flt
    if f.shortCircuit acc then acc else foldValueExpr f acc minC
  | .matchesExpr who => foldPlayerExpr f acc who

partial def foldPlayerExpr {α : Type} (f : ExprFold α) (acc : α) (pe : PlayerExpr) : α :=
  let acc := f.onPlayerExpr pe acc
  if f.shortCircuit acc then acc
  else
    match pe with
    | .you | .activePlayer | .defendingPlayer | .monarch | .target _ | .triggerPlayer _ => acc
    | .stepPlayers v => f.onVar v acc
    | .controllerOf obj | .ownerOf obj => foldObjectExpr f acc obj
    | .matching _ pred => foldPlayerPred f acc pred
    | .chosenBy ch _ flt =>
      let acc := foldPlayerExpr f acc ch
      if f.shortCircuit acc then acc else foldPlayerFilter f acc flt
    | .randomPlayer flt => foldPlayerFilter f acc flt

partial def foldCombatRolePred {α : Type} (f : ExprFold α) (acc : α) : CombatRolePred → α
  | .attacking | .attackingAlone | .blocking | .blocked | .unblocked => acc
  | .attackingPlayer who => foldPlayerExpr f acc who
  | .blockingObject atk => foldObjectExpr f acc atk

partial def foldObjectOrPlayerExpr {α : Type} (f : ExprFold α) (acc : α) : ObjectOrPlayerExpr → α
  | .object o => foldObjectExpr f acc o
  | .player p => foldPlayerExpr f acc p
  | .either o p =>
    let acc := foldObjectExpr f acc o
    if f.shortCircuit acc then acc else foldPlayerExpr f acc p

partial def foldRecipientFilter {α : Type} (f : ExprFold α) (acc : α) : RecipientFilter → α
  | .any => acc
  | .player pf => foldPlayerFilter f acc pf
  | .object of => foldObjectFilter f acc of
  | .playerOrObject pf of =>
    let acc := foldPlayerFilter f acc pf
    if f.shortCircuit acc then acc else foldObjectFilter f acc of

partial def foldZoneOwnerSpec {α : Type} (f : ExprFold α) (acc : α) (zo : ZoneOwnerSpec) : α :=
  if f.skipZoneOwner zo then acc
  else
    match zo with
    | .any => acc
    | .matching pf => foldPlayerFilter f acc pf
    | .ofPlayer pe => foldPlayerExpr f acc pe

partial def foldZoneSetSpec {α : Type} (f : ExprFold α) (acc : α) (zs : ZoneSetSpec) : α :=
  foldZoneOwnerSpec f acc zs.owner

partial def foldObjectHistoryPred {α : Type} (f : ExprFold α) (acc : α) : ObjectHistoryPred → α
  | .enteredThisTurn | .attackedThisTurn | .wasDealtDamageThisTurn
  | .putIntoGraveyardFromBattlefieldThisTurn | .putIntoGraveyardFromAnywhereThisTurn => acc
  | .dealtDamageThisTurn _ rec? _ => f.foldOption (foldRecipientFilter f) acc rec?
  | .receivedCounterThisTurn _ byPlayer? => f.foldOption (foldPlayerFilter f) acc byPlayer?

partial def foldObjectPred {α : Type} (f : ExprFold α) (acc : α) (op : ObjectPred) : α :=
  if f.skipObjectPred op then acc
  else
    let acc := f.onObjectPred op acc
    if f.shortCircuit acc then acc
    else
      match op with
      | .all ps | .any ps => f.foldArray (foldObjectPred f) acc ps
      | .not p => foldObjectPred f acc p
      | .hasType _ | .hasSupertype _ | .colorCount _ _ | .named _ | .hasKeyword _
      | .isToken _ | .isFaceDown _ | .isCopy _ | .isCommander | .isKind _
      | .tapped _ | .phasedOut _ | .hasDesignation _ | .wasCast | .castFrom _
      | .chosenAnchorIs _ => acc
      | .hasSubtype sr => f.foldSubtypeRef acc sr
      | .hasColor cr => f.foldColorRef acc cr
      | .stat _ _ rhs | .counterCount _ _ rhs => foldValueExpr f acc rhs
      | .statParity _ pr => f.foldParityRef acc pr
      | .combatRole r => foldCombatRolePred f acc r
      | .sameAs r | .otherThan r => f.foldObjectRef acc r
      | .controlledBy pf | .ownedBy pf => foldPlayerFilter f acc pf
      | .attachedTo host | .shares _ host => foldObjectExpr f acc host
      | .hasAttachment flt => foldObjectFilter f acc flt
      | .targets tgt => foldObjectOrPlayerExpr f acc tgt
      | .history h => foldObjectHistoryPred f acc h

partial def foldObjectFilter {α : Type} (f : ExprFold α) (acc : α) (flt : ObjectFilter) : α :=
  let acc := foldZoneSetSpec f acc flt.zones
  if f.shortCircuit acc then acc else foldObjectPred f acc flt.pred

partial def foldObjectExpr {α : Type} (f : ExprFold α) (acc : α) (oe : ObjectExpr) : α :=
  let acc := f.onObjectExpr oe acc
  if f.shortCircuit acc then acc
  else
    match oe with
    | .this | .target _ | .allTargets | .attachedHost | .triggerSubject | .costPaidObjects => acc
    | .stepObjects v => f.onVar v acc
    | .targetsOf o | .linkedExile o | .linkedObjects o | .extremum _ _ o =>
      foldObjectExpr f acc o
    | .inZones zs pred =>
      let acc := foldZoneSetSpec f acc zs
      if f.shortCircuit acc then acc else foldObjectPred f acc pred
    | .topOfLibrary owner cnt =>
      let acc := foldPlayerExpr f acc owner
      if f.shortCircuit acc then acc else foldValueExpr f acc cnt
    | .filter objs pred =>
      let acc := foldObjectExpr f acc objs
      if f.shortCircuit acc then acc else foldObjectPred f acc pred
    | .union es => f.foldArray (foldObjectExpr f) acc es
    | .diff a b =>
      let acc := foldObjectExpr f acc a
      if f.shortCircuit acc then acc else foldObjectExpr f acc b

partial def foldValueExpr {α : Type} (f : ExprFold α) (acc : α) (ve : ValueExpr) : α :=
  let acc := f.onValueExpr ve acc
  if f.shortCircuit acc then acc
  else
    match ve with
    | .const _ | .chosenX | .eventAmount | .chosenNumberOnSource => acc
    | .stepMetric _ v => f.onVar v acc
    | .objectStat _ o | .counterCount _ o | .aggregate _ _ o | .basicLandTypeCount o
    | .cardTypeCount o | .subtypeCount _ o | .colorCountAmong o | .manaSymbols _ o
    | .manaSpent o _ | .castCount _ o =>
      foldObjectExpr f acc o
    | .playerMetric _ who => foldPlayerExpr f acc who
    | .maxControlled pf pred =>
      let acc := foldPlayerFilter f acc pf
      if f.shortCircuit acc then acc else foldObjectPred f acc pred
    | .binary _ a b =>
      let acc := foldValueExpr f acc a
      if f.shortCircuit acc then acc else foldValueExpr f acc b

end

def foldLibraryPosSpec {α : Type} (f : ExprFold α) (acc : α) : LibraryPosSpec → α
  | .top | .bottom | .bottomRandom | .shuffledIn => acc
  | .fromTop v => f.foldValueExpr acc v

def foldEventPattern {α : Type} (f : ExprFold α) (acc : α) : EventPattern → α
  | .permanentEntered p | .permanentDied p _ | .permanentLeftBattlefield p
  | .permanentReturnedToHand p | .attackedWith p _ | .castSpell p
  | .discardedCard p | .exerted p => f.foldObjectPred acc p
  | .drewCard _ | .milledCard _ | .gainedLife _ | .lostLife _ | .dealtDamage _ _
  | .activatedLoyalty | .beheld _ | .proliferated | .facedDilemma _ => acc

def foldEventHistoryPred {α : Type} (f : ExprFold α) (acc : α) (hp : EventHistoryPred) : α :=
  let acc := f.onEventHistoryPred hp acc
  if f.shortCircuit acc then acc
  else
    match hp with
    | .scriedThisTurn who | .surveilledThisTurn who => f.foldPlayerFilter acc who
    | .eventOccurredThisTurn who pat | .eventOccurredLastTurn who pat =>
      let acc := f.foldPlayerFilter acc who
      if f.shortCircuit acc then acc else f.foldEventPattern acc pat
    | .nthResolutionThisTurn _ | .optionalOnceUnusedThisTurn => acc

partial def foldCondition {α : Type} (f : ExprFold α) (acc : α) (c : Condition) : α :=
  let acc := f.onCondition c acc
  if f.shortCircuit acc then acc
  else
    match c with
    | .cmp _ a b =>
      let acc := f.foldValueExpr acc a
      if f.shortCircuit acc then acc else f.foldValueExpr acc b
    | .exists o | .allShare o _ => f.foldObjectExpr acc o
    | .forAll o p =>
      let acc := f.foldObjectExpr acc o
      if f.shortCircuit acc then acc else f.foldObjectPred acc p
    | .playerPred w p =>
      let acc := f.foldPlayerExpr acc w
      if f.shortCircuit acc then acc else f.foldPlayerPred acc p
    | .castPred cp => f.foldCastContextPred acc cp
    | .turnHistory hp => f.foldEventHistoryPred acc hp
    | .stepSucceeded v => f.onVar v acc
    | .duringStep _ | .duringPhase _ | .isYourTurn | .isNight => acc
    | .all cs | .any cs => f.foldArray (foldCondition f) acc cs
    | .not c => foldCondition f acc c

def foldDurationExpr {α : Type} (f : ExprFold α) (acc : α) : DurationExpr → α
  | .untilEndOfTurn | .untilEndOfCombat | .untilEndOfStepOrPhase _
  | .untilStepOrPhase _ | .indefinite => acc
  | .untilNextTurnOf w | .untilEndOfNextTurnOf w => f.foldPlayerExpr acc w
  | .whileControlledBy o w =>
    let acc := f.foldObjectExpr acc o
    if f.shortCircuit acc then acc else f.foldPlayerExpr acc w
  | .untilLeavesBattlefield o | .whileHasCounter o _ | .whileInZone o _ | .whileTapped o =>
    f.foldObjectExpr acc o

end ExprFold

/-- Exhaustive bottom-up (post-order) structural rewriter over all Layer-1
expression AST nodes (`Expr.lean`). Every sub-expression is traversed totally
before applying the node hook (so substituted trees are never re-traversed). -/
structure ExprTransform where
  onVar : VarId → VarId := id
  onSubtypeRef : SubtypeRef → SubtypeRef := id
  onColorRef : ColorRef → ColorRef := id
  onParityRef : ParityRef → ParityRef := id
  onObjectRef : ObjectRef → ObjectRef := id
  onPlayerFilter : PlayerFilter → PlayerFilter := id
  onPlayerPred : PlayerPred → PlayerPred := id
  onPlayerExpr : PlayerExpr → PlayerExpr := id
  onObjectPred : ObjectPred → ObjectPred := id
  onObjectExpr : ObjectExpr → ObjectExpr := id
  onValueExpr : ValueExpr → ValueExpr := id
  onCondition : Condition → Condition := id

namespace ExprTransform

def mapSubtypeRef (tr : ExprTransform) (sr : SubtypeRef) : SubtypeRef :=
  let sr' :=
    match sr with
    | .literal s => .literal s
    | .chosenOnSource => .chosenOnSource
    | .fromStep v => .fromStep (tr.onVar v)
  tr.onSubtypeRef sr'

def mapColorRef (tr : ExprTransform) (cr : ColorRef) : ColorRef :=
  let cr' :=
    match cr with
    | .literal c => .literal c
    | .chosenOnSource => .chosenOnSource
    | .commanderIdentity => .commanderIdentity
    | .fromStep v => .fromStep (tr.onVar v)
  tr.onColorRef cr'

def mapParityRef (tr : ExprTransform) (pr : ParityRef) : ParityRef :=
  let pr' :=
    match pr with
    | .odd => .odd
    | .even => .even
    | .chosenOnSource => .chosenOnSource
    | .fromStep v => .fromStep (tr.onVar v)
  tr.onParityRef pr'

def mapObjectRef (tr : ExprTransform) (r : ObjectRef) : ObjectRef :=
  let r' :=
    match r with
    | .this => .this
    | .target slot => .target slot
    | .attachedHost => .attachedHost
    | .triggerSubject => .triggerSubject
    | .stepVar v => .stepVar (tr.onVar v)
  tr.onObjectRef r'

def mapCastContextPred (tr : ExprTransform) (cp : CastContextPred) : CastContextPred :=
  cp.mapObjRef tr.mapObjectRef

mutual

partial def mapPlayerFilter (tr : ExprTransform) (pf : PlayerFilter) : PlayerFilter :=
  tr.onPlayerFilter { pf with pred := mapPlayerPred tr pf.pred }

partial def mapPlayerPred (tr : ExprTransform) (p : PlayerPred) : PlayerPred :=
  let p' :=
    match p with
    | .any => .any
    | .all ps => .all (ps.map (mapPlayerPred tr))
    | .anyOf ps => .anyOf (ps.map (mapPlayerPred tr))
    | .not inner => .not (mapPlayerPred tr inner)
    | .hasDesignation d => .hasDesignation d
    | .isMonarch => .isMonarch
    | .isActivePlayer => .isActivePlayer
    | .isDefendingPlayer => .isDefendingPlayer
    | .metric m op rhs => .metric m op (mapValueExpr tr rhs)
    | .controls flt minC => .controls (mapObjectFilter tr flt) (mapValueExpr tr minC)
    | .isSeat idx => .isSeat idx
    | .thatPlayer => .thatPlayer
    | .matchesExpr who => .matchesExpr (mapPlayerExpr tr who)
  tr.onPlayerPred p'

partial def mapPlayerExpr (tr : ExprTransform) (pe : PlayerExpr) : PlayerExpr :=
  let pe' :=
    match pe with
    | .you => .you
    | .activePlayer => .activePlayer
    | .defendingPlayer => .defendingPlayer
    | .monarch => .monarch
    | .target slot => .target slot
    | .controllerOf obj => .controllerOf (mapObjectExpr tr obj)
    | .ownerOf obj => .ownerOf (mapObjectExpr tr obj)
    | .triggerPlayer role => .triggerPlayer role
    | .stepPlayers v => .stepPlayers (tr.onVar v)
    | .matching rel pred => .matching rel (mapPlayerPred tr pred)
    | .chosenBy ch cnt flt => .chosenBy (mapPlayerExpr tr ch) cnt (mapPlayerFilter tr flt)
    | .randomPlayer flt => .randomPlayer (mapPlayerFilter tr flt)
  tr.onPlayerExpr pe'

partial def mapCombatRolePred (tr : ExprTransform) : CombatRolePred → CombatRolePred
  | .attacking => .attacking
  | .attackingPlayer who => .attackingPlayer (mapPlayerExpr tr who)
  | .attackingAlone => .attackingAlone
  | .blocking => .blocking
  | .blockingObject atk => .blockingObject (mapObjectExpr tr atk)
  | .blocked => .blocked
  | .unblocked => .unblocked

partial def mapObjectOrPlayerExpr (tr : ExprTransform) : ObjectOrPlayerExpr → ObjectOrPlayerExpr
  | .object o => .object (mapObjectExpr tr o)
  | .player p => .player (mapPlayerExpr tr p)
  | .either o p => .either (mapObjectExpr tr o) (mapPlayerExpr tr p)

partial def mapRecipientFilter (tr : ExprTransform) : RecipientFilter → RecipientFilter
  | .player pf => .player (mapPlayerFilter tr pf)
  | .object of => .object (mapObjectFilter tr of)
  | .playerOrObject pf of => .playerOrObject (mapPlayerFilter tr pf) (mapObjectFilter tr of)
  | .any => .any

partial def mapZoneOwnerSpec (tr : ExprTransform) : ZoneOwnerSpec → ZoneOwnerSpec
  | .any => .any
  | .matching pf => .matching (mapPlayerFilter tr pf)
  | .ofPlayer pe => .ofPlayer (mapPlayerExpr tr pe)

partial def mapZoneSetSpec (tr : ExprTransform) (zs : ZoneSetSpec) : ZoneSetSpec :=
  { zs with owner := mapZoneOwnerSpec tr zs.owner }

partial def mapObjectHistoryPred (tr : ExprTransform) : ObjectHistoryPred → ObjectHistoryPred
  | .enteredThisTurn => .enteredThisTurn
  | .attackedThisTurn => .attackedThisTurn
  | .dealtDamageThisTurn co rec? tto =>
    .dealtDamageThisTurn co (rec?.map (mapRecipientFilter tr)) tto
  | .wasDealtDamageThisTurn => .wasDealtDamageThisTurn
  | .receivedCounterThisTurn k? bp? =>
    .receivedCounterThisTurn k? (bp?.map (mapPlayerFilter tr))
  | .putIntoGraveyardFromBattlefieldThisTurn => .putIntoGraveyardFromBattlefieldThisTurn
  | .putIntoGraveyardFromAnywhereThisTurn => .putIntoGraveyardFromAnywhereThisTurn

partial def mapObjectPred (tr : ExprTransform) (op : ObjectPred) : ObjectPred :=
  let op' :=
    match op with
    | .all ps => .all (ps.map (mapObjectPred tr))
    | .any ps => .any (ps.map (mapObjectPred tr))
    | .not p => .not (mapObjectPred tr p)
    | .hasType t => .hasType t
    | .hasSupertype s => .hasSupertype s
    | .hasSubtype sr => .hasSubtype (tr.mapSubtypeRef sr)
    | .hasColor cr => .hasColor (tr.mapColorRef cr)
    | .colorCount cmp n => .colorCount cmp n
    | .named nr => .named nr
    | .hasKeyword kw => .hasKeyword kw
    | .stat k cmp rhs => .stat k cmp (mapValueExpr tr rhs)
    | .statParity k pr => .statParity k (tr.mapParityRef pr)
    | .isToken v => .isToken v
    | .isFaceDown v => .isFaceDown v
    | .isCopy v => .isCopy v
    | .isCommander => .isCommander
    | .isKind k => .isKind k
    | .tapped v => .tapped v
    | .phasedOut v => .phasedOut v
    | .combatRole r => .combatRole (mapCombatRolePred tr r)
    | .hasDesignation tag => .hasDesignation tag
    | .counterCount k? cmp rhs => .counterCount k? cmp (mapValueExpr tr rhs)
    | .sameAs r => .sameAs (tr.mapObjectRef r)
    | .otherThan r => .otherThan (tr.mapObjectRef r)
    | .controlledBy pf => .controlledBy (mapPlayerFilter tr pf)
    | .ownedBy pf => .ownedBy (mapPlayerFilter tr pf)
    | .attachedTo host => .attachedTo (mapObjectExpr tr host)
    | .hasAttachment flt => .hasAttachment (mapObjectFilter tr flt)
    | .targets tgt => .targets (mapObjectOrPlayerExpr tr tgt)
    | .shares ch o => .shares ch (mapObjectExpr tr o)
    | .wasCast => .wasCast
    | .castFrom z => .castFrom z
    | .history h => .history (mapObjectHistoryPred tr h)
    | .chosenAnchorIs anchor => .chosenAnchorIs anchor
  tr.onObjectPred op'

partial def mapObjectFilter (tr : ExprTransform) (flt : ObjectFilter) : ObjectFilter :=
  { zones := mapZoneSetSpec tr flt.zones, pred := mapObjectPred tr flt.pred }

partial def mapObjectExpr (tr : ExprTransform) (oe : ObjectExpr) : ObjectExpr :=
  let oe' :=
    match oe with
    | .this => .this
    | .target slot => .target slot
    | .allTargets => .allTargets
    | .attachedHost => .attachedHost
    | .triggerSubject => .triggerSubject
    | .targetsOf stackObj => .targetsOf (mapObjectExpr tr stackObj)
    | .stepObjects v => .stepObjects (tr.onVar v)
    | .linkedExile src => .linkedExile (mapObjectExpr tr src)
    | .linkedObjects src => .linkedObjects (mapObjectExpr tr src)
    | .costPaidObjects => .costPaidObjects
    | .inZones zs pred => .inZones (mapZoneSetSpec tr zs) (mapObjectPred tr pred)
    | .topOfLibrary owner cnt => .topOfLibrary (mapPlayerExpr tr owner) (mapValueExpr tr cnt)
    | .extremum dir m among => .extremum dir m (mapObjectExpr tr among)
    | .filter objs pred => .filter (mapObjectExpr tr objs) (mapObjectPred tr pred)
    | .union es => .union (es.map (mapObjectExpr tr))
    | .diff a b => .diff (mapObjectExpr tr a) (mapObjectExpr tr b)
  tr.onObjectExpr oe'

partial def mapValueExpr (tr : ExprTransform) (ve : ValueExpr) : ValueExpr :=
  let ve' :=
    match ve with
    | .const n => .const n
    | .chosenX => .chosenX
    | .eventAmount => .eventAmount
    | .objectStat k obj => .objectStat k (mapObjectExpr tr obj)
    | .counterCount k? obj => .counterCount k? (mapObjectExpr tr obj)
    | .aggregate op m objs => .aggregate op m (mapObjectExpr tr objs)
    | .basicLandTypeCount objs => .basicLandTypeCount (mapObjectExpr tr objs)
    | .cardTypeCount objs => .cardTypeCount (mapObjectExpr tr objs)
    | .subtypeCount cat objs => .subtypeCount cat (mapObjectExpr tr objs)
    | .colorCountAmong objs => .colorCountAmong (mapObjectExpr tr objs)
    | .playerMetric m who => .playerMetric m (mapPlayerExpr tr who)
    | .maxControlled pf pred => .maxControlled (mapPlayerFilter tr pf) (mapObjectPred tr pred)
    | .manaSymbols col? objs => .manaSymbols col? (mapObjectExpr tr objs)
    | .manaSpent obj dc => .manaSpent (mapObjectExpr tr obj) dc
    | .castCount k obj => .castCount k (mapObjectExpr tr obj)
    | .stepMetric m v => .stepMetric m (tr.onVar v)
    | .chosenNumberOnSource => .chosenNumberOnSource
    | .binary op a b => .binary op (mapValueExpr tr a) (mapValueExpr tr b)
  tr.onValueExpr ve'

end

def mapLibraryPosSpec (tr : ExprTransform) : LibraryPosSpec → LibraryPosSpec
  | .top => .top
  | .bottom => .bottom
  | .bottomRandom => .bottomRandom
  | .fromTop v => .fromTop (tr.mapValueExpr v)
  | .shuffledIn => .shuffledIn

def mapEventPattern (tr : ExprTransform) : EventPattern → EventPattern
  | .permanentEntered p => .permanentEntered (tr.mapObjectPred p)
  | .permanentDied p n => .permanentDied (tr.mapObjectPred p) n
  | .permanentLeftBattlefield p => .permanentLeftBattlefield (tr.mapObjectPred p)
  | .permanentReturnedToHand p => .permanentReturnedToHand (tr.mapObjectPred p)
  | .attackedWith p n => .attackedWith (tr.mapObjectPred p) n
  | .castSpell p => .castSpell (tr.mapObjectPred p)
  | .drewCard n => .drewCard n
  | .discardedCard p => .discardedCard (tr.mapObjectPred p)
  | .milledCard n => .milledCard n
  | .gainedLife n => .gainedLife n
  | .lostLife n => .lostLife n
  | .dealtDamage co nco => .dealtDamage co nco
  | .activatedLoyalty => .activatedLoyalty
  | .beheld sub => .beheld sub
  | .proliferated => .proliferated
  | .facedDilemma n => .facedDilemma n
  | .exerted p => .exerted (tr.mapObjectPred p)

def mapEventHistoryPred (tr : ExprTransform) : EventHistoryPred → EventHistoryPred
  | .scriedThisTurn who => .scriedThisTurn (tr.mapPlayerFilter who)
  | .surveilledThisTurn who => .surveilledThisTurn (tr.mapPlayerFilter who)
  | .eventOccurredThisTurn who pat =>
    .eventOccurredThisTurn (tr.mapPlayerFilter who) (tr.mapEventPattern pat)
  | .eventOccurredLastTurn who pat =>
    .eventOccurredLastTurn (tr.mapPlayerFilter who) (tr.mapEventPattern pat)
  | .nthResolutionThisTurn n => .nthResolutionThisTurn n
  | .optionalOnceUnusedThisTurn => .optionalOnceUnusedThisTurn

partial def mapCondition (tr : ExprTransform) (c : Condition) : Condition :=
  let c' :=
    match c with
    | .cmp op a b => .cmp op (tr.mapValueExpr a) (tr.mapValueExpr b)
    | .exists o => .exists (tr.mapObjectExpr o)
    | .forAll o p => .forAll (tr.mapObjectExpr o) (tr.mapObjectPred p)
    | .allShare o ch => .allShare (tr.mapObjectExpr o) ch
    | .playerPred w p => .playerPred (tr.mapPlayerExpr w) (tr.mapPlayerPred p)
    | .castPred cp => .castPred (tr.mapCastContextPred cp)
    | .turnHistory hp => .turnHistory (tr.mapEventHistoryPred hp)
    | .stepSucceeded v => .stepSucceeded (tr.onVar v)
    | .duringStep s => .duringStep s
    | .duringPhase p => .duringPhase p
    | .isYourTurn => .isYourTurn
    | .isNight => .isNight
    | .all cs => .all (cs.map (mapCondition tr))
    | .any cs => .any (cs.map (mapCondition tr))
    | .not inner => .not (mapCondition tr inner)
  tr.onCondition c'

def mapDurationExpr (tr : ExprTransform) : DurationExpr → DurationExpr
  | .untilEndOfTurn => .untilEndOfTurn
  | .untilEndOfCombat => .untilEndOfCombat
  | .untilEndOfStepOrPhase sp => .untilEndOfStepOrPhase sp
  | .untilStepOrPhase sp => .untilStepOrPhase sp
  | .untilNextTurnOf w => .untilNextTurnOf (tr.mapPlayerExpr w)
  | .untilEndOfNextTurnOf w => .untilEndOfNextTurnOf (tr.mapPlayerExpr w)
  | .whileControlledBy o w => .whileControlledBy (tr.mapObjectExpr o) (tr.mapPlayerExpr w)
  | .untilLeavesBattlefield o => .untilLeavesBattlefield (tr.mapObjectExpr o)
  | .whileHasCounter o k => .whileHasCounter (tr.mapObjectExpr o) k
  | .whileInZone o z => .whileInZone (tr.mapObjectExpr o) z
  | .whileTapped o => .whileTapped (tr.mapObjectExpr o)
  | .indefinite => .indefinite

end ExprTransform

private def mentionsTargetFold : ExprFold Bool := {
  shortCircuit := id
  onObjectRef := fun r acc => acc || match r with | .target _ => true | _ => false
  onPlayerExpr := fun p acc => acc || match p with | .target _ => true | _ => false
  onObjectExpr := fun o acc => acc || match o with | .target _ | .allTargets => true | _ => false
}

/-- Whether `v` references a chosen target (`ObjectExpr.target` / `PlayerExpr.target`),
so cost computation must evaluate it after CR 601.2c target selection. -/
def ValueExpr.mentionsTarget (v : ValueExpr) : Bool :=
  mentionsTargetFold.foldValueExpr false v

/-- Whether `c` references a chosen target (`ObjectExpr.target` / `PlayerExpr.target`),
so cost computation must evaluate it after CR 601.2c target selection. -/
def Condition.mentionsTarget (c : Condition) : Bool :=
  mentionsTargetFold.foldCondition false c

/-! ### Canonical `ToOracle` Printers -/

/-- Rendering context for `ToOracle` (CR 207). -/
structure PrintCtx where
  /-- Self-reference text (`"this creature"`, `"this permanent"`, card name, or `"~"`). -/
  selfRef : String := "this permanent"
  /-- Render noun phrases in plural form when applicable. -/
  plural : Bool := false
  /-- Capitalize the leading character (sentence start). -/
  capitalize : Bool := false
deriving DecidableEq, Repr, Inhabited, BEq

/-- Canonical Oracle-text printer for card expression and ability AST nodes. -/
class ToOracle (α : Type) where
  toOracle : PrintCtx → α → String

/-- Render `x` to canonical Oracle text under `ctx`. -/
def toOracleStr {α : Type} [ToOracle α] (x : α) (ctx : PrintCtx := {}) : String :=
  let s := ToOracle.toOracle ctx x
  if ctx.capitalize then capitalizeAscii s else s

private def applyCap (ctx : PrintCtx) (s : String) : String :=
  if ctx.capitalize then capitalizeAscii s else s

instance : ToOracle SimpleKeyword where
  toOracle ctx kw := applyCap ctx kw.oracleName

private def renderCmpBound (op : CmpOp) (rhs : String) : String :=
  match op with
  | .eq => rhs
  | .ne => s!"not equal to {rhs}"
  | .lt => s!"less than {rhs}"
  | .le => s!"{rhs} or less"
  | .gt => s!"greater than {rhs}"
  | .ge => s!"{rhs} or greater"

private def renderZonePhrase (z : ZoneKind) : String :=
  match z with
  | .battlefield => "the battlefield"
  | .stack => "the stack"
  | .exile => "exile"
  | .command => "the command zone"
  | .ante => "the ante zone"
  | .outside => "outside the game"
  | .graveyard => "a graveyard"
  | .hand => "a hand"
  | .library => "a library"

private def renderPlayerRel (rel : PlayerRelation) (plural : Bool := false) : String :=
  match rel, plural with
  | .you, _ => "you"
  | .opponent, false => "an opponent"
  | .opponent, true => "opponents"
  | .teammate, false => "a teammate"
  | .teammate, true => "teammates"
  | .anyPlayer, false => "a player"
  | .anyPlayer, true => "players"

private def renderCountRange (cr : CountRange) : String :=
  match cr with
  | .exact 1 => "one"
  | .exact n => englishNumber n
  | .exactX => "X"
  | .upToX => "up to X"
  | .upTo n => s!"up to {englishNumber n}"
  | .between lo hi => s!"{englishNumber lo} to {englishNumber hi}"
  | .anyNumber => "any number of"

mutual

private partial def printPlayerFilter (ctx : PrintCtx) (pf : PlayerFilter) : String :=
  let base := renderPlayerRel pf.relation ctx.plural
  match pf.relation, pf.pred with
  | _, .any => base
  | .anyPlayer, .isDefendingPlayer => "defending player"
  | .anyPlayer, .isSeat _ | .anyPlayer, .thatPlayer => "that player"
  | .anyPlayer, .matchesExpr who => printPlayerExpr { ctx with capitalize := false } who
  | .opponent, .matchesExpr (.target _) => "target opponent"
  | _, p => s!"{base} who {printPlayerPred { ctx with capitalize := false } p}"

private partial def printPlayerPred (ctx : PrintCtx) : PlayerPred → String
  | .any => "is a player"
  | .all ps => String.intercalate " and " (ps.toList.map (printPlayerPred { ctx with capitalize := false }))
  | .anyOf ps => String.intercalate " or " (ps.toList.map (printPlayerPred { ctx with capitalize := false }))
  | .not p => s!"does not ({printPlayerPred { ctx with capitalize := false } p})"
  | .hasDesignation .citysBlessing => "has the city's blessing"
  | .hasDesignation .enduringStory => "has an enduring story"
  | .isMonarch => "is the monarch"
  | .isActivePlayer => "is the active player"
  | .isDefendingPlayer => "is the defending player"
  | .metric m op rhs =>
    let rhsS := printValueExpr { ctx with capitalize := false } rhs
    let mS :=
      match m with
      | .one => "count"
      | .life => "life total"
      | .handSize => "number of cards in hand"
      | .librarySize => "number of cards in library"
      | .graveyardSize => "number of cards in graveyard"
      | .landsPlayedThisTurn => "number of lands played this turn"
      | .spellsCastThisTurn => "number of spells cast this turn"
      | .cardsDrawnThisTurn => "number of cards drawn this turn"
      | .cardsDiscardedThisTurn => "number of cards discarded this turn"
      | .cardsMilledThisTurn => "number of cards milled this turn"
      | .otherSpellsManaValueThisTurn => "total mana value of other spells cast this turn"
      | .lifeGainedThisTurn => "life gained this turn"
      | .lifeLostThisTurn => "life lost this turn"
      | .unspentMana => "unspent mana"
      | .poisonCounters => "poison counters"
      | .opponentsCount => "number of opponents"
      | .dilemmasFacedThisTurn => "number of dilemmas faced this turn"
      | .spellsCastThisGame => "number of spells cast this game"
      | .extraTurnsBegunThisGame => "number of extra turns begun this game"
      | .opponentsAttackedThisTurn => "number of opponents attacked this turn"
      | .opponentsAttackedThisCombat => "number of opponents attacked this combat"
    s!"has {mS} {renderCmpBound op rhsS}"
  | .controls f minC =>
    match minC with
    | .const 1 =>
      let noun := printObjectFilter { ctx with plural := false, capitalize := false } f
      s!"controls {indefinite noun} {noun}"
    | _ =>
      let noun := printObjectFilter { ctx with plural := true, capitalize := false } f
      s!"controls {printValueExpr { ctx with capitalize := false } minC} or more {noun}"
  | .isSeat _ | .thatPlayer => "is that player"
  | .matchesExpr who => s!"is {printPlayerExpr { ctx with capitalize := false } who}"

private partial def printPlayerExpr (ctx : PrintCtx) : PlayerExpr → String
  | .you => "you"
  | .activePlayer => "the active player"
  | .defendingPlayer => "the defending player"
  | .monarch => "the monarch"
  | .target _ => "target player"
  | .controllerOf obj => s!"{printObjectExpr { ctx with capitalize := false } obj}'s controller"
  | .ownerOf obj => s!"{printObjectExpr { ctx with capitalize := false } obj}'s owner"
  | .triggerPlayer .actor => "that player"
  | .triggerPlayer .caster => "that spell's controller"
  | .triggerPlayer .damagedPlayer => "that player"
  | .triggerPlayer .controllerOfSubject => "its controller"
  | .triggerPlayer .ownerOfSubject => "its owner"
  | .triggerPlayer .giftOpponent => "the chosen opponent"
  | .stepPlayers _ => "that player"
  | .matching rel .any =>
    match rel with
    | .you => "you"
    | .opponent => "each opponent"
    | .teammate => "each teammate"
    | .anyPlayer => "each player"
  | .matching .opponent (.not (.matchesExpr (.triggerPlayer _))) =>
    "each other opponent"
  | .matching .anyPlayer (.not (.matchesExpr p)) =>
    s!"each player other than {printPlayerExpr { ctx with capitalize := false } p}"
  | .matching .opponent (.not (.matchesExpr p)) =>
    s!"each opponent other than {printPlayerExpr { ctx with capitalize := false } p}"
  | .matching rel pred =>
    let relS :=
      match rel with
      | .you => "you"
      | .opponent => "each opponent"
      | .teammate => "each teammate"
      | .anyPlayer => "each player"
    s!"{relS} who {printPlayerPred { ctx with capitalize := false } pred}"
  | .chosenBy _ cnt filter =>
    s!"{renderCountRange cnt} chosen {printPlayerFilter { ctx with plural := true, capitalize := false } filter}"
  | .randomPlayer { relation := .opponent, pred := .any } => "a random opponent"
  | .randomPlayer { relation := .anyPlayer, pred := .any } => "a random player"
  | .randomPlayer filter => s!"a random {printPlayerFilter { ctx with capitalize := false } filter}"

private partial def printZoneSetSuffix (ctx : PrintCtx) (zs : ZoneSetSpec) : Option String :=
  if zs.zones == #[.battlefield] then none
  else if zs.zones == #[.stack] then some "on the stack"
  else if zs.zones == #[.exile] then some "in exile"
  else if zs.zones == #[.command] then some "in the command zone"
  else
    let ownerPrefix : String :=
      match zs.owner with
      | .any => "a "
      | .matching { relation := .you, pred := .any } => "your "
      | .matching { relation := .opponent, pred := .any } => "an opponent's "
      | .matching pf => s!"{printPlayerFilter { ctx with capitalize := false } pf}'s "
      | .ofPlayer .you => "your "
      | .ofPlayer pe => s!"{printPlayerExpr { ctx with capitalize := false } pe}'s "
    let zoneWords := zs.zones.toList.map ZoneKind.englishName
    some s!"in {ownerPrefix}{orJoin zoneWords}"

private partial def printObjectPredParts (ctx : PrintCtx) (pred : ObjectPred)
    (zones : ZoneSetSpec) : String := Id.run do
  let rawAtoms : List ObjectPred :=
    match pred with
    | .all ps => ps.toList
    | single => [single]
  let worthyAtoms : List ObjectPred :=
    [.hasSupertype .legendary,
     .not (.hasSubtype (.literal .villain)),
     .any #[.hasColor (.literal .red), .hasColor (.literal .white)],
     .hasType .creature]
  let isWorthy := worthyAtoms.all (fun w => rawAtoms.contains w)
  let atoms : List ObjectPred :=
    if isWorthy then rawAtoms.filter (fun a => !worthyAtoms.contains a)
    else rawAtoms
  let isBf := zones.zones == #[.battlefield]
  let isStack := zones.zones == #[.stack]
  let hasCard := atoms.any (· == .isKind .card)
  let hasPermCard := atoms.any (· == .isKind .permanentCard)
  let hasSpell := atoms.any (· == .isKind .spell)
  let hasToken := atoms.any (· == .isToken true)
  let typeIsHead := !hasCard && !hasPermCard && !hasSpell && !hasToken && isBf
  let mut preMods : List String := []
  let mut colorMods : List String := []
  let mut nonTypeMods : List String := []
  let mut superMods : List String := []
  let mut subtypeMods : List String := []
  let mut typeWords : List String := []
  let mut ctrlSuffix : List String := []
  let mut withClauses : List String := []
  let mut withoutClauses : List String := []
  let mut thatClauses : List String := []
  if isWorthy then
    preMods := preMods ++ ["worthy"]
    typeWords := typeWords ++ [if ctx.plural && typeIsHead then "creatures" else "creature"]
  for a in atoms do
    match a with
    | .otherThan .this =>
      preMods := preMods ++ [if ctx.plural then "other" else "another"]
    | .otherThan .attachedHost =>
      thatClauses := thatClauses ++ ["other than enchanted creature"]
    | .otherThan _ =>
      preMods := preMods ++ [if ctx.plural then "other" else "another"]
    | .tapped true => preMods := preMods ++ ["tapped"]
    | .tapped false => preMods := preMods ++ ["untapped"]
    | .combatRole .attacking => preMods := preMods ++ ["attacking"]
    | .combatRole .blocking => preMods := preMods ++ ["blocking"]
    | .combatRole .blocked => preMods := preMods ++ ["blocked"]
    | .combatRole .unblocked => preMods := preMods ++ ["unblocked"]
    | .combatRole .attackingAlone => thatClauses := thatClauses ++ ["that's attacking alone"]
    | .combatRole (.attackingPlayer who) =>
      thatClauses := thatClauses ++ [s!"attacking {printPlayerExpr { ctx with capitalize := false } who}"]
    | .combatRole (.blockingObject o) =>
      thatClauses := thatClauses ++ [s!"blocking {printObjectExpr { ctx with capitalize := false } o}"]
    | .isFaceDown true => preMods := preMods ++ ["face-down"]
    | .isFaceDown false => preMods := preMods ++ ["face-up"]
    | .isToken true => pure ()
    | .isToken false => preMods := preMods ++ ["nontoken"]
    | .isCommander => preMods := preMods ++ ["commander"]
    | .isCopy true => thatClauses := thatClauses ++ ["that's a copy"]
    | .isCopy false => thatClauses := thatClauses ++ ["that isn't a copy"]
    | .phasedOut true => thatClauses := thatClauses ++ ["that's phased out"]
    | .phasedOut false => pure ()
    | .hasColor (.literal c) => colorMods := colorMods ++ [c.englishName]
    | .hasColor .chosenOnSource | .hasColor (.fromStep _) =>
      thatClauses := thatClauses ++ ["of the chosen color"]
    | .hasColor .commanderIdentity => thatClauses := thatClauses ++ ["in your commander's color identity"]
    | .not (.hasColor (.literal c)) => colorMods := colorMods ++ [s!"non{c.englishName}"]
    | .colorCount .eq 0 => colorMods := colorMods ++ ["colorless"]
    | .colorCount .eq 1 => colorMods := colorMods ++ ["monocolored"]
    | .colorCount .ge 2 => colorMods := colorMods ++ ["multicolored"]
    | .colorCount op n =>
      thatClauses := thatClauses ++ [s!"with {renderCmpBound op (toString n)} colors"]
    | .hasSupertype s => superMods := superMods ++ [s.oracleWord]
    | .not (.hasSupertype s) => superMods := superMods ++ [s!"non{s.oracleWord}"]
    | .hasSubtype (.literal s) => subtypeMods := subtypeMods ++ [s.englishName]
    | .hasSubtype .chosenOnSource | .hasSubtype (.fromStep _) =>
      thatClauses := thatClauses ++ ["of the chosen type"]
    | .not (.hasSubtype (.literal s)) => subtypeMods := subtypeMods ++ [s!"non-{s.englishName}"]
    | .hasType t =>
      typeWords := typeWords ++ [if ctx.plural && typeIsHead then t.pluralName else t.oracleWord]
    | .not (.hasType t) => nonTypeMods := nonTypeMods ++ [s!"non{t.oracleWord}"]
    | .isKind _ => pure ()
    | .any ps =>
      if a == ObjectPred.historic then
        superMods := superMods ++ ["historic"]
      else if ps == #[.combatRole .attacking, .combatRole .blocking] then
        preMods := preMods ++ ["attacking or blocking"]
      else if ps.size == 2 &&
          (match ps[0]!, ps[1]! with
           | .stat .power op1 rhs1, .stat .toughness op2 rhs2 => op1 == op2 && rhs1 == rhs2
           | _, _ => false) then
        match ps[0]! with
        | .stat .power op rhs =>
          withClauses := withClauses ++
            [s!"power or toughness {renderCmpBound op (printValueExpr { ctx with capitalize := false } rhs)}"]
        | _ => pure ()
      else if ps.all (fun | .hasType _ => true | _ => false) then
        let ws := ps.toList.filterMap (fun
          | .hasType t => some (if ctx.plural && typeIsHead then t.pluralName else t.oracleWord)
          | _ => none)
        typeWords := typeWords ++ [orJoin ws]
      else if ps.all (fun | .hasColor (.literal _) => true | _ => false) then
        let cs := ps.toList.filterMap (fun
          | .hasColor (.literal c) => some c.englishName
          | _ => none)
        colorMods := colorMods ++ [orJoin cs]
      else if ps.all (fun | .hasSubtype (.literal _) => true | _ => false) then
        let ss := ps.toList.filterMap (fun
          | .hasSubtype (.literal s) => some s.englishName
          | _ => none)
        subtypeMods := subtypeMods ++ [orJoin ss]
      else
        let mixedWord? : ObjectPred → Option String
          | .hasType t => some (if ctx.plural && typeIsHead then t.pluralName else t.oracleWord)
          | .hasSubtype (.literal s) => some (if ctx.plural && typeIsHead then s.pluralName else s.englishName)
          | .hasSupertype s => some s.oracleWord
          | .all #[.hasSupertype s, .hasType t]
          | .all #[.hasType t, .hasSupertype s] =>
            some s!"{s.oracleWord} {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
          | .all #[.not (.hasType neg), .hasType t]
          | .all #[.hasType t, .not (.hasType neg)] =>
            some s!"non{neg.oracleWord} {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
          | .all #[.not (.hasSubtype (.literal s)), .hasType t]
          | .all #[.hasType t, .not (.hasSubtype (.literal s))] =>
            some s!"non-{s.englishName} {if ctx.plural && typeIsHead then t.pluralName else t.oracleWord}"
          | _ => none
        let mixedWords := ps.toList.filterMap mixedWord?
        if mixedWords.length == ps.size && !mixedWords.isEmpty then
          typeWords := typeWords ++ [orJoin mixedWords]
        else if typeWords.isEmpty && subtypeMods.isEmpty && !hasCard && !hasSpell && !hasPermCard && !hasToken then
          typeWords := typeWords ++
            [String.intercalate " or " (ps.toList.map (printObjectPredParts ctx · zones))]
        else
          thatClauses := thatClauses ++
            [String.intercalate " or " (ps.toList.map (printObjectPredParts ctx · zones))]
    | .controlledBy { relation := .you, pred := .any } =>
      ctrlSuffix := ctrlSuffix ++ ["you control"]
    | .controlledBy { relation := .opponent, pred := .any } =>
      ctrlSuffix := ctrlSuffix ++ ["an opponent controls"]
    | .controlledBy { relation := .teammate, pred := .any } =>
      ctrlSuffix := ctrlSuffix ++ ["a teammate controls"]
    | .controlledBy pf =>
      ctrlSuffix := ctrlSuffix ++ [s!"{printPlayerFilter { ctx with capitalize := false } pf} controls"]
    | .ownedBy { relation := .you, pred := .any } =>
      ctrlSuffix := ctrlSuffix ++ ["you own"]
    | .ownedBy { relation := .opponent, pred := .any } =>
      ctrlSuffix := ctrlSuffix ++ ["an opponent owns"]
    | .ownedBy pf =>
      ctrlSuffix := ctrlSuffix ++ [s!"{printPlayerFilter { ctx with capitalize := false } pf} owns"]
    | .hasKeyword kw => withClauses := withClauses ++ [kw.oracleName]
    | .not (.hasKeyword kw) => withoutClauses := withoutClauses ++ [kw.oracleName]
    | .stat k op rhs =>
      withClauses := withClauses ++
        [s!"{k.oracleWord} {renderCmpBound op (printValueExpr { ctx with capitalize := false } rhs)}"]
    | .statParity k .odd => withClauses := withClauses ++ [s!"odd {k.oracleWord}"]
    | .statParity k .even => withClauses := withClauses ++ [s!"even {k.oracleWord}"]
    | .statParity k .chosenOnSource | .statParity k (.fromStep _) =>
      withClauses := withClauses ++ [s!"{k.oracleWord} of the chosen quality"]
    | .counterCount (some k) .ge (.const 1) =>
      withClauses := withClauses ++ [s!"{k.countersPhrase 1} on it"]
    | .counterCount (some k) .eq (.const 0) =>
      withClauses := withClauses ++ [s!"no {k.oracleName} counters on it"]
    | .counterCount (some k) op rhs =>
      withClauses := withClauses ++
        [s!"{renderCmpBound op (printValueExpr { ctx with capitalize := false } rhs)} {k.oracleName} counters on it"]
    | .counterCount none .ge (.const 1) =>
      withClauses := withClauses ++ ["a counter on it"]
    | .counterCount none .eq (.const 0) =>
      withClauses := withClauses ++ ["no counters on it"]
    | .counterCount none op rhs =>
      withClauses := withClauses ++
        [s!"{renderCmpBound op (printValueExpr { ctx with capitalize := false } rhs)} counters on it"]
    | .named (.literal n) => thatClauses := thatClauses ++ [s!"named {n}"]
    | .named .chosenOnSource => thatClauses := thatClauses ++ ["with the chosen name"]
    | .hasDesignation .ringBearer => thatClauses := thatClauses ++ ["that's a Ring-bearer"]
    | .hasDesignation .goaded => preMods := preMods ++ ["goaded"]
    | .hasDesignation .prepared => preMods := preMods ++ ["prepared"]
    | .hasDesignation .harnessed => preMods := preMods ++ ["harnessed"]
    | .sameAs .this => thatClauses := thatClauses ++ [s!"that is {ctx.selfRef}"]
    | .sameAs (.stepVar _) => thatClauses := thatClauses ++ ["that is one of those objects"]
    | .sameAs _ => thatClauses := thatClauses ++ ["that is that object"]
    | .attachedTo host =>
      thatClauses := thatClauses ++ [s!"attached to {printObjectExpr { ctx with capitalize := false } host}"]
    | .hasAttachment f =>
      withClauses := withClauses ++ [s!"{printObjectFilter { ctx with capitalize := false } f} attached to it"]
    | .targets (.object o) =>
      thatClauses := thatClauses ++ [s!"that targets {printObjectExpr { ctx with capitalize := false } o}"]
    | .targets (.player p) =>
      thatClauses := thatClauses ++ [s!"that targets {printPlayerExpr { ctx with capitalize := false } p}"]
    | .targets (.either o p) =>
      thatClauses := thatClauses ++
        [s!"that targets {printObjectExpr { ctx with capitalize := false } o} or {printPlayerExpr { ctx with capitalize := false } p}"]
    | .shares ch o =>
      match ch with
      | .name =>
        let oS := printObjectExpr { ctx with capitalize := false } o
        let oWithArt :=
          match o with
          | .inZones .. => s!"{indefinite oS} {oS}"
          | _ => oS
        thatClauses := thatClauses ++ [s!"with the same name as {oWithArt}"]
      | _ =>
        let chS :=
          match ch with
          | .color => "a color"
          | .cardType => "a card type"
          | .creatureType => "a creature type"
          | .subtype => "a subtype"
          | .name => "a name"
        thatClauses := thatClauses ++ [s!"that shares {chS} with {printObjectExpr { ctx with capitalize := false } o}"]
    | .wasCast => thatClauses := thatClauses ++ ["that was cast"]
    | .castFrom z => thatClauses := thatClauses ++ [s!"that was cast from {renderZonePhrase z}"]
    | .history .enteredThisTurn => thatClauses := thatClauses ++ ["that entered this turn"]
    | .history .attackedThisTurn => thatClauses := thatClauses ++ ["that attacked this turn"]
    | .history (.dealtDamageThisTurn combatOnly rec? thisTurnOnly) =>
      let dmg := if combatOnly then "combat damage" else "damage"
      let recS :=
        match rec? with
        | none | some .any => ""
        | some (.player pf) => s!" to {printPlayerFilter { ctx with capitalize := false } pf}"
        | some (.object f) => s!" to {printObjectFilter { ctx with capitalize := false } f}"
        | some (.playerOrObject pf f) =>
          s!" to {printPlayerFilter { ctx with capitalize := false } pf} or {printObjectFilter { ctx with capitalize := false } f}"
      let whenS := if thisTurnOnly then " this turn" else ""
      thatClauses := thatClauses ++ [s!"that dealt {dmg}{recS}{whenS}"]
    | .history .wasDealtDamageThisTurn =>
      thatClauses := thatClauses ++ ["that was dealt damage this turn"]
    | .history (.receivedCounterThisTurn kind? byPlayer?) =>
      let kS := match kind? with
        | some k => s!"one or more {k.oracleName} counters"
        | none => "one or more counters"
      let whoS := match byPlayer? with
        | some { relation := .you, pred := .any } => "you've put"
        | some pf => s!"{printPlayerFilter { ctx with capitalize := false } pf} put"
        | none => "had"
      if byPlayer?.isSome then
        thatClauses := thatClauses ++ [s!"that {whoS} {kS} on this turn"]
      else
        thatClauses := thatClauses ++ [s!"that had {kS} put on it this turn"]
    | .history .putIntoGraveyardFromBattlefieldThisTurn =>
      thatClauses := thatClauses ++ ["that were put there from the battlefield this turn"]
    | .history .putIntoGraveyardFromAnywhereThisTurn =>
      thatClauses := thatClauses ++ ["that were put there from anywhere this turn"]
    | .chosenAnchorIs anchor =>
      thatClauses := thatClauses ++ [s!"whose chosen option is {anchor}"]
    | .not inner =>
      thatClauses := thatClauses ++ [s!"that isn't {printObjectPredParts ctx inner zones}"]
    | .all _ => pure ()
  let headNoun : List String :=
    if hasSpell then
      typeWords ++ [if ctx.plural then "spells" else "spell"]
    else if hasPermCard then
      typeWords ++ [if ctx.plural then "permanent cards" else "permanent card"]
    else if hasCard then
      typeWords ++ [if ctx.plural then "cards" else "card"]
    else if hasToken then
      typeWords ++ [if ctx.plural then "tokens" else "token"]
    else if !typeWords.isEmpty then
      if isStack then typeWords ++ [if ctx.plural then "spells" else "spell"]
      else if !isBf then typeWords ++ [if ctx.plural then "cards" else "card"]
      else typeWords
    else if !subtypeMods.isEmpty then
      if isStack then [if ctx.plural then "spells" else "spell"]
      else if !isBf then [if ctx.plural then "cards" else "card"]
      else []
    else if isStack then
      [if ctx.plural then "spells" else "spell"]
    else if isBf then
      [if ctx.plural then "permanents" else "permanent"]
    else
      [if ctx.plural then "cards" else "card"]
  let zoneSuffix :=
    match printZoneSetSuffix ctx zones with
    | some z => [z]
    | none => []
  let withSuffix :=
    if withClauses.isEmpty then []
    else ["with " ++ String.intercalate " and " withClauses]
  let withoutSuffix :=
    if withoutClauses.isEmpty then []
    else ["without " ++ String.intercalate " and " withoutClauses]
  let parts :=
    preMods ++ colorMods ++ nonTypeMods ++ superMods ++ subtypeMods ++ headNoun ++
      ctrlSuffix ++ zoneSuffix ++ withSuffix ++ withoutSuffix ++ thatClauses
  return String.intercalate " " (parts.filter (!·.isEmpty))

private partial def printObjectFilter (ctx : PrintCtx) (f : ObjectFilter) : String :=
  printObjectPredParts ctx f.pred f.zones

private partial def printObjectExpr (ctx : PrintCtx) : ObjectExpr → String
  | .this => ctx.selfRef
  | .target _ => "target"
  | .allTargets => "each target"
  | .attachedHost => "enchanted or equipped permanent"
  | .triggerSubject => "that object"
  | .targetsOf stackObj => s!"objects targeted by {printObjectExpr { ctx with capitalize := false } stackObj}"
  | .stepObjects _ => "those objects"
  | .linkedExile src => s!"cards exiled with {printObjectExpr { ctx with capitalize := false } src}"
  | .linkedObjects src => s!"objects linked with {printObjectExpr { ctx with capitalize := false } src}"
  | .costPaidObjects => "those exiled cards"
  | .inZones zs pred => printObjectPredParts ctx pred zs
  | .topOfLibrary owner cnt =>
    let whoS :=
      match owner with
      | .you => "your"
      | pe => s!"{printPlayerExpr { ctx with capitalize := false } pe}'s"
    match cnt with
    | .const 1 => s!"the top card of {whoS} library"
    | _ => s!"the top {printValueExpr { ctx with capitalize := false } cnt} cards of {whoS} library"
  | .extremum dir m among =>
    let adj := match dir with | .max => "greatest" | .min => "least"
    s!"{printObjectExpr { ctx with plural := false, capitalize := false } among} with the {adj} {m.oracleWord}"
  | .filter objs pred =>
    s!"{printObjectExpr { ctx with capitalize := false } objs} matching {printObjectPredParts { ctx with capitalize := false } pred .battlefield}"
  | .union es =>
    String.intercalate " and " (es.toList.map (printObjectExpr { ctx with capitalize := false }))
  | .diff a b =>
    s!"{printObjectExpr { ctx with capitalize := false } a} other than {printObjectExpr { ctx with capitalize := false } b}"

private partial def printValueExpr (ctx : PrintCtx) : ValueExpr → String
  | .const n => toString n
  | .chosenX => "X"
  | .eventAmount => "that amount"
  | .objectStat k obj =>
    s!"{printObjectExpr { ctx with plural := false, capitalize := false } obj}'s {k.oracleWord}"
  | .counterCount (some k) obj =>
    s!"the number of {k.oracleName} counters on {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .counterCount none obj =>
    s!"the number of counters on {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .aggregate .count _ objs =>
    s!"the number of {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .sum (.stat k) objs =>
    s!"the total {k.oracleWord} of {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .sum (.counterCount (some k)) objs =>
    s!"the total number of {k.oracleName} counters on {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .sum _ objs =>
    s!"the total among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .max (.stat k) objs =>
    s!"the greatest {k.oracleWord} among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .min (.stat k) objs =>
    s!"the least {k.oracleWord} among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .countDistinct (.stat k) objs =>
    s!"the number of different {k.pluralOracleWord} among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .countDistinct .name objs =>
    s!"the number of differently named {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .max _ objs =>
    s!"the greatest value among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .min _ objs =>
    s!"the least value among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .aggregate .countDistinct _ objs =>
    s!"the number of different values among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .basicLandTypeCount objs =>
    s!"the number of basic land types among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .cardTypeCount objs =>
    s!"the number of card types among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .subtypeCount cat objs =>
    s!"the number of {cat.oraclePhrase} among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .colorCountAmong objs =>
    s!"the number of colors among {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .playerMetric m who =>
    let isYou := who == .you
    let poss := if isYou then "your" else s!"{printPlayerExpr { ctx with capitalize := false } who}'s"
    let subj := if isYou then "you" else printPlayerExpr { ctx with capitalize := false } who
    match m with
    | .one => s!"the number of players matching {subj}"
    | .life => s!"{poss} life total"
    | .handSize => s!"the number of cards in {poss} hand"
    | .librarySize => s!"the number of cards in {poss} library"
    | .graveyardSize => s!"the number of cards in {poss} graveyard"
    | .landsPlayedThisTurn =>
      if isYou then "the number of lands you've played this turn"
      else s!"the number of lands {subj} played this turn"
    | .spellsCastThisTurn =>
      if isYou then "the number of spells you've cast this turn"
      else s!"the number of spells {subj} cast this turn"
    | .cardsDrawnThisTurn =>
      if isYou then "the number of cards you've drawn this turn"
      else s!"the number of cards {subj} drew this turn"
    | .cardsDiscardedThisTurn =>
      if isYou then "the number of cards you've discarded this turn"
      else s!"the number of cards {subj} discarded this turn"
    | .cardsMilledThisTurn =>
      if isYou then "the number of cards put into your graveyard from your library this turn"
      else s!"the number of cards put into {poss} graveyard from {poss} library this turn"
    | .otherSpellsManaValueThisTurn =>
      if isYou then "the total mana value of other spells you've cast this turn"
      else s!"the total mana value of other spells {subj} cast this turn"
    | .lifeGainedThisTurn => s!"the amount of life {subj} gained this turn"
    | .lifeLostThisTurn => s!"the amount of life {subj} lost this turn"
    | .unspentMana =>
      if isYou then "the amount of unspent mana you have"
      else s!"the amount of unspent mana {subj} has"
    | .poisonCounters =>
      if isYou then "the number of poison counters you have"
      else s!"the number of poison counters {subj} has"
    | .opponentsCount =>
      if isYou then "the number of opponents you have"
      else s!"the number of opponents {subj} has"
    | .dilemmasFacedThisTurn =>
      if isYou then "the number of dilemmas you've faced this turn"
      else s!"the number of dilemmas {subj} faced this turn"
    | .spellsCastThisGame =>
      if isYou then "the number of spells you've cast this game"
      else s!"the number of spells {subj} cast this game"
    | .extraTurnsBegunThisGame =>
      if isYou then "the number of extra turns you've begun this game"
      else s!"the number of extra turns {subj} begun this game"
    | .opponentsAttackedThisTurn =>
      if isYou then "the number of opponents you attacked this turn"
      else s!"the number of opponents {subj} attacked this turn"
    | .opponentsAttackedThisCombat =>
      if isYou then "the number of opponents you attacked this combat"
      else s!"the number of opponents {subj} attacked this combat"
  | .maxControlled who pred =>
    let whoS := printPlayerFilter { ctx with plural := false, capitalize := false } who
    let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
    s!"the greatest number of {noun} {whoS} controls"
  | .manaSymbols (some c) objs =>
    s!"the number of {c.englishName} mana symbols in the mana costs of {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .manaSymbols none objs =>
    s!"the number of mana symbols in the mana costs of {printObjectExpr { ctx with plural := true, capitalize := false } objs}"
  | .manaSpent obj false =>
    s!"the amount of mana spent to cast {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .manaSpent obj true =>
    s!"the number of colors of mana spent to cast {printObjectExpr { ctx with plural := false, capitalize := false } obj}"
  | .castCount .kicked obj =>
    s!"the number of times {printObjectExpr { ctx with plural := false, capitalize := false } obj} was kicked"
  | .castCount .squad obj =>
    s!"the number of times {printObjectExpr { ctx with plural := false, capitalize := false } obj}'s squad cost was paid"
  | .castCount .replicate obj =>
    s!"the number of times {printObjectExpr { ctx with plural := false, capitalize := false } obj}'s replicate cost was paid"
  | .stepMetric .movedCount _ => "the number of cards moved this way"
  | .stepMetric .createdCount _ => "the number of tokens created this way"
  | .stepMetric .damageDealt _ => "the amount of damage dealt this way"
  | .stepMetric .excessDamage _ => "the excess damage dealt this way"
  | .stepMetric .lifeChanged _ => "that much life"
  | .stepMetric .countersChanged _ => "the number of counters modified this way"
  | .stepMetric .sumPower _ => "the total power of creatures affected this way"
  | .stepMetric .chosenNumber _ => "the chosen number"
  | .chosenNumberOnSource => "the chosen number"
  | .binary .mul (.const 2) x => s!"twice {printValueExpr { ctx with capitalize := false } x}"
  | .binary .divFloor x (.const 2) =>
    s!"half {printValueExpr { ctx with capitalize := false } x}, rounded down"
  | .binary .add a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} plus {printValueExpr { ctx with capitalize := false } b}"
  | .binary .sub a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} minus {printValueExpr { ctx with capitalize := false } b}"
  | .binary .mul a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} times {printValueExpr { ctx with capitalize := false } b}"
  | .binary .divFloor a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} divided by {printValueExpr { ctx with capitalize := false } b}, rounded down"
  | .binary .max a b =>
    s!"the greater of {printValueExpr { ctx with capitalize := false } a} and {printValueExpr { ctx with capitalize := false } b}"
  | .binary .min a b =>
    s!"the lesser of {printValueExpr { ctx with capitalize := false } a} and {printValueExpr { ctx with capitalize := false } b}"

end

instance : ToOracle PlayerFilter where toOracle ctx x := applyCap ctx (printPlayerFilter ctx x)
instance : ToOracle PlayerPred where toOracle ctx x := applyCap ctx (printPlayerPred ctx x)
instance : ToOracle PlayerExpr where toOracle ctx x := applyCap ctx (printPlayerExpr ctx x)
instance : ToOracle ObjectPred where
  toOracle ctx x := applyCap ctx (printObjectPredParts ctx x .battlefield)
instance : ToOracle ObjectFilter where toOracle ctx x := applyCap ctx (printObjectFilter ctx x)
instance : ToOracle ObjectExpr where toOracle ctx x := applyCap ctx (printObjectExpr ctx x)
instance : ToOracle ValueExpr where toOracle ctx x := applyCap ctx (printValueExpr ctx x)

instance : ToOracle LibraryPosSpec where
  toOracle ctx
    | .top => applyCap ctx "on top of its owner's library"
    | .bottom => applyCap ctx "on the bottom of its owner's library"
    | .bottomRandom => applyCap ctx "on the bottom of its owner's library in a random order"
    | .fromTop v =>
      applyCap ctx s!"{printValueExpr { ctx with capitalize := false } v} from the top of its owner's library"
    | .shuffledIn => applyCap ctx "shuffled into its owner's library"

private def printEventHistory (ctx : PrintCtx) : EventHistoryPred → String
  | .scriedThisTurn { relation := .you, pred := .any } => "you've scried this turn"
  | .scriedThisTurn pf => s!"{printPlayerFilter { ctx with capitalize := false } pf} scried this turn"
  | .surveilledThisTurn { relation := .you, pred := .any } => "you've surveilled this turn"
  | .surveilledThisTurn pf =>
    s!"{printPlayerFilter { ctx with capitalize := false } pf} surveilled this turn"
  | .eventOccurredThisTurn who pat => printEventAtTurn ctx who pat "this turn"
  | .eventOccurredLastTurn who pat => printEventAtTurn ctx who pat "last turn"
  | .nthResolutionThisTurn 1 => "this is the first time this ability has resolved this turn"
  | .nthResolutionThisTurn 2 => "this is the second time this ability has resolved this turn"
  | .nthResolutionThisTurn 3 => "this is the third time this ability has resolved this turn"
  | .nthResolutionThisTurn n => s!"this is time {n} this ability has resolved this turn"
  | .optionalOnceUnusedThisTurn => "this optional effect hasn't been used this turn"
where
  printEventAtTurn (ctx : PrintCtx) (who : PlayerFilter) (pat : EventPattern) (whenS : String) : String :=
    let whoS :=
      match who with
      | { relation := .you, pred := .any } => "you"
      | pf => printPlayerFilter { ctx with capitalize := false } pf
    match pat with
    | .permanentEntered pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      let under :=
        match who with
        | { relation := .anyPlayer, pred := .any } => ""
        | { relation := .you, pred := .any } => " under your control"
        | pf => s!" under {printPlayerFilter { ctx with capitalize := false } pf}'s control"
      s!"{indefinite noun} {noun} entered{under} {whenS}"
    | .permanentDied pred 1 =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{indefinite noun} {noun} died {whenS}"
    | .permanentDied pred n =>
      let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
      s!"{englishNumber n} or more {noun} died {whenS}"
    | .permanentLeftBattlefield pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{indefinite noun} {noun} left the battlefield {whenS}"
    | .permanentReturnedToHand pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      let toHand :=
        match who with
        | { relation := .you, pred := .any } => "your hand"
        | { relation := .anyPlayer, pred := .any } => "its owner's hand"
        | pf => s!"{printPlayerFilter { ctx with capitalize := false } pf}'s hand"
      s!"{indefinite noun} {noun} was returned to {toHand} from the battlefield {whenS}"
    | .attackedWith (.all #[]) 1 => s!"{whoS} attacked {whenS}"
    | .attackedWith pred 1 =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{whoS} attacked with {indefinite noun} {noun} {whenS}"
    | .attackedWith pred n =>
      let noun := printObjectPredParts { ctx with plural := true, capitalize := false } pred .battlefield
      s!"{whoS} attacked with {englishNumber n} or more {noun} {whenS}"
    | .castSpell pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .stack
      s!"{whoS} cast {indefinite noun} {noun} {whenS}"
    | .drewCard 1 => s!"{whoS} drew a card {whenS}"
    | .drewCard n => s!"{whoS} drew {englishNumber n} or more cards {whenS}"
    | .discardedCard (.all #[]) => s!"{whoS} discarded a card {whenS}"
    | .discardedCard pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .yourHand
      s!"{whoS} discarded {indefinite noun} {noun} {whenS}"
    | .milledCard 1 => s!"{whoS} milled a card {whenS}"
    | .milledCard n => s!"{whoS} milled {englishNumber n} or more cards {whenS}"
    | .gainedLife 1 => s!"{whoS} gained life {whenS}"
    | .gainedLife n => s!"{whoS} gained {n} or more life {whenS}"
    | .lostLife 1 => s!"{whoS} lost life {whenS}"
    | .lostLife n => s!"{whoS} lost {n} or more life {whenS}"
    | .dealtDamage true false => s!"{whoS} were dealt combat damage {whenS}"
    | .dealtDamage false true => s!"{whoS} were dealt noncombat damage {whenS}"
    | .dealtDamage _ _ => s!"{whoS} were dealt damage {whenS}"
    | .activatedLoyalty => s!"{whoS} activated a loyalty ability {whenS}"
    | .beheld sub => s!"{whoS} beheld {indefinite sub.englishName} {sub.englishName} {whenS}"
    | .proliferated => s!"{whoS} proliferated {whenS}"
    | .facedDilemma 1 => s!"{whoS} faced a dilemma {whenS}"
    | .facedDilemma n => s!"{whoS} faced {englishNumber n} or more dilemmas {whenS}"
    | .exerted pred =>
      let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield
      s!"{noun} was exerted {whenS}"

private def printCastPred : CastContextPred → String
  | .wasKicked _ => "this spell was kicked"
  | .giftPromised _ => "the gift was promised"
  | .impendingPaid _ => "its impending cost was paid"
  | .teamworkPaid _ => "its teamwork cost was paid"
  | .sneakPaid _ => "its sneak cost was paid"
  | .beamMeUpPaid _ => "its beam me up cost was paid"
  | .castFrom z _ => s!"this spell was cast from {renderZonePhrase z}"
  | .castDuringYourMainPhase _ => "you cast this spell during your main phase"
  | .manaSpentMatches .fromTreasure _ => "mana from a Treasure was spent to cast this spell"
  | .manaSpentMatches .fromSource _ => "mana produced by this permanent was spent to cast this spell"
  | .manaSpentMatches (.ofColor c) _ =>
    s!"{c.englishName} mana was spent to cast this spell"
  | .manaSpentMatches (.amount op n) _ =>
    s!"{renderCmpBound op (toString n)} mana was spent to cast this spell"
  | .manaSpentMatches (.colorCount op n) _ =>
    s!"{renderCmpBound op (toString n)} colors of mana were spent to cast this spell"
  | .manaSpentMatches (.withRider .cantBeCountered) _ =>
    "uncounterable mana was spent to cast this spell"
  | .manaSpentMatches (.withRider .gainsHaste) _ =>
    "haste-granting mana was spent to cast this spell"
  | .manaSpentMatches (.withRider (.entersWithPlusOneCounters n)) _ =>
    s!"+{n}/+{n}-counter mana was spent to cast this spell"

private partial def printCondition (ctx : PrintCtx) : Condition → String
  | .cmp op a b =>
    s!"{printValueExpr { ctx with capitalize := false } a} is {renderCmpBound op (printValueExpr { ctx with capitalize := false } b)}"
  | .exists (.inZones zs pred) =>
    let noun := printObjectPredParts { ctx with plural := false, capitalize := false } pred zs
    s!"there is {indefinite noun} {noun}"
  | .exists objs =>
    s!"there is {printObjectExpr { ctx with plural := false, capitalize := false } objs}"
  | .forAll objs pred =>
    s!"every {printObjectExpr { ctx with plural := false, capitalize := false } objs} is {printObjectPredParts { ctx with plural := false, capitalize := false } pred .battlefield}"
  | .allShare objs ch =>
    let chS :=
      match ch with
      | .color => "a color"
      | .cardType => "a card type"
      | .creatureType => "a creature type"
      | .subtype => "a subtype"
      | .name => "a name"
    s!"all {printObjectExpr { ctx with plural := true, capitalize := false } objs} share {chS}"
  | .playerPred .you (.hasDesignation .citysBlessing) => "you have the city's blessing"
  | .playerPred .you (.hasDesignation .enduringStory) => "you have an enduring story"
  | .playerPred .you .isMonarch => "you're the monarch"
  | .playerPred who pred =>
    s!"{printPlayerExpr { ctx with capitalize := false } who} {printPlayerPred { ctx with capitalize := false } pred}"
  | .castPred cp => printCastPred cp
  | .turnHistory hp => printEventHistory ctx hp
  | .stepSucceeded _ => "you do"
  | .duringStep s => s!"it's the {s.englishName}"
  | .duringPhase p => s!"it's the {p.englishName}"
  | .isYourTurn => "it's your turn"
  | .isNight => "it's night"
  | .all cs =>
    String.intercalate " and " (cs.toList.map (printCondition { ctx with capitalize := false }))
  | .any cs =>
    String.intercalate " or " (cs.toList.map (printCondition { ctx with capitalize := false }))
  | .not .isYourTurn => "it's not your turn"
  | .not .isNight => "it's day"
  | .not c => s!"not ({printCondition { ctx with capitalize := false } c})"

instance : ToOracle Condition where
  toOracle ctx c := applyCap ctx (printCondition ctx c)

instance : ToOracle DurationExpr where
  toOracle ctx d :=
    let s :=
      match d with
      | .untilEndOfTurn => "until end of turn"
      | .untilEndOfCombat => "until end of combat"
      | .untilEndOfStepOrPhase sp => s!"until end of the {sp.englishName}"
      | .untilStepOrPhase sp => s!"until the {sp.englishName}"
      | .untilNextTurnOf .you => "until your next turn"
      | .untilNextTurnOf who =>
        s!"until {printPlayerExpr { ctx with capitalize := false } who}'s next turn"
      | .untilEndOfNextTurnOf .you => "until the end of your next turn"
      | .untilEndOfNextTurnOf who =>
        s!"until the end of {printPlayerExpr { ctx with capitalize := false } who}'s next turn"
      | .whileControlledBy obj .you =>
        s!"for as long as you control {printObjectExpr { ctx with capitalize := false } obj}"
      | .whileControlledBy obj who =>
        s!"for as long as {printPlayerExpr { ctx with capitalize := false } who} controls {printObjectExpr { ctx with capitalize := false } obj}"
      | .untilLeavesBattlefield obj =>
        s!"until {printObjectExpr { ctx with capitalize := false } obj} leaves the battlefield"
      | .whileHasCounter obj k =>
        s!"for as long as {printObjectExpr { ctx with capitalize := false } obj} has {k.countersPhrase 1} on it"
      | .whileInZone obj .battlefield =>
        s!"for as long as {printObjectExpr { ctx with capitalize := false } obj} remains on the battlefield"
      | .whileInZone obj .exile =>
        s!"for as long as {printObjectExpr { ctx with capitalize := false } obj} remains exiled"
      | .whileInZone obj z =>
        s!"for as long as {printObjectExpr { ctx with capitalize := false } obj} remains in {renderZonePhrase z}"
      | .whileTapped obj =>
        s!"for as long as {printObjectExpr { ctx with capitalize := false } obj} remains tapped"
      | .indefinite => "for the rest of the game"
    applyCap ctx s

end Mtg.Engine
