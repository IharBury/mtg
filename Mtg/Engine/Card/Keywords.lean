import Mtg.Engine.Card.Cost

/-!
# Parameterized Keyword Abilities (Layer 2 — CR 702, CR 122.1b)

Layer-2 parameterized keyword abilities and keyword counters:

- `SimpleKeyword` (37 unit constructors, CR 702)
- `GiftKind` (CR 702.174d–i), `QualityFilter` (CR 702.11d),
  `ProtectionQuality` (CR 702.16)
- `KeywordAbility` (23 constructors: `.simple` + 22 parameterized keywords)
- `CounterKind.grantedKeyword?` covering all 15 CR 122.1b keyword counters
- Functorial Layer 3 `HasTextChange` (canonical `ToOracle` lives in `Mtg.Engine.Card.CostManaPrint`), and multiplicity-
  preserving array helpers for cumulative keywords (CR 702.21b / 702.44d /
  702.83b / 702.85 / 702.91b / 702.101b / 702.108b / 702.116b / 702.121b /
  702.125c / 702.164b).

Non-keyword `"can't be blocked"` (CR 509.1b) is not a CR 702 keyword and lives
on `StaticAbility.cantBeBlocked` / Layer 6 continuous effects.
-/

namespace Mtg.Engine

/-- Gift variants defined by CR 702.174d–i. -/
inductive GiftKind where
  /-- CR 702.174d: Gift a Food. -/
  | food
  /-- CR 702.174e: Gift a card. -/
  | card
  /-- CR 702.174f: Gift a tapped Fish. -/
  | tappedFish
  /-- CR 702.174g: Gift an extra turn. -/
  | extraTurn
  /-- CR 702.174h: Gift a Treasure. -/
  | treasure
  /-- CR 702.174i: Gift an Octopus. -/
  | octopus
deriving DecidableEq, Inhabited, BEq

namespace GiftKind

def oraclePhrase : GiftKind → String
  | .food => "a Food"
  | .card => "a card"
  | .tappedFish => "a tapped Fish"
  | .extraTurn => "an extra turn"
  | .treasure => "a Treasure"
  | .octopus => "an Octopus"

def ofOracle? (s : String) : Option GiftKind :=
  match s.trimAscii.copy.map Char.toLower with
  | "a food" | "food" => some .food
  | "a card" | "card" => some .card
  | "a tapped fish" | "tapped fish" => some .tappedFish
  | "an extra turn" | "extra turn" => some .extraTurn
  | "a treasure" | "treasure" => some .treasure
  | "an octopus" | "octopus" => some .octopus
  | _ => none

end GiftKind

/-- Quality filter for `"hexproof from [quality]"` (CR 702.11d). -/
inductive QualityFilter where
  | color (c : ColorRef)
  | cardType (t : CardType)
  | subtype (s : SubtypeRef)
  | objectPred (pred : ObjectPred)
  | multicolored
deriving Inhabited, BEq, HasTextChange

/-- Quality protected against by `"protection from [quality]"` (CR 702.16). -/
inductive ProtectionQuality where
  | color (c : ColorRef)
  | cardType (t : CardType)
  | chosenCardType
  | subtype (s : SubtypeRef)
  | quality (pred : ObjectPred)
  | everything
  | allColors
  | colorless
  | notInCommanderIdentity
deriving Inhabited, BEq, HasTextChange

/-- Unified, parameterized CR 702 keyword ability (23 constructors: `.simple` +
22 parameterized keywords). Stored as `Array KeywordAbility` on `CardDef`,
`CustomTokenSpec`, `CopyModification`, and Layer 6 `AbilitySet`. -/
inductive KeywordAbility where
  /-- One of the 37 parameter-free CR 702 keywords. -/
  | simple (kw : SimpleKeyword)
  /-- Hexproof or hexproof from `[quality]` (CR 702.11 / 702.11d). -/
  | hexproof (from? : Option QualityFilter := none)
  /-- Ward `[cost]` (CR 702.21). -/
  | ward (cost : CostSpec)
  /-- Protection from `[quality]` (CR 702.16). -/
  | protection (fromQuality : ProtectionQuality)
  /-- `[Land-predicate]walk` (CR 702.14; e.g. Islandwalk = `.hasSubtype (.literal .island)`). -/
  | landwalk (pred : ObjectPred)
  /-- Toxic `n` (CR 702.164). -/
  | toxic (n : Nat)
  /-- Affinity for `[filter]` (CR 702.41). -/
  | affinity (forWhat : ObjectFilter)
  /-- Equip `[filter]` `[cost]` (CR 702.6). -/
  | equip (filter : ObjectPred) (cost : CostSpec)
  /-- Cycling / `[Type]cycling` `[cost]` (CR 702.29). -/
  | cycling (typeFilter? : Option ObjectPred) (cost : CostSpec)
  /-- Kicker `[cost]` (CR 702.33). -/
  | kicker (cost : CostSpec)
  /-- Gift `[kind]` (CR 702.174). -/
  | gift (kind : GiftKind)
  /-- Flashback `[cost]` (CR 702.34). -/
  | flashback (cost : CostSpec)
  /-- Morph `[cost]` (CR 702.37; face-down cast is `{3}`, turn-face-up special action is `cost`). -/
  | morph (cost : CostSpec)
  /-- Impending `counters`—`[cost]` (CR 702.176). -/
  | impending (counters : Nat) (cost : CostSpec)
  /-- Sneak `[cost]` (CR 702.190). -/
  | sneak (cost : CostSpec)
  /-- Crew `power` (CR 702.122). -/
  | crew (power : Nat)
  /-- Teamwork `count` (CR 702.194). -/
  | teamwork (count : Nat)
  /-- Beam me up `[cost]` (CR 702.196). -/
  | beamMeUp (cost : CostSpec)
  /-- Squad `[cost]` (CR 702.157). -/
  | squad (cost : CostSpec)
  /-- Multikicker `[cost]` (CR 702.33c). -/
  | multikicker (cost : CostSpec)
  /-- Suspend `counters`—`[cost]` (CR 702.62). -/
  | suspend (counters : Nat) (cost : CostSpec)
  /-- Replicate `[cost]` (CR 702.56). -/
  | replicate (cost : CostSpec)
  /-- Hideaway `count` (CR 702.75). -/
  | hideaway (count : Nat)
  /-- Living weapon (CR 702.92): when this Equipment enters, create a 0/0 black Phyrexian Germ
  creature token, then attach this Equipment to it. -/
  | livingWeapon
  /-- Assist (CR 702.132): another player may pay some or all of the generic mana in this spell's cost. -/
  | assist
  /-- Demonstrate (CR 702.144): when you cast this spell, you may copy it; if you do, choose an
  opponent to also copy it. -/
  | demonstrate
  /-- Saddle `power` (CR 702.171): tap other untapped creatures with total power ≥ `power` as a sorcery
  to make this permanent saddled until end of turn. -/
  | saddle (power : Nat)
  /-- Start your engines! (CR 702.179): if you have no speed, it starts at 1 as a state-based action. -/
  | startYourEngines
  /-- Evoke `[cost]` (CR 702.74): alternative casting cost; when this enters, if evoke cost was paid, sacrifice it. -/
  | evoke (cost : CostSpec)
  /-- Escape `[cost]` (CR 702.138): cast this card from your graveyard by paying `[cost]`. -/
  | escape (cost : CostSpec)
  /-- Champion `[filter]` (CR 702.72): ETB sacrifice unless exile another `[filter]` you control; LTB return it. -/
  | champion (filter : ObjectPred)
  /-- Vanishing `n` (CR 702.63; `0` = Vanishing without number per CR 702.63b). -/
  | vanishing (counters : Nat)
  /-- Overload `[cost]` (CR 702.96): alternative cost replacing "target" with "each". -/
  | overload (cost : CostSpec)
  /-- Dredge `n` (CR 702.52): if you would draw a card, you may mill `n` cards and return this card from your graveyard to your hand instead. -/
  | dredge (count : Nat)
  /-- Web-slinging `[cost]` (CR 702.188): alternative cost paying `[cost]` and returning a tapped creature you control to its owner's hand. -/
  | webSlinging (cost : CostSpec)
  /-- Firebending `n` (CR 702.189): whenever this creature attacks, add `n` `{R}`; until end of combat, you don't lose this mana as steps and phases end. -/
  | firebending (count : Nat)
  /-- Mayhem `[cost]` (CR 702.187): alternative cost to cast this card from your graveyard if you discarded it this turn. -/
  | mayhem (cost : CostSpec)
  /-- Unearth `[cost]` (CR 702.84): return this card from your graveyard to the battlefield as a sorcery; it gains haste; exile at next end step or if it would leave. -/
  | unearth (cost : CostSpec)
  /-- Miracle `[cost]` (CR 702.94): when you draw this card if it's the first card you drew this turn, you may reveal and cast it for `[cost]`. -/
  | miracle (cost : CostSpec)
  /-- Escalate `[cost]` (CR 702.120): pay `[cost]` for each mode chosen beyond the first. -/
  | escalate (cost : CostSpec)
  /-- Devour `factor` (CR 702.82): as this creature enters, you may sacrifice any number of creatures; it enters with `factor` times that many +1/+1 counters on it. -/
  | devour (factor : Nat)
  /-- Entwine `[cost]` (CR 702.42): choose all modes if you pay `[cost]` as an additional cost. -/
  | entwine (cost : CostSpec)
  /-- Casualty `power` (CR 702.153): as you cast this spell, you may sacrifice a creature with
  power `power` or greater; when you do, copy the spell and you may choose new targets. -/
  | casualty (power : Nat)
  /-- Annihilator `count` (CR 702.86): whenever this creature attacks, defending player sacrifices `count` permanents of their choice. -/
  | annihilator (count : Nat)
  /-- Echo `[cost]` (CR 702.30): at the beginning of your upkeep, if this came under your control since the beginning of your last upkeep, sacrifice it unless you pay `[cost]`. -/
  | echo (cost : CostSpec)
  /-- Encore `[cost]` (CR 702.141): exile this card from your graveyard as a sorcery for `[cost]` to create attacking token copies for each opponent. -/
  | encore (cost : CostSpec)
  /-- Backup `count` (CR 702.165): when this creature enters, put `count` +1/+1 counters on target creature; if another creature, it gains the following printed abilities until end of turn. -/
  | backup (count : Nat)
  /-- Bestow `[cost]` (CR 702.103): cast for `[cost]` as an Aura spell with enchant creature; becomes a creature again if unattached or target illegal on resolution. -/
  | bestow (cost : CostSpec)
  /-- Partner—`[label]` (CR 702.124i, e.g. `Partner—Character select`): you can have two commanders if both have the same Partner—`[label]` ability. -/
  | partnerLabel (label : String)
  /-- Partner with `[name]` (CR 702.124j): two-commander pairing with `[name]` plus ETB search trigger. -/
  | partnerWith (partnerName : String)
  /-- Graft `count` (CR 702.58): enters with `count` +1/+1 counters; whenever another creature enters, if this permanent has a +1/+1 counter on it, you may move a +1/+1 counter from this permanent onto it. -/
  | graft (count : Nat)
  /-- Modular `count` (CR 702.43): enters with `count` +1/+1 counters; when it dies, you may put its +1/+1 counters on target artifact creature. -/
  | modular (count : Nat)
deriving Inhabited, BEq, HasTextChange

/-- All 15 CR 122.1b keyword counters mapped to the `KeywordAbility` they grant
in Layer 6 (CR 613.1f / 613.7c). -/
def CounterKind.grantedKeyword? : CounterKind → Option KeywordAbility
  | .flying => some (.simple .flying)
  | .firstStrike => some (.simple .firstStrike)
  | .doubleStrike => some (.simple .doubleStrike)
  | .deathtouch => some (.simple .deathtouch)
  | .decayed => some (.simple .decayed)
  | .exalted => some (.simple .exalted)
  | .haste => some (.simple .haste)
  | .hexproof => some (.hexproof none)
  | .indestructible => some (.simple .indestructible)
  | .lifelink => some (.simple .lifelink)
  | .menace => some (.simple .menace)
  | .reach => some (.simple .reach)
  | .shadow => some (.simple .shadow)
  | .trample => some (.simple .trample)
  | .vigilance => some (.simple .vigilance)
  | _ => none

/-- Precomputed table of all 15 CR 122.1b `(CounterKind, KeywordAbility)` pairs. -/
def CounterKind.keywordCounters : Array (CounterKind × KeywordAbility) :=
  (CounterKind.all.filterMap fun k => k.grantedKeyword?.map (k, ·)).toArray

namespace KeywordAbility

/-- Canonical `islandwalk` keyword ability (CR 702.14). -/
def islandwalk : KeywordAbility :=
  .landwalk (.hasSubtype (.literal .island))

/-- Canonical `nonbasic landwalk` keyword ability (CR 702.14). -/
def nonbasicLandwalk : KeywordAbility :=
  .landwalk (.all #[.hasType .land, .not (.hasSupertype .basic)])

/-- Canonical `legendary landwalk` keyword ability (CR 702.14). -/
def legendaryLandwalk : KeywordAbility :=
  .landwalk (.all #[.hasType .land, .hasSupertype .legendary])

/-- Canonical `snow landwalk` keyword ability (CR 702.14). -/
def snowLandwalk : KeywordAbility :=
  .landwalk (.all #[.hasType .land, .hasSupertype .snow])

/-- True when multiple instances of `kw` are cumulative and must retain
multiplicity (CR 113.2c; 702.21b / 702.33c / 702.41b / 702.44d / 702.56b /
702.63c / 702.75a / 702.83b / 702.85 / 702.91b / 702.92a / 702.101b / 702.108b /
702.116b / 702.121b / 702.125c / 702.144a / 702.157b / 702.164b). -/
def isCumulative : KeywordAbility → Bool
  | .simple s => s.isCumulative
  | .ward _ | .toxic _ | .affinity _ | .squad _ | .multikicker _ | .replicate _ | .hideaway _
  | .livingWeapon | .demonstrate | .vanishing _ | .firebending _ | .devour _ | .casualty _
  | .annihilator _ | .echo _ | .backup _ | .graft _ | .modular _ => true
  | _ => false

/-- Parse a single lowercase/mixed-case inline keyword name (all `SimpleKeyword`s,
bare `hexproof`, `living weapon`, `assist`, `demonstrate`, `start your engines!`,
or `<land-subtype>walk` / `nonbasic landwalk` / `legendary landwalk` / `snow landwalk`). -/
def ofSimpleName? (s : String) : Option KeywordAbility :=
  let low := s.trimAscii.copy.map Char.toLower
  match SimpleKeyword.ofName? low with
  | some sk => some (.simple sk)
  | none =>
    if low == "hexproof" then some (.hexproof none)
    else if low == "living weapon" then some .livingWeapon
    else if low == "assist" then some .assist
    else if low == "demonstrate" then some .demonstrate
    else if low == "start your engines!" || low == "start your engines" then some .startYourEngines
    else if low == "vanishing" then some (.vanishing 0)
    else if low == "nonbasic landwalk" then some nonbasicLandwalk
    else if low == "legendary landwalk" then some legendaryLandwalk
    else if low == "snow landwalk" then some snowLandwalk
    else if low.endsWith "walk" && low.length > 4 then
      let stem := (low.dropEnd 4).copy
      match CardSubtype.ofOracle? stem with
      | some sub =>
        if sub.kind == .land then some (.landwalk (.hasSubtype (.literal sub))) else none
      | none => none
    else none

/-- Whether `kw` satisfies a Layer-1 `KeywordTag` test (`ObjectPred.hasKeyword`). -/
def matchesTag (kw : KeywordAbility) (tag : KeywordTag) : Bool :=
  match kw, tag with
  | .simple s, .simple t => s == t
  | .hexproof _, .param .hexproof => true
  | .ward _, .param .ward => true
  | .protection _, .param .protection => true
  | .landwalk _, .param (.landwalk none) => true
  | .landwalk pred, .param (.landwalk (some sub)) =>
    match pred with
    | .hasSubtype (.literal s) => s == sub
    | .all ps => ps.contains (.hasSubtype (.literal sub))
    | _ => false
  | .toxic n, .param .toxic => n > 0
  | .affinity _, .param .affinity => true
  | .equip _ _, .param .equip => true
  | .cycling _ _, .param .cycling => true
  | .kicker _, .param .kicker => true
  | .gift _, .param .gift => true
  | .flashback _, .param .flashback => true
  | .morph _, .param .morph => true
  | .impending _ _, .param .impending => true
  | .sneak _, .param .sneak => true
  | .crew _, .param .crew => true
  | .teamwork _, .param .teamwork => true
  | .beamMeUp _, .param .beamMeUp => true
  | .squad _, .param .squad => true
  | .multikicker _, .param .multikicker => true
  | .suspend _ _, .param .suspend => true
  | .replicate _, .param .replicate => true
  | .hideaway _, .param .hideaway => true
  | .livingWeapon, .param .livingWeapon => true
  | .assist, .param .assist => true
  | .demonstrate, .param .demonstrate => true
  | .saddle _, .param .saddle => true
  | .startYourEngines, .param .startYourEngines => true
  | .evoke _, .param .evoke => true
  | .escape _, .param .escape => true
  | .champion _, .param .champion => true
  | .vanishing _, .param .vanishing => true
  | .overload _, .param .overload => true
  | .dredge _, .param .dredge => true
  | .webSlinging _, .param .webSlinging => true
  | .firebending _, .param .firebending => true
  | .mayhem _, .param .mayhem => true
  | .unearth _, .param .unearth => true
  | .miracle _, .param .miracle => true
  | .escalate _, .param .escalate => true
  | .devour _, .param .devour => true
  | .entwine _, .param .entwine => true
  | .casualty _, .param .casualty => true
  | .annihilator _, .param .annihilator => true
  | .echo _, .param .echo => true
  | .encore _, .param .encore => true
  | .backup _, .param .backup => true
  | .bestow _, .param .bestow => true
  | .partnerLabel _, .param .partnerLabel => true
  | .partnerWith _, .param .partnerWith => true
  | .graft _, .param .graft => true
  | .modular _, .param .modular => true
  | _, _ => false

/-- Extract the ward `CostSpec`, if `kw` is `.ward`. -/
def wardCost? : KeywordAbility → Option CostSpec
  | .ward c => some c
  | _ => none

/-- Canonical display-sort rank matching traditional Oracle keyword ordering. -/
def displayOrder : KeywordAbility → Nat
  | .simple .flash => 0
  | .simple .haste => 1
  | .simple .vigilance => 2
  | .simple .flying => 3
  | .simple .menace => 4
  | .hexproof _ => 5
  | .simple .shroud => 6
  | .simple .indestructible => 7
  | .simple .reach => 8
  | .simple .trample => 9
  | .simple .deathtouch => 10
  | .simple .defender => 11
  | .simple .lifelink => 12
  | .simple .firstStrike => 13
  | .landwalk _ => 14
  | .simple .storied => 15
  | .simple .doubleStrike => 16
  | .simple .fear => 17
  | .simple .prowess => 18
  | .simple .ascend => 19
  | .simple .shadow => 20
  | .simple .changeling => 21
  | .simple .convoke => 22
  | .simple .decayed => 23
  | .simple .exalted => 24
  | .simple .splitSecond => 25
  | .simple .improvise => 26
  | .simple .daybound => 27
  | .simple .nightbound => 28
  | .simple .cascade => 29
  | .simple .myriad => 30
  | .simple .undying => 31
  | .simple .extort => 32
  | .simple .station => 33
  | .simple .sunburst => 34
  | .simple .battleCry => 35
  | .simple .melee => 36
  | .simple .rebound => 37
  | .simple .undaunted => 38
  | .simple .partner => 39
  | .simple .delve => 40
  | .simple .storm => 41
  | .simple .evolve => 42
  | .simple .infect => 43
  | .simple .spree => 44
  | .simple .increment => 45
  | .simple .paradigm => 46
  | .simple .skulk => 47
  | .simple .devoid => 48
  | .simple .gravestorm => 49
  | .simple .retrace => 50
  | .simple .fuse => 51
  | .simple .riot => 52
  | .ward _ => 53
  | .protection _ => 54
  | .toxic _ => 55
  | .affinity _ => 56
  | .equip _ _ => 57
  | .cycling _ _ => 58
  | .kicker _ => 59
  | .gift _ => 60
  | .flashback _ => 61
  | .morph _ => 62
  | .impending _ _ => 63
  | .sneak _ => 64
  | .crew _ => 65
  | .teamwork _ => 66
  | .beamMeUp _ => 67
  | .squad _ => 68
  | .multikicker _ => 69
  | .suspend _ _ => 70
  | .replicate _ => 71
  | .hideaway _ => 72
  | .livingWeapon => 73
  | .assist => 74
  | .demonstrate => 75
  | .saddle _ => 76
  | .startYourEngines => 77
  | .evoke _ => 78
  | .escape _ => 79
  | .champion _ => 80
  | .vanishing _ => 81
  | .overload _ => 82
  | .dredge _ => 83
  | .webSlinging _ => 84
  | .firebending _ => 85
  | .mayhem _ => 86
  | .unearth _ => 87
  | .miracle _ => 88
  | .escalate _ => 89
  | .devour _ => 90
  | .entwine _ => 91
  | .casualty _ => 92
  | .annihilator _ => 93
  | .echo _ => 94
  | .encore _ => 95
  | .backup _ => 96
  | .bestow _ => 97
  | .partnerLabel _ => 98
  | .partnerWith _ => 99
  | .graft _ => 100
  | .modular _ => 101

/-- Append `k` to `ks`, retaining multiplicity when `k.isCumulative` and
deduplicating otherwise. -/
def add (ks : Array KeywordAbility) (k : KeywordAbility) : Array KeywordAbility :=
  if k.isCumulative || !ks.contains k then ks.push k else ks

/-- Merge two `Array KeywordAbility` lists, retaining multiplicity for cumulative
keywords and deduplicating non-cumulative keywords. -/
def merge (a b : Array KeywordAbility) : Array KeywordAbility :=
  b.foldl add a

/-- Merge every keyword array in `kss`. -/
def mergeAll (kss : Array (Array KeywordAbility)) : Array KeywordAbility :=
  kss.foldl merge #[]

/-- True when `ks` contains `.simple s`. -/
@[inline] def hasSimple (ks : Array KeywordAbility) (s : SimpleKeyword) : Bool :=
  ks.contains (.simple s)

/-- Count occurrences of `.simple s` in `ks`. -/
def countSimple (ks : Array KeywordAbility) (s : SimpleKeyword) : Nat :=
  ks.foldl (fun n k => if k == .simple s then n + 1 else n) 0

@[inline] def hasFlying (ks : Array KeywordAbility) : Bool := hasSimple ks .flying
@[inline] def hasFirstStrike (ks : Array KeywordAbility) : Bool := hasSimple ks .firstStrike
@[inline] def hasDoubleStrike (ks : Array KeywordAbility) : Bool := hasSimple ks .doubleStrike
@[inline] def hasDeathtouch (ks : Array KeywordAbility) : Bool := hasSimple ks .deathtouch
@[inline] def hasDecayed (ks : Array KeywordAbility) : Bool := hasSimple ks .decayed
@[inline] def hasDefender (ks : Array KeywordAbility) : Bool := hasSimple ks .defender
@[inline] def hasExalted (ks : Array KeywordAbility) : Bool := hasSimple ks .exalted
@[inline] def hasFlash (ks : Array KeywordAbility) : Bool := hasSimple ks .flash
@[inline] def hasHaste (ks : Array KeywordAbility) : Bool := hasSimple ks .haste
@[inline] def hasIndestructible (ks : Array KeywordAbility) : Bool := hasSimple ks .indestructible
@[inline] def hasLifelink (ks : Array KeywordAbility) : Bool := hasSimple ks .lifelink
@[inline] def hasMenace (ks : Array KeywordAbility) : Bool := hasSimple ks .menace
@[inline] def hasReach (ks : Array KeywordAbility) : Bool := hasSimple ks .reach
@[inline] def hasTrample (ks : Array KeywordAbility) : Bool := hasSimple ks .trample
@[inline] def hasVigilance (ks : Array KeywordAbility) : Bool := hasSimple ks .vigilance
@[inline] def hasShadow (ks : Array KeywordAbility) : Bool := hasSimple ks .shadow
@[inline] def hasChangeling (ks : Array KeywordAbility) : Bool := hasSimple ks .changeling
@[inline] def hasSplitSecond (ks : Array KeywordAbility) : Bool := hasSimple ks .splitSecond
@[inline] def hasConvoke (ks : Array KeywordAbility) : Bool := hasSimple ks .convoke
@[inline] def hasImprovise (ks : Array KeywordAbility) : Bool := hasSimple ks .improvise
@[inline] def hasAscend (ks : Array KeywordAbility) : Bool := hasSimple ks .ascend
@[inline] def hasStoried (ks : Array KeywordAbility) : Bool := hasSimple ks .storied
@[inline] def hasDaybound (ks : Array KeywordAbility) : Bool := hasSimple ks .daybound
@[inline] def hasProwess (ks : Array KeywordAbility) : Bool := hasSimple ks .prowess
@[inline] def hasShroud (ks : Array KeywordAbility) : Bool := hasSimple ks .shroud
@[inline] def hasFear (ks : Array KeywordAbility) : Bool := hasSimple ks .fear
@[inline] def hasRebound (ks : Array KeywordAbility) : Bool := hasSimple ks .rebound
@[inline] def hasDelve (ks : Array KeywordAbility) : Bool := hasSimple ks .delve
@[inline] def hasStorm (ks : Array KeywordAbility) : Bool := hasSimple ks .storm
@[inline] def hasInfect (ks : Array KeywordAbility) : Bool := hasSimple ks .infect
@[inline] def hasSkulk (ks : Array KeywordAbility) : Bool := hasSimple ks .skulk
@[inline] def hasDevoid (ks : Array KeywordAbility) : Bool := hasSimple ks .devoid
@[inline] def hasGravestorm (ks : Array KeywordAbility) : Bool := hasSimple ks .gravestorm
@[inline] def hasRetrace (ks : Array KeywordAbility) : Bool := hasSimple ks .retrace

/-- Individual devour factors for each `.devour n` instance in `ks` (CR 113.2c / 702.82a–b). -/
def devourValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .devour n => if n > 0 then some n else none | _ => none

/-- True when `ks` grants unconditional hexproof (CR 702.11). -/
def hasHexproof (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .hexproof none => true | _ => false

/-- True when `ks` contains Islandwalk (`.landwalk (.hasSubtype (.literal .island))`). -/
def hasIslandwalk (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .landwalk (.hasSubtype (.literal s)) => s == .island | _ => false

/-- All ward `CostSpec`s in `ks`, preserving multiplicity (CR 702.21b). -/
def wardCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap wardCost?

/-- Total printed/granted prowess instances in `ks` (CR 702.108b). -/
def prowessCount (ks : Array KeywordAbility) : Nat :=
  countSimple ks .prowess

/-- Total cascade instances in `ks` (CR 702.85). -/
def cascadeCount (ks : Array KeywordAbility) : Nat :=
  countSimple ks .cascade

/-- Total riot instances in `ks` (CR 702.136b). -/
def riotCount (ks : Array KeywordAbility) : Nat :=
  countSimple ks .riot

/-- Total toxic value across all `.toxic n` instances in `ks` (CR 702.164b). -/
def toxicTotal (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun acc k => match k with | .toxic n => acc + n | _ => acc) 0

/-- True when any keyword in `ks` matches `tag`. -/
def hasTag (ks : Array KeywordAbility) (tag : KeywordTag) : Bool :=
  ks.any (·.matchesTag tag)

end KeywordAbility

/-!
Singleton `KeywordAbility` constants in `namespace Keyword` so card definitions
and tests stay concise (`#[Keyword.flying, Keyword.haste]`).
-/
namespace Keyword
def flying : KeywordAbility := .simple .flying
def firstStrike : KeywordAbility := .simple .firstStrike
def doubleStrike : KeywordAbility := .simple .doubleStrike
def deathtouch : KeywordAbility := .simple .deathtouch
def decayed : KeywordAbility := .simple .decayed
def defender : KeywordAbility := .simple .defender
def exalted : KeywordAbility := .simple .exalted
def flash : KeywordAbility := .simple .flash
def haste : KeywordAbility := .simple .haste
def hexproof : KeywordAbility := .hexproof none
def indestructible : KeywordAbility := .simple .indestructible
def lifelink : KeywordAbility := .simple .lifelink
def menace : KeywordAbility := .simple .menace
def reach : KeywordAbility := .simple .reach
def trample : KeywordAbility := .simple .trample
def vigilance : KeywordAbility := .simple .vigilance
def shadow : KeywordAbility := .simple .shadow
def changeling : KeywordAbility := .simple .changeling
def splitSecond : KeywordAbility := .simple .splitSecond
def convoke : KeywordAbility := .simple .convoke
def improvise : KeywordAbility := .simple .improvise
def ascend : KeywordAbility := .simple .ascend
def storied : KeywordAbility := .simple .storied
def daybound : KeywordAbility := .simple .daybound
def nightbound : KeywordAbility := .simple .nightbound
def prowess : KeywordAbility := .simple .prowess
def cascade : KeywordAbility := .simple .cascade
def myriad : KeywordAbility := .simple .myriad
def undying : KeywordAbility := .simple .undying
def extort : KeywordAbility := .simple .extort
def station : KeywordAbility := .simple .station
def sunburst : KeywordAbility := .simple .sunburst
def shroud : KeywordAbility := .simple .shroud
def fear : KeywordAbility := .simple .fear
def battleCry : KeywordAbility := .simple .battleCry
def melee : KeywordAbility := .simple .melee
def rebound : KeywordAbility := .simple .rebound
def undaunted : KeywordAbility := .simple .undaunted
def partner : KeywordAbility := .simple .partner
def delve : KeywordAbility := .simple .delve
def storm : KeywordAbility := .simple .storm
def evolve : KeywordAbility := .simple .evolve
def infect : KeywordAbility := .simple .infect
def spree : KeywordAbility := .simple .spree
def skulk : KeywordAbility := .simple .skulk
def devoid : KeywordAbility := .simple .devoid
def gravestorm : KeywordAbility := .simple .gravestorm
def retrace : KeywordAbility := .simple .retrace
def riot : KeywordAbility := .simple .riot
def islandwalk : KeywordAbility := KeywordAbility.islandwalk
end Keyword

-- Compile-time guards for `KeywordAbility` and `CounterKind.grantedKeyword?`.

end Mtg.Engine
