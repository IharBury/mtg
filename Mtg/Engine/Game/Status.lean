import Mtg.Engine.Card.CardDef
import Mtg.Engine.Card.Counter
import Mtg.Engine.Mana
import Mtg.Engine.Turn
import Mtg.Engine.Zone

/-!
# Permanent status (CR 110.5)

The `Status` a permanent carries: tapping, damage, combat state, counters,
designations, and as-enters choices (CR 110.5).
-/

namespace Mtg.Engine

/-- What an attacking creature is attacking (CR 508.1b / 506.3). -/
inductive AttackTarget where
  | player (p : PlayerId)
  | planeswalker (pw : ObjectId)
  | battle (b : ObjectId)            -- non-goal today (508.1b)
deriving DecidableEq, Inhabited, BEq

/-- Modifications applied as a permanent enters the battlefield from a non-cast
effect (CR 614.1c / 508.4 / 611.2 / 122.6). -/
inductive EnterMod where
  | loseAllAbilities
  | keywords (ks : Array KeywordAbility)
  | additionalSubtype (sub : CardSubtype)
  | attacking
  | counter (kind : CounterKind) (n : Nat) (entersWith : Bool := true)
  | manifest
  | cloak
  | faceDown
  | faceDownForest
  | faceDownCyberman
  | assimilate
  | onlyTreasureArtifact
  | typeMod (mod : TypeSetMod)
  | craftedWith (ids : Array ObjectId)
  | onlyEnchantCreatures
  | enchantRestriction (slot : TargetSlot)
deriving Inhabited, BEq

/-- Permanent status (CR 110.5) and designations (CR 400.7 / 701.54b). -/
structure Status where
  tapped : Bool := false
  damage : Int := 0
  summoningSick : Bool := true
  /-- True once this permanent's control has changed or been affected by a Layer-2
  control-changing effect while on the battlefield (CR 302.6 / 613.1b). -/
  controlChanged : Bool := false
  /-- Player, planeswalker, or battle this creature is attacking (CR 508.1b / 506.3). -/
  attackingTarget : Option AttackTarget := none
  /-- Attacking creatures this creature is blocking (CR 509.1a / 510.1d). -/
  blocking : Array ObjectId := #[]
  /-- Set when this attacker becomes blocked (CR 509.1h). Remains true even if
  every blocking creature leaves combat. -/
  blocked : Bool := false
  /-- Counters carried by this object (CR 122.1). -/
  counters : CounterBag := #[]
  /-- This permanent is prepared (Reality Fracture). -/
  prepared : Bool := false
  /-- Phased out (CR 702.26). Treated as though it does not exist. -/
  phasedOut : Bool := false
  /-- Host this Aura or Equipment phased out with. -/
  phasedWith : Option ObjectId := none
  /-- Controller of this permanent as it phased out (CR 702.26b / 702.26m–n / 800.4c).
  Cleared when it phases back in. -/
  phasedOutController : Option PlayerId := none
  /-- `Game.events` index of this permanent's most recent phase-out or phased-out arrival.
  Cleared when it phases back in. -/
  phasedOutEventIdx : Option Nat := none
  /-- CR 610.3 / 610.4 (Out of Time, The Moment): Source permanent until whose departure
  this phased-out permanent remains phased out (does not phase in during untap steps). -/
  phasedOutUntilSourceLeaves : Option ObjectId := none
  /-- CR 702.26 / Unyaro: Remains phased out until any player planeswalks (does not phase in
  during controller's untap step). -/
  phasedOutUntilPlaneswalk : Bool := false
  /-- CR 702.26 / Disciple of Caelus Nin: Remains phased out indefinitely because its
  "until [event]" phase-in was prevented by a "permanents can't phase in" effect. -/
  phasedOutPermanently : Bool := false
  /-- The Mind Stone (or similar) has been harnessed. -/
  harnessed : Bool := false
  /-- This permanent is currently showing its back face (MSH modal DFC). -/
  transformed : Bool := false
  /-- Odd/even choice (Gollum). `none` until chosen; `some true` is odd. -/
  chosenOdd : Option Bool := none
  /-- Creature type chosen as this permanent entered (Unexpected Party) or secretly chosen (A Killer Among Us). -/
  chosenCreatureType : Option CardSubtype := none
  /-- Planeswalker type chosen as this permanent entered (Deification, CR 205.3j / 614.12). -/
  chosenPlaneswalkerType : Option CardSubtype := none
  /-- Player who secretly chose `chosenCreatureType` (A Killer Among Us, CR 701 / MKM). -/
  secretChooser : Option PlayerId := none
  /-- Color chosen as this permanent entered (Room of Refuge). -/
  chosenColor : Option Color := none
  /-- Two distinct colors chosen as this permanent entered (Seal of the Guildpact). -/
  chosenColors : ColorSet := ColorSet.empty
  /-- Creature on the battlefield haunted by this exiled card (CR 702.55a Haunt). -/
  hauntingId : Option ObjectId := none
  /-- Card name chosen as this permanent entered (Meddling Mage). -/
  chosenName : Option String := none
  /-- All card names chosen for this permanent (Day of the Moon). -/
  chosenNames : Array String := #[]
  /-- Face down (morph/manifest, CR 702.37 / 701.40). A 2/2 creature with no abilities. -/
  faceDown : Bool := false
  /-- Manifested face down (CR 701.40a–b). May be turned face up for its mana cost if it is a creature card. -/
  manifested : Bool := false
  /-- CR 708.2 / 305.6: Face-down permanent whose defining effect sets its copiable characteristics
  to a colorless Forest land with no name or other types/abilities (with intrinsic `{T}: Add {G}`
  per CR 305.6; e.g. Yedora, Grave Gardener). Contrast CR 708.2a for the default 2/2 creature mask
  when an effect specifies no characteristics. -/
  faceDownForest : Bool := false
  /-- CR 708.2 (WHO Cybermen): Face-down permanent whose defining effect sets its copiable
  characteristics to a 2/2 colorless nameless Cyberman artifact creature with no abilities. -/
  faceDownCyberman : Bool := false
  /-- CR 702.168 / 701.58: Face-down disguised or cloaked permanent/spell whose defining effect
  grants `ward {2}` in addition to the default 2/2 colorless nameless creature mask. -/
  faceDownWard : Bool := false
  /-- Players during whose next untap step this permanent won't untap because they exerted it (CR 701.43a). -/
  exertedUntilNextUntapOf : Array PlayerId := #[]
  /-- Players currently goading this permanent (CR 701.15b). -/
  goadedBy : Array PlayerId := #[]
  /-- Players whose goad designation on this permanent ends as their next turn
  begins (CR 701.15a). -/
  goadedUntilNextTurnOf : Array PlayerId := #[]
  /-- Anchor word chosen as this permanent entered the battlefield (CR 614.12). -/
  chosenAnchor : Option String := none
  /-- Card type chosen as this permanent entered (Serra's Emissary). -/
  chosenCardType : Option CardType := none
  /-- Basic land type chosen as this permanent entered (Multiversal Passage, CR 205.3i / 305.7). -/
  chosenBasicLandType : Option CardSubtype := none
  /-- Number chosen as this permanent entered (CR 614.12). -/
  chosenNumber : Option Int := none
  /-- Amount of life paid as this permanent entered (Phyrexian Processor, CR 614.1c / 614.12). -/
  etbLifePaid : Option Nat := none
  /-- Saddled designation (CR 702.171b); cleared during cleanup, not copiable. -/
  saddled : Bool := false
  /-- Solved designation for Cases (CR 720.3b); persists until the Case leaves the battlefield, not copiable. -/
  solved : Bool := false
  /-- Suspected designation (CR 701.60); grants menace and "can't block" in Layer 6, not copiable. -/
  suspected : Bool := false
  /-- Monstrous designation (CR 701.37b); persists until the permanent leaves the battlefield, not copiable. -/
  monstrous : Bool := false
  /-- Renowned designation (CR 702.112b); persists until the permanent leaves the battlefield, not copiable. -/
  renowned : Bool := false
  /-- Value of `X` as this permanent became monstrous via `"monstrosity X"` (CR 701.37c);
  persists until the permanent leaves the battlefield, not copiable. -/
  monstrosityX : Option Nat := none
  /-- `Game.events` index when this permanent became suspected (CR 613.7 / 701.60c). -/
  suspectedEventIdx : Option Nat := none
  /-- Last noted mana type paid for an activation cost (e.g. Jeweled Amulet). -/
  notedManaType : Option ManaType := none
  /-- Card names already chosen on this permanent for CR 707.13 named copy abilities (Garth One-Eye). -/
  chosenCopyNames : Array NamedCopyCard := #[]
  /-- Active regeneration shields on this permanent this turn (CR 701.19a; cleared at cleanup CR 514.2). -/
  regenerationShields : Nat := 0
  /-- CR 717.2b / 717.2d: Current Class level (non-copiable designation; starts at 1 / no level treated as 1). -/
  classLevel : Nat := 1
  /-- CR 702.30a: True when this permanent came under its controller's control since the beginning
  of their last upkeep and has not yet resolved its echo check (not copiable). -/
  echoUnpaid : Bool := false
  /-- `Game.events` index when this Echo permanent entered or came under its current controller's
  control (CR 702.30a; used at upkeep end to preserve `echoUnpaid` for control changes during upkeep). -/
  echoControlEventIdx : Option Nat := none
  /-- CR 702.103: True while cast for its bestow cost and acting as an Aura on stack or battlefield. -/
  bestowed : Bool := false
  /-- CR 702.143a: Turn number on which this card was exiled via Foretell. -/
  foretoldTurn : Option Nat := none
  /-- CR 702.143a: Player who foretold this card (may look at it and cast it on a later turn). -/
  foretoldBy : Option PlayerId := none
  /-- CR 702.185a: Turn number on which this card was exiled via a Warp delayed trigger. -/
  warpedTurn : Option Nat := none
  /-- CR 702.170a / 702.170d: Turn number on which this card became plotted in exile. -/
  plottedTurn : Option Nat := none
  /-- Player chosen as this permanent entered or transformed (CR 614.12 / 701.27, e.g. Shinryu). -/
  chosenPlayer : Option PlayerId := none
  /-- Second player chosen as this permanent entered (CR 614.12, e.g. Sower of Discord). -/
  secondChosenPlayer : Option PlayerId := none
  /-- True when this token was created by resolving an Embalm ability (CR 702.128a; Vizier of Many Faces). -/
  isEmbalmed : Bool := false
  /-- CR 702.95 Soulbond: permanent currently paired with this creature (non-copiable; cleared on leaving). -/
  pairedWith : Option ObjectId := none
  /-- CR 702.95a / 702.95e Soulbond: player who controlled the resolving soulbond ability that formed this pair
  (non-copiable; cleared on unpairing or leaving the battlefield). -/
  pairedController : Option PlayerId := none
  /-- CR 310.9 / 310.12a Battle: player protecting this battle (non-copiable; cleared on leaving). -/
  protector : Option PlayerId := none
  /-- MB2 *Duelists' Convocation International*: 10 random digits `(digit, crossedOut)` tracked on this permanent. -/
  chosenDigits : Array (Nat × Bool) := #[]
  /-- MB2 *Immersturm Battlefield* / Host: Realm permanent currently hosting this creature. -/
  hostedAt : Option ObjectId := none
  /-- MB2 Multicleave (*Cleaver Blow*): bracket indices removed when this spell was cast. -/
  removedCleaveBrackets : Array Nat := #[]
  /-- CR 702.22 Banding: attacking band identifier shared by creatures attacking together in a band. -/
  bandingGroup : Option Nat := none
  /-- CR 709.5c: Left half (door) of a Room permanent is unlocked (non-copiable designation). -/
  leftDoorUnlocked : Bool := false
  /-- CR 709.5c: Right half (door) of a Room permanent is unlocked (non-copiable designation). -/
  rightDoorUnlocked : Bool := false
  /-- `Game.events` index when the left door of this Room most recently became unlocked
  (used for unlock-time static effect ordering per *Porcelain Gallery*'s Gatherer ruling). -/
  leftDoorUnlockedEventIdx : Option Nat := none
  /-- `Game.events` index when the right door of this Room most recently became unlocked
  (used for unlock-time static effect ordering per *Porcelain Gallery*'s Gatherer ruling). -/
  rightDoorUnlockedEventIdx : Option Nat := none
  /-- CR 702.154a Enlist: true when this attacking creature enlisted another creature during
  the current combat (cleared when combat ends). -/
  enlistedThisCombat : Bool := false
  /-- CR 702.167c Craft: exiled cards used to craft this permanent (non-copiable; cleared on leaving). -/
  craftedWith : Array ObjectId := #[]
  /-- Creature types already noted on this permanent (e.g. *Long List of the Ents*). -/
  notedCreatureTypes : Array CardSubtype := #[]
  /-- Timestamp `(tier, key)` when this permanent continuously began having the `world`
  supertype on the battlefield (CR 205.4f / 704.5k; non-copiable per CR 707.2, preserved
  while phased out per CR 702.26d, cleared when losing `world` while phased in, and reset
  on leaving the battlefield per CR 400.7). -/
  worldSupertypeSince : Option (Nat × Nat) := none
  /-- CR 702.138b: True when the spell that became this permanent as it resolved was cast from
  a graveyard with an escape ability (non-copiable per CR 707.2; reset on leaving the
  battlefield per CR 400.7). -/
  escaped : Bool := false
  /-- CR 702.138c / 603.11: True when this permanent entered the battlefield after a linked
  `"[This permanent] escapes with [counters]"` replacement effect was applied (even if that
  replacement effect had no effect; non-copiable per CR 707.2, reset on leaving). -/
  escapeReplacementApplied : Bool := false
deriving Inhabited, BEq

namespace Status

/-- Count of `k` counters on `s` (CR 122.1). -/
@[inline] def counterCount (s : Status) (k : CounterKind) : Nat :=
  s.counters.count k

@[inline] def plusOnePlusOne (s : Status) : Nat := s.counters.count .plusOnePlusOne
@[inline] def minusOneMinusOne (s : Status) : Nat := s.counters.count .minusOneMinusOne
@[inline] def loyaltyCounters (s : Status) : Nat := s.counters.count .loyalty
@[inline] def defenseCounters (s : Status) : Nat := s.counters.count .defense
@[inline] def hope (s : Status) : Nat := s.counters.count .hope
@[inline] def charge (s : Status) : Nat := s.counters.count .charge
@[inline] def stun (s : Status) : Nat := s.counters.count .stun
@[inline] def hone (s : Status) : Nat := s.counters.count .hone
@[inline] def shadow (s : Status) : Nat := s.counters.count .shadow
@[inline] def shield (s : Status) : Nat := s.counters.count .shield
@[inline] def finality (s : Status) : Nat := s.counters.count .finality
@[inline] def plan (s : Status) : Nat := s.counters.count .plan
@[inline] def lore (s : Status) : Nat := s.counters.count .lore
@[inline] def indestructibleCounters (s : Status) : Nat := s.counters.count .indestructible
@[inline] def lifelinkCounters (s : Status) : Nat := s.counters.count .lifelink
@[inline] def influence (s : Status) : Nat := s.counters.count .influence
@[inline] def burden (s : Status) : Nat := s.counters.count .burden
@[inline] def quest (s : Status) : Nat := s.counters.count .quest
@[inline] def invasion (s : Status) : Nat := s.counters.count .invasion
@[inline] def trampleCounters (s : Status) : Nat := s.counters.count .trample
@[inline] def story (s : Status) : Nat := s.counters.count .story
@[inline] def time (s : Status) : Nat := s.counters.count .time
@[inline] def poison (s : Status) : Nat := s.counters.count .poison
@[inline] def peace (s : Status) : Nat := s.counters.count .peace
@[inline] def promotion (s : Status) : Nat := s.counters.count .promotion
@[inline] def acorn (s : Status) : Nat := s.counters.count .acorn
@[inline] def study (s : Status) : Nat := s.counters.count .study
@[inline] def pressure (s : Status) : Nat := s.counters.count .pressure
@[inline] def film (s : Status) : Nat := s.counters.count .film
@[inline] def ingenuity (s : Status) : Nat := s.counters.count .ingenuity
@[inline] def fuse (s : Status) : Nat := s.counters.count .fuse
@[inline] def fade (s : Status) : Nat := s.counters.count .fade
@[inline] def hatchling (s : Status) : Nat := s.counters.count .hatchling
@[inline] def luck (s : Status) : Nat := s.counters.count .luck
@[inline] def blight (s : Status) : Nat := s.counters.count .blight

/-- True when this permanent has a counter (CR 122.1). -/
def hasCounters (s : Status) : Bool :=
  s.counters.any (fun (_, n) => n > 0)

/-- Snapshot of all non-zero counter kinds on `s` as a `CounterBag` (CR 122.1). -/
def toCounterBag (s : Status) : CounterBag :=
  s.counters.canonical

/-- Replace the counter fields of `s` with the counts in `bag` (CR 122.1). -/
def withCounterBag (s : Status) (bag : CounterBag) : Status :=
  { s with counters := bag.canonical }

/-- Whether this permanent is attacking (CR 508.1b / 506.3). -/
@[inline] def attacking (s : Status) : Bool :=
  s.attackingTarget.isSome

/-- Whether this permanent is goaded (CR 701.15b). -/
@[inline] def goaded (s : Status) : Bool :=
  !s.goadedBy.isEmpty

/-- The planeswalker `s` is attacking, if any (CR 506.3 / 508.1b). -/
def attackingPlaneswalker? (s : Status) : Option ObjectId :=
  match s.attackingTarget with
  | some (.planeswalker pw) => some pw
  | _ => none

end Status

end Mtg.Engine
