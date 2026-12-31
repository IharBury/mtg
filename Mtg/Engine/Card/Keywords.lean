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
  /-- Hexproof from each of the permanent's own colors (CR 702.11d, e.g. Tam, Mindful First-Year). -/
  | eachOfItsColors
  /-- Hexproof from each color (CR 702.11d, e.g. Breaker of Creation). -/
  | allColors
  /-- Hexproof from activated and triggered abilities (CR 702.11d, e.g. Volatile Stormdrake). -/
  | activatedOrTriggeredAbilities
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
  /-- Protection from each of your opponents (CR 702.16j, e.g. Figure of Fable). -/
  | opponents
  /-- Protection from colorless or from the color chosen in step `v` (Giver of Runes). -/
  | colorOrColorlessFromStep (v : VarId)
  /-- Protection from the card type chosen in step `v` (Pippin, Guard of the Citadel). -/
  | cardTypeFromStep (v : VarId)
  /-- Protection from each color of `obj` (evaluated via LKI if departed; Éowyn, Fearless Knight). -/
  | eachColorOf (obj : ObjectExpr)
  /-- Protection from spells and from permanents that were cast this turn (CR 702.16, e.g. Emrakul, the World Anew). -/
  | spellsAndPermanentsCastThisTurn
  /-- Wildcard matching any protection ability (used only in `loseKeywords`, e.g. Shay Cormac). -/
  | any
deriving Inhabited, BEq, HasTextChange

/-- Starting-deck requirement for `KeywordAbility.companion` (CR 702.139a). -/
inductive CompanionRequirement where
  /-- Jegantha, the Wellspring: No card in your starting deck has more than one of the same
  mana symbol in its mana cost. -/
  | noDuplicateManaSymbols
  /-- Keruga, the Macrosage: Your starting deck contains only cards with mana value `minMv` or greater and land cards. -/
  | mvAtLeastOrLand (minMv : Nat := 3)
  /-- Yorion, Sky Nomad: Your starting deck contains at least `extra` cards more than the minimum deck size. -/
  | minExtraDeckCards (extra : Nat := 20)
  /-- MB2 Lutri, Pauper Otter: Your starting deck contains no cards with a silver, gold, orange, or purple expansion symbol. -/
  | pauperExpansionSymbols
  /-- Gyruda, Doom of Depths: Your starting deck contains only cards with even mana values (0 is even). -/
  | evenManaValues
  /-- Obosh, the Preypiercer: Your starting deck contains only cards with odd mana values and land cards. -/
  | oddManaValuesOrLand
  /-- Kaheera, the Orphanguard: Each creature card in your starting deck is one of `subtypes`. -/
  | creaturesAreSubtypes (subtypes : Array CardSubtype)
  /-- Lurrus of the Dream-Den: Each permanent card in your starting deck has mana value `maxMv` or less. -/
  | permanentMvAtMost (maxMv : Nat := 2)
  /-- Lutri, the Spellchaser: Each nonland card in your starting deck has a different name. -/
  | nonlandDistinctNames
  /-- Umori, the Collector: Each nonland card in your starting deck shares a card type. -/
  | nonlandShareCardType
  /-- Zirda, the Dawnwaker: Each permanent card in your starting deck has an activated ability. -/
  | permanentsHaveActivatedAbility
deriving DecidableEq, Inhabited, BEq

namespace CompanionRequirement

def oracleText : CompanionRequirement → String
  | .noDuplicateManaSymbols =>
    "No card in your starting deck has more than one of the same mana symbol in its mana cost."
  | .mvAtLeastOrLand n =>
    s!"Your starting deck contains only cards with mana value {n} or greater and land cards."
  | .minExtraDeckCards n =>
    let word := if n == 20 then "twenty" else toString n
    s!"Your starting deck contains at least {word} cards more than the minimum deck size."
  | .pauperExpansionSymbols =>
    "Your starting deck contains no cards with a silver, gold, orange, or purple expansion symbol."
  | .evenManaValues =>
    "Your starting deck contains only cards with even mana values."
  | .oddManaValuesOrLand =>
    "Your starting deck contains only cards with odd mana values and land cards."
  | .creaturesAreSubtypes subs =>
    let names := subs.toList.map CardSubtype.englishName
    let joined :=
      match names.reverse with
      | [] => "Creature"
      | [a] => a
      | [last, first] => s!"{first} or {last}"
      | last :: revInit => s!"{String.intercalate ", " revInit.reverse}, or {last}"
    s!"Each creature card in your starting deck is a {joined} card."
  | .permanentMvAtMost n =>
    s!"Each permanent card in your starting deck has mana value {n} or less."
  | .nonlandDistinctNames =>
    "Each nonland card in your starting deck has a different name."
  | .nonlandShareCardType =>
    "Each nonland card in your starting deck shares a card type."
  | .permanentsHaveActivatedAbility =>
    "Each permanent card in your starting deck has an activated ability."

/-- Check whether a single card's printed mana cost satisfies `req` (CR 702.139a). -/
def cardSatisfies (req : CompanionRequirement) (manaCost : ManaCost) (isLand : Bool := false) : Bool :=
  match req with
  | .noDuplicateManaSymbols =>
    -- Compare exact mana symbols (e.g. `{X}{X}{R}` or `{R/G}{R/G}` fails; `{2}{R}{G}` passes).
    let syms := manaCost.symbols
    Id.run do
      for i in [0:syms.size] do
        if let some si := syms[i]? then
          for j in [i + 1:syms.size] do
            if syms[j]? == some si then
              return false
      return true
  | .mvAtLeastOrLand minMv => isLand || manaCost.manaValue >= minMv
  | .evenManaValues => manaCost.manaValue % 2 == 0
  | .oddManaValuesOrLand => isLand || manaCost.manaValue % 2 == 1
  | .permanentMvAtMost maxMv => manaCost.manaValue <= maxMv
  | .minExtraDeckCards _ | .pauperExpansionSymbols
  | .creaturesAreSubtypes _ | .nonlandDistinctNames
  | .nonlandShareCardType | .permanentsHaveActivatedAbility => true

end CompanionRequirement

/-- Parameterized MB2 playtest keyword abilities, nested under
`KeywordAbility.playtest` so `KeywordAbility` stays well within the `< 100`
constructor budget. -/
inductive PlaytestParamKeyword where
  | equipmentSwap (cost : CostSpec)
  | shackle (cost : CostSpec)
  | libraryNinjutsu (cost : CostSpec)
  | multicleave (cost : CostSpec)
  | spliceInstantOrSorcery (cost : CostSpec)
  | assistKicker (cost : CostSpec)
  | flashforward (cost : CostSpec)
  | host (cost : CostSpec)
  | teach (cost : CostSpec)
  | spaceship (n : Nat)
  | negamorph (cost : CostSpec)
  | landCasualty (power : Nat)
deriving Inhabited, BEq, HasTextChange

namespace PlaytestParamKeyword

def tag : PlaytestParamKeyword → PlaytestParamKeywordTag
  | .equipmentSwap _ => .equipmentSwap
  | .shackle _ => .shackle
  | .libraryNinjutsu _ => .libraryNinjutsu
  | .multicleave _ => .multicleave
  | .spliceInstantOrSorcery _ => .spliceInstantOrSorcery
  | .assistKicker _ => .assistKicker
  | .flashforward _ => .flashforward
  | .host _ => .host
  | .teach _ => .teach
  | .spaceship _ => .spaceship
  | .negamorph _ => .negamorph
  | .landCasualty _ => .landCasualty

def displayOffset : PlaytestParamKeyword → Nat
  | .equipmentSwap _ => 0
  | .shackle _ => 1
  | .libraryNinjutsu _ => 2
  | .multicleave _ => 3
  | .spliceInstantOrSorcery _ => 4
  | .assistKicker _ => 5
  | .flashforward _ => 6
  | .host _ => 7
  | .teach _ => 8
  | .spaceship _ => 9
  | .negamorph _ => 10
  | .landCasualty _ => 11

end PlaytestParamKeyword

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
  /-- Kicker `[cost]` (CR 702.33). When `xCantBeZero := true` (e.g. Thieving Skydiver),
  `X` in the kicker cost can't be 0. -/
  | kicker (cost : CostSpec) (xCantBeZero : Bool := false)
  /-- Gift `[kind]` (CR 702.174). -/
  | gift (kind : GiftKind)
  /-- Flashback `[cost]` (CR 702.34). -/
  | flashback (cost : CostSpec)
  /-- Morph `[cost]` (CR 702.37; face-down cast is `{3}`, turn-face-up special action is `cost`). -/
  | morph (cost : CostSpec)
  /-- Megamorph `[cost]` (CR 702.37b; face-down cast is `{3}`, turning face up for `cost` puts a `+1/+1` counter on it). -/
  | megamorph (cost : CostSpec)
  /-- Disguise `[cost]` (CR 702.168a; face-down cast is `{3}` as a 2/2 creature with ward `{2}`, turn-face-up special action is `cost`). -/
  | disguise (cost : CostSpec)
  /-- Impending `counters`—`[cost]` (CR 702.176). -/
  | impending (counters : Nat) (cost : CostSpec)
  /-- Sneak `[cost]` (CR 702.190). -/
  | sneak (cost : CostSpec)
  /-- Crew `power` (CR 702.122). When `onceEachTurn := true` (e.g. Luxurious Locomotive),
  the crew activated ability can be activated only once each turn. -/
  | crew (power : Nat) (onceEachTurn : Bool := false)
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
  /-- Living weapon (CR 702.92): when this Equipment enters, create a 0/0 black Phyrexian Germ
  creature token, then attach this Equipment to it. -/
  | livingWeapon
  /-- Assist (CR 702.132): another player may pay some or all of the generic mana in this spell's cost. -/
  | assist
  /-- Demonstrate (CR 702.144): when you cast this spell, you may copy it; if you do, choose an
  opponent to also copy it. -/
  | demonstrate
  /-- Start your engines! (CR 702.179): if you have no speed, it starts at 1 as a state-based action. -/
  | startYourEngines
  /-- Evoke `[cost]` (CR 702.74): alternative casting cost; when this enters, if evoke cost was paid, sacrifice it. -/
  | evoke (cost : CostSpec)
  /-- Escape `[cost]` (CR 702.138): cast this card from your graveyard by paying `[cost]`. -/
  | escape (cost : CostSpec)
  /-- Champion `[filter]` (CR 702.72): ETB sacrifice unless exile another `[filter]` you control; LTB return it. -/
  | champion (filter : ObjectPred)
  /-- Overload `[cost]` (CR 702.96): alternative cost replacing "target" with "each". -/
  | overload (cost : CostSpec)
  /-- Web-slinging `[cost]` (CR 702.188): alternative cost paying `[cost]` and returning a tapped creature you control to its owner's hand. -/
  | webSlinging (cost : CostSpec)
  /-- Mayhem `[cost]` (CR 702.187): alternative cost to cast this card from your graveyard if you discarded it this turn. -/
  | mayhem (cost : CostSpec)
  /-- Unearth `[cost]` (CR 702.84): return this card from your graveyard to the battlefield as a sorcery; it gains haste; exile at next end step or if it would leave. -/
  | unearth (cost : CostSpec)
  /-- Miracle `[cost]` (CR 702.94): when you draw this card if it's the first card you drew this turn, you may reveal and cast it for `[cost]`. -/
  | miracle (cost : CostSpec)
  /-- Escalate `[cost]` (CR 702.120): pay `[cost]` for each mode chosen beyond the first. -/
  | escalate (cost : CostSpec)
  /-- Entwine `[cost]` (CR 702.42): choose all modes if you pay `[cost]` as an additional cost. -/
  | entwine (cost : CostSpec)
  /-- Buyback `[cost]` (CR 702.27): optional additional `[cost]` to return this spell to its owner's hand instead of graveyard as it resolves. -/
  | buyback (cost : CostSpec)
  /-- Echo `[cost]` (CR 702.30): at the beginning of your upkeep, if this came under your control since the beginning of your last upkeep, sacrifice it unless you pay `[cost]`. -/
  | echo (cost : CostSpec)
  /-- Encore `[cost]` (CR 702.141): exile this card from your graveyard as a sorcery for `[cost]` to create attacking token copies for each opponent. -/
  | encore (cost : CostSpec)
  /-- Bestow `[cost]` (CR 702.103): cast for `[cost]` as an Aura spell with enchant creature; becomes a creature again if unattached or target illegal on resolution. -/
  | bestow (cost : CostSpec)
  /-- Partner—`[label]` (CR 702.124i, e.g. `Partner—Character select`): you can have two commanders if both have the same Partner—`[label]` ability. -/
  | partnerLabel (label : String)
  /-- Partner with `[name]` (CR 702.124j): two-commander pairing with `[name]` plus ETB search trigger. -/
  | partnerWith (partnerName : String)
  /-- Foretell `[cost]` (CR 702.143): during your turn, pay `{2}` and exile this card from your hand
  face down as a special action; cast it on a later turn for `[cost]`. -/
  | foretell (cost : CostSpec)
  /-- Companion — `[requirement]` (CR 702.139): if your starting deck meets `[requirement]`, you may
  reveal this card from outside the game and pay `{3}` as a sorcery special action to put it into your hand. -/
  | companion (req : CompanionRequirement)
  /-- Cumulative upkeep `[cost]` (CR 702.24): at the beginning of your upkeep, if this permanent is
  on the battlefield, put an age counter on it, then you may pay `[cost]` for each age counter on it;
  if you don't, sacrifice it. -/
  | cumulativeUpkeep (cost : CostSpec)
  /-- Outlast `[cost]` (CR 702.107a): `[Cost], {T}: Put a +1/+1 counter on this creature. Activate
  only as a sorcery.` -/
  | outlast (cost : CostSpec)
  /-- Warp `[cost]` (CR 702.185a): alternative casting cost from hand; if paid, exile the
  permanent at the beginning of the next end step and its owner may cast it from exile on a later turn. -/
  | warp (cost : CostSpec)
  /-- Ninjutsu `[cost]` (CR 702.49a): activated ability from hand returning an unblocked
  attacking creature you control to its owner's hand to put this card onto the battlefield
  tapped and attacking the same defender. -/
  | ninjutsu (cost : CostSpec)
  /-- Commander ninjutsu `[cost]` (CR 702.49d): variant of ninjutsu that also functions while
  the card with commander ninjutsu is in the command zone. -/
  | commanderNinjutsu (cost : CostSpec)
  /-- Blitz `[cost]` (CR 702.152a): alternative casting cost; if paid, permanent gains haste
  and "When this permanent is put into a graveyard from the battlefield, draw a card.", and is
  sacrificed at the beginning of the next end step. -/
  | blitz (cost : CostSpec)
  /-- Dash `[cost]` (CR 702.109a): alternative casting cost; if paid, permanent has haste
  and is returned to its owner's hand at the beginning of the next end step. -/
  | dash (cost : CostSpec)
  /-- Spectacle `[cost]` (CR 702.137a): stack static alternative casting cost payable if an
  opponent lost life this turn. -/
  | spectacle (cost : CostSpec)
  /-- Freerunning `[cost]` (CR 702.173a): stack static alternative casting cost payable if a
  player was dealt combat damage this turn by a creature that, at the time it dealt that damage,
  was an Assassin creature or a commander under your control. -/
  | freerunning (cost : CostSpec)
  /-- Surge `[cost]` (CR 702.117a): stack static alternative casting cost payable if you or one of
  your teammates has cast another spell this turn. -/
  | surge (cost : CostSpec)
  /-- Prowl `[cost]` (CR 702.76a): stack static alternative casting cost payable if a player was
  dealt combat damage this turn by a source that, at the time it dealt that damage, was under your
  control and had any of this spell's creature types. -/
  | prowl (cost : CostSpec)
  /-- Reinforce `count?`—`[cost]` (CR 702.77a–b; `some n` = `Reinforce N—[cost]`, `none` = `Reinforce X—[cost]`,
  e.g. Swell of Courage): `"[Cost], Discard this card: Put N/X +1/+1 counters on target creature."`
  Functions only while the card is in a player's hand, while continuing to exist as an activated ability
  in all other zones. -/
  | reinforce (count? : Option Nat) (cost : CostSpec)
  /-- Transfigure `[cost]` (CR 702.71a): `"[Cost], Sacrifice this permanent: Search your library
  for a creature card with the same mana value as this permanent and put it onto the battlefield.
  Then shuffle. Activate only as a sorcery."` -/
  | transfigure (cost : CostSpec)
  /-- Transmute `[cost]` (CR 702.53a–b): `"[Cost], Discard this card: Search your library for a
  card with the same mana value as the discarded card, reveal that card, and put it into your
  hand. Then shuffle your library. Activate only as a sorcery."`
  Functions only while the card is in a player's hand, while continuing to exist as an activated
  ability in all other zones. -/
  | transmute (cost : CostSpec)
  /-- Harmonize `[cost]` (CR 702.180a): cast this card from your graveyard by paying `[cost]` and
  tapping up to one untapped creature you control to reduce its generic mana cost by that creature's
  power; exile it if it would leave the stack. -/
  | harmonize (cost : CostSpec)
  /-- Eternalize `[cost]` (CR 702.129a): `[Cost], Exile this card from your graveyard: Create a
  token that's a copy of this card, except it's black, it's 4/4, it has no mana cost, and it's a
  Zombie in addition to its other types. Activate only as a sorcery.` -/
  | eternalize (cost : CostSpec)
  /-- Embalm `[cost]` (CR 702.128a): `[Cost], Exile this card from your graveyard: Create a
  token that's a copy of this card, except it's white, it has no mana cost, and it's a
  Zombie in addition to its other types. Activate only as a sorcery.` -/
  | embalm (cost : CostSpec)
  /-- Madness `[cost]` (CR 702.35a): If you discard this card, discard it into exile. When you do,
  cast it for `[cost]` or put it into your graveyard. -/
  | madness (cost : CostSpec)
  /-- Emerge `[cost]` (CR 702.119a, `fromQuality? = none`: sacrifice a creature) or
  `Emerge from [quality] [cost]` (CR 702.119b, `fromQuality? = some quality`: sacrifice a
  `[quality]` permanent), reducing generic mana by the sacrificed permanent's mana value. -/
  | emerge (cost : CostSpec) (fromQuality? : Option ObjectPred := none)
  /-- `[Quality] offering` (CR 702.48a): You may cast this card any time you could cast an instant
  by sacrificing a `[quality]` permanent and paying the difference in mana costs between this and
  the sacrificed permanent (mana cost includes color). -/
  | offering (quality : ObjectPred)
  /-- Disturb `[cost]` (CR 702.146a): You may cast this card transformed from your graveyard by
  paying `[cost]` rather than its mana cost. -/
  | disturb (cost : CostSpec)
  /-- More Than Meets the Eye `[cost]` (CR 702.162a): You may cast this card converted by paying
  `[cost]` rather than its mana cost. Functions in any zone from which the spell can be cast. -/
  | moreThanMeetsTheEye (cost : CostSpec)
  /-- Splice onto `[subtype]` `[cost]` (CR 702.47a): As you cast a `[subtype]` spell, you may
  reveal this card from your hand and pay `[cost]`; if you do, add this card's effects to that spell. -/
  | splice (subtype : CardSubtype) (cost : CostSpec)
  /-- Level up `[cost]` (CR 702.87a): `[Cost]: Put a level counter on this permanent. Activate only as a sorcery.` -/
  | levelUp (cost : CostSpec)
  /-- Scavenge `[cost]` (CR 702.97a): `"[Cost], Exile this card from your graveyard: Put a number
  of +1/+1 counters equal to the power of the card you exiled on target creature. Activate only
  as a sorcery."` Functions only while the card is in a graveyard. -/
  | scavenge (cost : CostSpec)
  /-- Offspring `[cost]` (CR 702.175a–b): `"You may pay an additional [cost] as you cast this spell"`
  and `"When this permanent enters, if its offspring cost was paid, create a token that's a copy of
  it, except it's 1/1."` Multiple instances are paid and trigger independently. -/
  | offspring (cost : CostSpec)
  /-- Reconfigure `[cost]` (CR 702.151a–b): two sorcery activated abilities to attach to another
  target creature you control or unattach while attached; while attached, this Equipment isn't a
  creature (Layer 4). -/
  | reconfigure (cost : CostSpec)
  /-- Prototype `[manaCost] — P/T` (CR 702.160 / 719): may cast this spell with alternative
  printed mana cost (and derived color/MV) and base P/T as its copiable values on the stack
  and battlefield, while retaining its name, types, subtypes, and abilities. -/
  | prototype (manaCost : ManaCost) (power toughness : Int)
  /-- Plot `[cost]` (CR 702.170 / 116.2k): pay `[cost]` and exile this card face up from your
  hand as a sorcery special action; cast it as a sorcery on a later turn without paying its mana cost. -/
  | plot (cost : CostSpec)
  /-- Cleave `[cost]` (CR 702.148a): alternative casting cost; if paid, remove all words in square
  brackets from the spell's rules text while it's on the stack. -/
  | cleave (cost : CostSpec)
  /-- Recover `[cost]` (CR 702.59a): triggered ability that functions only while this card is in
  your graveyard — `"When a creature is put into your graveyard from the battlefield, you may pay
  [cost]. If you do, return this card from your graveyard to your hand. Otherwise, exile this card."` -/
  | recover (cost : CostSpec)
  /-- Fortify `[cost]` (CR 702.67a): `"[Cost]: Attach this Fortification to target land you control.
  Activate only as a sorcery."` -/
  | fortify (cost : CostSpec)
  /-- Aura swap `[cost]` (CR 702.65a–b): `"[Cost]: You may exchange this permanent with an Aura card
  in your hand."` If either half of the exchange can't be completed, the ability has no effect. -/
  | auraSwap (cost : CostSpec)
  /-- Mutate `[cost]` (CR 702.140a): alternative casting cost targeting a non-Human creature you own;
  on resolution, merges over or under that permanent (CR 731). -/
  | mutate (cost : CostSpec)
  /-- Craft with `[materials]` `[cost]` (CR 702.167a): `"[Cost], Exile this permanent, Exile
  [materials] from among permanents you control and/or cards in your graveyard: Return this card
  to the battlefield transformed under its owner's control. Activate only as a sorcery."`
  When `graveyardOnly := true` (CR 702.167b, e.g. `"Craft with four or more red cards"`),
  materials may only be exiled from your graveyard. -/
  | craft (materials : ObjectPred) (count : CostCountSpec) (cost : CostSpec)
      (graveyardOnly : Bool := false)
  /-- Parameterized MB2 playtest keyword ability (`PlaytestParamKeyword`). -/
  | playtest (kw : PlaytestParamKeyword)
  /-- `Nat`-counted CR 702 keywords (`hideaway`, `saddle`, `vanishing`, `dredge`, `firebending`,
  `devour`, `devourLand`, `casualty`, `annihilator`, `backup`, `graft`, `modular`, `afterlife`,
  `bushido`, `poisonous`, `frenzy`, `afflict`, `rampage`, `soulshift`, `fading`, `fabricate`,
  `bloodthirst`, `absorb`, `renown`, `mobilize`). -/
  | counted (kind : CountedKeyword) (count : Nat)
  /-- Firebending `X`, where `X` is `amount` (CR 702.189a, e.g. Fire Lord Zuko, Firebending Student, Sun Warriors). -/
  | firebendingX (amount : ValueExpr)
  /-- Mobilize `X`, where `X` is `amount` (CR 702.181a, e.g. Avenger of the Fallen). -/
  | mobilizeX (amount : ValueExpr)
  /-- Annihilator `X`, where `X` is `amount` (CR 702.86a, e.g. Ulamog, the Defiler). -/
  | annihilatorX (amount : ValueExpr)
deriving Inhabited, BEq, HasTextChange

/-- One parsed or granted Emerge alternative-cost option: `Emerge [cost]`
(`fromQuality? = none`, CR 702.119a: sacrifice a creature) or
`Emerge from [quality] [cost]` (`fromQuality? = some quality`, CR 702.119b:
sacrifice a `[quality]` permanent). -/
structure EmergeOption where
  cost : CostSpec
  fromQuality? : Option ObjectPred := none
deriving Inhabited, BEq, HasTextChange

namespace EmergeOption

/-- Permanent quality required for the sacrificed permanent (CR 702.119a–b). -/
def sacrificePred (opt : EmergeOption) : ObjectPred :=
  opt.fromQuality?.getD (.hasType .creature)

/-- Convert back to the corresponding `KeywordAbility.emerge`. -/
def toKeywordAbility (opt : EmergeOption) : KeywordAbility :=
  .emerge opt.cost opt.fromQuality?

end EmergeOption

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

/-- Wildcard matching any landwalk ability (used only in `loseKeywords`, e.g. Hammerheim). -/
def allLandwalk : KeywordAbility :=
  .landwalk .anyObject

/-- True when multiple instances of `kw` are cumulative and must retain
multiplicity (CR 113.2c; 702.21b / 702.23c / 702.25b / 702.33c / 702.39b / 702.41b / 702.44d / 702.45b / 702.46b / 702.54c / 702.55a / 702.56b /
702.63c / 702.64c / 702.68b / 702.70b / 702.75a / 702.83b / 702.85 / 702.91b / 702.92a / 702.101b / 702.105b /
702.108b / 702.115b / 702.116b / 702.121b / 702.123b / 702.125c / 702.130b / 702.135b / 702.144a /
702.157b / 702.163a / 702.164b / 702.182a). -/
def isCumulative : KeywordAbility → Bool
  | .simple s => s.isCumulative
  | .counted k _ => k.isCumulative
  | .firebendingX _ | .mobilizeX _ | .annihilatorX _ => true
  | .ward _ | .toxic _ | .affinity _ | .squad _ | .multikicker _ | .replicate _ | .offspring _
  | .livingWeapon | .demonstrate | .echo _ | .cumulativeUpkeep _ | .entwine _ | .escalate _ | .buyback _ | .recover _ => true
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
    else if low == "vanishing" then some (.counted .vanishing 0)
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
  | .simple s, .param pt =>
    match s with
    | .mechanic .bloodthirstX => pt == .counted .bloodthirst
    | _ => false
  | .hexproof _, .param .hexproof => true
  | .ward _, .param .ward => true
  | .protection _, .param .protection => true
  | .landwalk _, .param (.landwalk none) => true
  | .landwalk pred, .param (.landwalk (some sub)) =>
    match pred with
    | .hasSubtype (.literal s) => s == sub
    | .all ps => ps.contains (.hasSubtype (.literal sub))
    | _ => false
  | .toxic _, .param .toxic => true
  | .affinity _, .param .affinity => true
  | .equip _ _, .param .equip => true
  | .cycling _ _, .param .cycling => true
  | .kicker _ _, .param .kicker => true
  | .gift _, .param .gift => true
  | .flashback _, .param .flashback => true
  | .morph _, .param .morph => true
  | .megamorph _, .param .megamorph => true
  | .disguise _, .param .disguise => true
  | .impending _ _, .param .impending => true
  | .sneak _, .param .sneak => true
  | .crew _ _, .param .crew => true
  | .teamwork _, .param .teamwork => true
  | .beamMeUp _, .param .beamMeUp => true
  | .squad _, .param .squad => true
  | .multikicker _, .param .multikicker => true
  | .suspend _ _, .param .suspend => true
  | .replicate _, .param .replicate => true
  | .livingWeapon, .param .livingWeapon => true
  | .assist, .param .assist => true
  | .demonstrate, .param .demonstrate => true
  | .startYourEngines, .param .startYourEngines => true
  | .evoke _, .param .evoke => true
  | .escape _, .param .escape => true
  | .champion _, .param .champion => true
  | .overload _, .param .overload => true
  | .webSlinging _, .param .webSlinging => true
  | .mayhem _, .param .mayhem => true
  | .unearth _, .param .unearth => true
  | .miracle _, .param .miracle => true
  | .escalate _, .param .escalate => true
  | .entwine _, .param .entwine => true
  | .buyback _, .param .buyback => true
  | .echo _, .param .echo => true
  | .encore _, .param .encore => true
  | .bestow _, .param .bestow => true
  | .partnerLabel _, .param .partnerLabel => true
  | .partnerWith _, .param .partnerWith => true
  | .foretell _, .param .foretell => true
  | .companion _, .param .companion => true
  | .cumulativeUpkeep _, .param .cumulativeUpkeep => true
  | .outlast _, .param .outlast => true
  | .warp _, .param .warp => true
  | .ninjutsu _, .param .ninjutsu => true
  | .commanderNinjutsu _, .param .commanderNinjutsu => true
  | .blitz _, .param .blitz => true
  | .dash _, .param .dash => true
  | .spectacle _, .param .spectacle => true
  | .reinforce _ _, .param .reinforce => true
  | .transfigure _, .param .transfigure => true
  | .transmute _, .param .transmute => true
  | .harmonize _, .param .harmonize => true
  | .eternalize _, .param .eternalize => true
  | .embalm _, .param .embalm => true
  | .madness _, .param .madness => true
  | .emerge _ _, .param .emerge => true
  | .offering _, .param .offering => true
  | .disturb _, .param .disturb => true
  | .moreThanMeetsTheEye _, .param .moreThanMeetsTheEye => true
  | .splice _ _, .param .splice => true
  | .freerunning _, .param .freerunning => true
  | .surge _, .param .surge => true
  | .prowl _, .param .prowl => true
  | .levelUp _, .param .levelUp => true
  | .scavenge _, .param .scavenge => true
  | .offspring _, .param .offspring => true
  | .reconfigure _, .param .reconfigure => true
  | .prototype _ _ _, .param .prototype => true
  | .plot _, .param .plot => true
  | .cleave _, .param .cleave => true
  | .recover _, .param .recover => true
  | .fortify _, .param .fortify => true
  | .auraSwap _, .param .auraSwap => true
  | .mutate _, .param .mutate => true
  | .craft _ _ _ _, .param .craft => true
  | .playtest kw, .param (.playtest t) => kw.tag == t
  | .counted k _, .param (.counted t) => k == t
  | .firebendingX _, .param (.counted .firebending) => true
  | .mobilizeX _, .param (.counted .mobilize) => true
  | .annihilatorX _, .param (.counted .annihilator) => true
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
  | .simple (.mechanic m) =>
    if m.displayOffset < 45 then 35 + m.displayOffset else 140 + m.displayOffset
  | .simple (.playtest p) => 200 + p.displayOffset
  | .ward _ => 80
  | .protection _ => 81
  | .toxic _ => 82
  | .affinity _ => 83
  | .equip _ _ => 84
  | .cycling _ _ => 85
  | .kicker _ _ => 86
  | .gift _ => 87
  | .flashback _ => 88
  | .morph _ => 89
  | .megamorph _ => 173
  | .disguise _ => 176
  | .impending _ _ => 90
  | .sneak _ => 91
  | .crew _ _ => 92
  | .teamwork _ => 93
  | .beamMeUp _ => 94
  | .squad _ => 95
  | .multikicker _ => 96
  | .suspend _ _ => 97
  | .replicate _ => 98
  | .livingWeapon => 99
  | .assist => 100
  | .demonstrate => 101
  | .startYourEngines => 102
  | .evoke _ => 103
  | .escape _ => 104
  | .champion _ => 105
  | .overload _ => 106
  | .webSlinging _ => 107
  | .mayhem _ => 108
  | .unearth _ => 109
  | .miracle _ => 110
  | .escalate _ => 111
  | .entwine _ => 112
  | .echo _ => 113
  | .encore _ => 114
  | .bestow _ => 115
  | .partnerLabel _ => 116
  | .partnerWith _ => 117
  | .counted k _ => 118 + k.displayOffset
  | .firebendingX _ => 118 + CountedKeyword.firebending.displayOffset
  | .mobilizeX _ => 118 + CountedKeyword.mobilize.displayOffset
  | .annihilatorX _ => 118 + CountedKeyword.annihilator.displayOffset
  | .foretell _ => 150
  | .companion _ => 151
  | .cumulativeUpkeep _ => 152
  | .outlast _ => 153
  | .warp _ => 154
  | .ninjutsu _ => 155
  | .blitz _ => 156
  | .reinforce _ _ => 157
  | .commanderNinjutsu _ => 158
  | .dash _ => 159
  | .spectacle _ => 160
  | .transfigure _ => 161
  | .transmute _ => 162
  | .harmonize _ => 163
  | .eternalize _ => 164
  | .embalm _ => 165
  | .madness _ => 166
  | .emerge _ _ => 167
  | .disturb _ => 168
  | .splice _ _ => 169
  | .freerunning _ => 170
  | .levelUp _ => 171
  | .scavenge _ => 172
  | .surge _ => 173
  | .offspring _ => 174
  | .prowl _ => 175
  | .buyback _ => 176
  | .reconfigure _ => 177
  | .prototype _ _ _ => 178
  | .plot _ => 179
  | .cleave _ => 180
  | .recover _ => 181
  | .fortify _ => 182
  | .mutate _ => 183
  | .craft _ _ _ _ => 184
  | .auraSwap _ => 185
  | .offering _ => 186
  | .moreThanMeetsTheEye _ => 187
  | .playtest p => 250 + p.displayOffset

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
@[inline] def hasRebound (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .rebound)
@[inline] def hasDelve (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .delve)
@[inline] def hasStorm (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .storm)
@[inline] def hasInfect (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .infect)
@[inline] def hasSkulk (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .skulk)
@[inline] def hasDevoid (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .devoid)
@[inline] def hasGravestorm (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .gravestorm)
@[inline] def hasRetrace (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .retrace)
@[inline] def hasIntimidate (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .intimidate)
@[inline] def hasHorsemanship (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .horsemanship)
@[inline] def hasIngest (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .ingest)
@[inline] def hasMentor (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .mentor)
@[inline] def hasJobSelect (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .jobSelect)
@[inline] def hasForMirrodin (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .forMirrodin)
@[inline] def hasDethrone (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .dethrone)
@[inline] def hasFlanking (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .flanking)
@[inline] def hasTraining (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .training)
@[inline] def hasLivingMetal (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .livingMetal)
@[inline] def hasUndaunted (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .undaunted)
@[inline] def undauntedCount (ks : Array KeywordAbility) : Nat := countSimple ks (.mechanic .undaunted)
@[inline] def hasBloodthirstX (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .bloodthirstX)

/-- True when `kw` is `Unleash` (CR 702.98a). -/
@[inline] def isUnleash : KeywordAbility → Bool
  | .simple (.mechanic .unleash) => true
  | _ => false

/-- True when `ks` contains any `Unleash` keyword ability (CR 702.98a). -/
@[inline] def hasUnleash (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .unleash)
@[inline] def hasAftermath (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .aftermath)
@[inline] def hasSoulbond (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .soulbond)
@[inline] def hasExploit (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .exploit)
@[inline] def hasUmbraArmor (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .umbraArmor)
@[inline] def hasReadAhead (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .readAhead)
@[inline] def hasJumpStart (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .jumpStart)
@[inline] def hasProvoke (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .provoke)
@[inline] def provokeCount (ks : Array KeywordAbility) : Nat := countSimple ks (.mechanic .provoke)
@[inline] def hasHaunt (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .haunt)
@[inline] def hauntCount (ks : Array KeywordAbility) : Nat := countSimple ks (.mechanic .haunt)
@[inline] def hasPhasing (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .phasing)

/-- All madness `CostSpec`s in `ks` (CR 702.35a). -/
def madnessCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .madness c => some c | _ => none

/-- True when `ks` contains any Madness keyword ability (CR 702.35a). -/
def hasMadness (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .madness _ => true | _ => false

/-- True when `ks` contains any Reconfigure keyword ability (CR 702.151). -/
def hasReconfigure (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .reconfigure _ => true | _ => false

/-- All emerge `(cost, fromQuality?)` options in `ks` (CR 702.119a–b). -/
def emergeOptions (ks : Array KeywordAbility) : Array EmergeOption :=
  ks.filterMap fun | .emerge c q? => some { cost := c, fromQuality? := q? } | _ => none

/-- All emerge `CostSpec`s in `ks` (CR 702.119a–b). -/
def emergeCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .emerge c _ => some c | _ => none

/-- True when `ks` contains any Emerge keyword ability (CR 702.119a–b). -/
def hasEmerge (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .emerge _ _ => true | _ => false

/-- All `[Quality] offering` predicates in `ks` (CR 702.48a). -/
def offeringQualities (ks : Array KeywordAbility) : Array ObjectPred :=
  ks.filterMap fun | .offering q => some q | _ => none

/-- True when `ks` contains any Offering keyword ability (CR 702.48a). -/
def hasOffering (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .offering _ => true | _ => false

/-- All disturb `CostSpec`s in `ks` (CR 702.146a). -/
def disturbCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .disturb c => some c | _ => none

/-- True when `ks` contains any Disturb keyword ability (CR 702.146a). -/
def hasDisturb (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .disturb _ => true | _ => false

/-- All More Than Meets the Eye `CostSpec`s in `ks` (CR 702.162a). -/
def moreThanMeetsTheEyeCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .moreThanMeetsTheEye c => some c | _ => none

/-- True when `ks` contains any More Than Meets the Eye keyword ability (CR 702.162a). -/
def hasMoreThanMeetsTheEye (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .moreThanMeetsTheEye _ => true | _ => false

/-- All splice `(subtype, cost)` entries in `ks` (CR 702.47a). -/
def spliceAbilities (ks : Array KeywordAbility) : Array (CardSubtype × CostSpec) :=
  ks.filterMap fun | .splice sub c => some (sub, c) | _ => none

/-- True when `ks` contains any Splice keyword ability (CR 702.47a). -/
def hasSplice (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .splice _ _ => true | _ => false

/-- Total `Unleash` instances in `ks` (CR 113.2c / 702.98a: each instance offers an independent
optional +1/+1 counter ETB replacement). -/
@[inline] def unleashCount (ks : Array KeywordAbility) : Nat :=
  countSimple ks (.mechanic .unleash)

/-- True when `kw` is `Ravenous` (CR 702.156a). -/
@[inline] def isRavenous : KeywordAbility → Bool
  | .simple (.mechanic .ravenous) => true
  | _ => false

/-- True when `ks` contains any `Ravenous` keyword ability (CR 702.156a). -/
@[inline] def hasRavenous (ks : Array KeywordAbility) : Bool := hasSimple ks (.mechanic .ravenous)

/-- Total `Ravenous` instances in `ks` (CR 113.2c / 702.156a: each instance causes the permanent
to enter with `X` `+1/+1` counters and triggers independently to draw a card if `X ≥ 5`). -/
@[inline] def ravenousCount (ks : Array KeywordAbility) : Nat :=
  countSimple ks (.mechanic .ravenous)

/-- True when `kw` is a Bloodthirst keyword (`Bloodthirst N` or `Bloodthirst X`, CR 702.54a–b). -/
@[inline] def isBloodthirst : KeywordAbility → Bool
  | .counted .bloodthirst _ | .simple (.mechanic .bloodthirstX) => true
  | _ => false

/-- True when `kw` is an Offspring keyword (`Offspring [cost]`, CR 702.175a). -/
@[inline] def isOffspring : KeywordAbility → Bool
  | .offspring _ => true
  | _ => false

/-- True when `kw` is an Amplify keyword (`Amplify N`, CR 702.38a). -/
@[inline] def isAmplify : KeywordAbility → Bool
  | .counted .amplify _ => true
  | _ => false

/-- True when `kw` is an ETB keyword whose stack-spell grants must transfer across the
CR 400.7a–b stack-to-battlefield boundary (`Amplify N` CR 702.38a, `Bloodthirst N/X` CR 702.54a–b,
`Unleash` CR 702.98a, `Ravenous` CR 702.156a, `Offspring` CR 702.175a). -/
@[inline] def isStackTransferableEtbKeyword (kw : KeywordAbility) : Bool :=
  isBloodthirst kw || isUnleash kw || isRavenous kw || isOffspring kw || isAmplify kw

/-- True when `ks` contains any `Amplify N` keyword ability (CR 702.38a). -/
@[inline] def hasAmplify (ks : Array KeywordAbility) : Bool := ks.any isAmplify

/-- Individual amplify values for each `.counted .amplify n` instance in `ks` (CR 702.38a–b). -/
def amplifyValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .amplify n => some n | _ => none

/-- True when `ks` contains any Bloodthirst keyword (`Bloodthirst N` or `Bloodthirst X`, CR 702.54a–b). -/
@[inline] def hasBloodthirst (ks : Array KeywordAbility) : Bool := ks.any isBloodthirst

/-- Individual bloodthirst values for each `.counted .bloodthirst n` instance in `ks` (CR 702.54a,c). -/
def bloodthirstValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .bloodthirst n => some n | _ => none

/-- Total `Bloodthirst X` instances in `ks` (CR 702.54b–c). -/
@[inline] def bloodthirstXCount (ks : Array KeywordAbility) : Nat :=
  countSimple ks (.mechanic .bloodthirstX)

/-- True when `ks` contains any `Absorb N` keyword ability (CR 702.64a). -/
@[inline] def hasAbsorb (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .counted .absorb _ => true | _ => false

/-- Individual absorb values for each `.counted .absorb n` instance in `ks` (CR 702.64a,c). -/
def absorbValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .absorb n => some n | _ => none

/-- True when `ks` contains any `Renown N` keyword ability (CR 702.112a). -/
@[inline] def hasRenown (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .counted .renown _ => true | _ => false

/-- Individual renown values for each `.counted .renown n` instance in `ks` (CR 702.112a,c). -/
def renownValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .renown n => some n | _ => none

/-- Individual devour factors for each `.counted .devour n` instance in `ks` (CR 113.2c / 702.82a–b). -/
def devourValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .devour n => if n > 0 then some n else none | _ => none

/-- Individual devour land factors for each `.counted .devourLand n` instance in `ks` (CR 113.2c / 702.82c). -/
def devourLandValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .devourLand n => if n > 0 then some n else none | _ => none

/-- Individual devour Food factors for each `.counted .devourFood n` instance in `ks` (CR 113.2c / 702.82c). -/
def devourFoodValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .devourFood n => if n > 0 then some n else none | _ => none

/-- All warp `CostSpec`s in `ks` (CR 702.185a). -/
def warpCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .warp c => some c | _ => none

/-- True when `ks` contains any Warp keyword ability (CR 702.185a). -/
def hasWarp (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .warp _ => true | _ => false

/-- All plot `CostSpec`s in `ks` (CR 702.170a). -/
def plotCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .plot c => some c | _ => none

/-- True when `ks` contains any Plot keyword ability (CR 702.170a). -/
def hasPlot (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .plot _ => true | _ => false

/-- All cleave `CostSpec`s in `ks` (CR 702.148a). -/
def cleaveCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .cleave c => some c | _ => none

/-- True when `ks` contains any Cleave keyword ability (CR 702.148a). -/
def hasCleave (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .cleave _ => true | _ => false

/-- All ninjutsu `CostSpec`s in `ks` (CR 702.49a). -/
def ninjutsuCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .ninjutsu c => some c | _ => none

/-- True when `ks` contains any Ninjutsu keyword ability (CR 702.49a). -/
def hasNinjutsu (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .ninjutsu _ => true | _ => false

/-- All commander ninjutsu `CostSpec`s in `ks` (CR 702.49d). -/
def commanderNinjutsuCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .commanderNinjutsu c => some c | _ => none

/-- True when `ks` contains any Commander ninjutsu keyword ability (CR 702.49d). -/
def hasCommanderNinjutsu (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .commanderNinjutsu _ => true | _ => false

/-- All blitz `CostSpec`s in `ks` (CR 702.152a). -/
def blitzCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .blitz c => some c | _ => none

/-- True when `ks` contains any Blitz keyword ability (CR 702.152a). -/
def hasBlitz (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .blitz _ => true | _ => false

/-- All dash `CostSpec`s in `ks` (CR 702.109a). -/
def dashCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .dash c => some c | _ => none

/-- True when `ks` contains any Dash keyword ability (CR 702.109a). -/
def hasDash (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .dash _ => true | _ => false

/-- All spectacle `CostSpec`s in `ks` (CR 702.137a). -/
def spectacleCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .spectacle c => some c | _ => none

/-- True when `ks` contains any Spectacle keyword ability (CR 702.137a). -/
def hasSpectacle (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .spectacle _ => true | _ => false

/-- All freerunning `CostSpec`s in `ks` (CR 702.173a). -/
def freerunningCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .freerunning c => some c | _ => none

/-- True when `ks` contains any Freerunning keyword ability (CR 702.173a). -/
def hasFreerunning (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .freerunning _ => true | _ => false

/-- All surge `CostSpec`s in `ks` (CR 702.117a). -/
def surgeCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .surge c => some c | _ => none

/-- True when `ks` contains any Surge keyword ability (CR 702.117a). -/
def hasSurge (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .surge _ => true | _ => false

/-- All prowl `CostSpec`s in `ks` (CR 702.76a). -/
def prowlCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .prowl c => some c | _ => none

/-- True when `ks` contains any Prowl keyword ability (CR 702.76a). -/
def hasProwl (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .prowl _ => true | _ => false

/-- True when `ks` grants unconditional hexproof (CR 702.11). -/
def hasHexproof (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .hexproof none => true | _ => false

/-- True when `ks` contains Islandwalk (`.landwalk (.hasSubtype (.literal .island))`). -/
def hasIslandwalk (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .landwalk (.hasSubtype (.literal s)) => s == .island | _ => false

/-- All ward `CostSpec`s in `ks`, preserving multiplicity (CR 702.21b). -/
def wardCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap wardCost?

/-- All outlast `CostSpec`s in `ks` (CR 702.107a). -/
def outlastCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .outlast c => some c | _ => none

/-- True when `ks` contains any Outlast keyword ability (CR 702.107a). -/
def hasOutlast (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .outlast _ => true | _ => false

/-- All reinforce `(count?, cost)` entries in `ks` (CR 702.77a; `none` represents `Reinforce X`). -/
def reinforceAbilities (ks : Array KeywordAbility) : Array (Option Nat × CostSpec) :=
  ks.filterMap fun | .reinforce n? c => some (n?, c) | _ => none

/-- True when `ks` contains any Reinforce keyword ability (CR 702.77a). -/
def hasReinforce (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .reinforce _ _ => true | _ => false

/-- All transfigure `CostSpec`s in `ks` (CR 702.71a). -/
def transfigureCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .transfigure c => some c | _ => none

/-- True when `ks` contains any Transfigure keyword ability (CR 702.71a). -/
def hasTransfigure (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .transfigure _ => true | _ => false

/-- All transmute `CostSpec`s in `ks` (CR 702.53a). -/
def transmuteCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .transmute c => some c | _ => none

/-- True when `ks` contains any Transmute keyword ability (CR 702.53a). -/
def hasTransmute (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .transmute _ => true | _ => false

/-- All scavenge `CostSpec`s in `ks` (CR 702.97a). -/
def scavengeCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .scavenge c => some c | _ => none

/-- True when `ks` contains any Scavenge keyword ability (CR 702.97a). -/
def hasScavenge (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .scavenge _ => true | _ => false

/-- All offspring `CostSpec`s in `ks`, preserving multiplicity (CR 702.175a–b). -/
def offspringCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .offspring c => some c | _ => none

/-- True when `ks` contains any Offspring keyword ability (CR 702.175a). -/
def hasOffspring (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .offspring _ => true | _ => false

/-- All entwine `CostSpec`s in `ks` (CR 702.42a). -/
def entwineCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .entwine c => some c | _ => none

/-- True when `ks` contains any Entwine keyword ability (CR 702.42a). -/
def hasEntwine (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .entwine _ => true | _ => false

/-- All escalate `CostSpec`s in `ks`, preserving multiplicity (CR 113.2c / 702.120a). -/
def escalateCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .escalate c => some c | _ => none

/-- True when `ks` contains any Escalate keyword ability (CR 702.120a). -/
def hasEscalate (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .escalate _ => true | _ => false

/-- True when `k` is a Buyback keyword ability (CR 702.27a). -/
def isBuyback : KeywordAbility → Bool
  | .buyback _ => true
  | _ => false

/-- All buyback `CostSpec`s in `ks`, preserving multiplicity (CR 113.2c / 702.27a). -/
def buybackCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .buyback c => some c | _ => none

/-- True when `ks` contains any Buyback keyword ability (CR 702.27a). -/
def hasBuyback (ks : Array KeywordAbility) : Bool :=
  ks.any isBuyback

/-- True when `k` is a Recover keyword ability (CR 702.59a). -/
def isRecover : KeywordAbility → Bool
  | .recover _ => true
  | _ => false

/-- All recover `CostSpec`s in `ks`, preserving multiplicity (CR 113.2c / 702.59a). -/
def recoverCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .recover c => some c | _ => none

/-- True when `ks` contains any Recover keyword ability (CR 702.59a). -/
def hasRecover (ks : Array KeywordAbility) : Bool :=
  ks.any isRecover

/-- True when `k` is a Fortify keyword ability (CR 702.67a). -/
def isFortify : KeywordAbility → Bool
  | .fortify _ => true
  | _ => false

/-- All fortify `CostSpec`s in `ks` (CR 702.67a, c). -/
def fortifyCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .fortify c => some c | _ => none

/-- True when `ks` contains any Fortify keyword ability (CR 702.67a). -/
def hasFortify (ks : Array KeywordAbility) : Bool :=
  ks.any isFortify

/-- True when `k` is an Aura swap keyword ability (CR 702.65a). -/
def isAuraSwap : KeywordAbility → Bool
  | .auraSwap _ => true
  | _ => false

/-- All Aura swap `CostSpec`s in `ks` (CR 702.65a). -/
def auraSwapCosts (ks : Array KeywordAbility) : Array CostSpec :=
  ks.filterMap fun | .auraSwap c => some c | _ => none

/-- True when `ks` contains any Aura swap keyword ability (CR 702.65a). -/
def hasAuraSwap (ks : Array KeywordAbility) : Bool :=
  ks.any isAuraSwap

/-- Total printed/granted prowess instances in `ks` (CR 702.108b). -/
def prowessCount (ks : Array KeywordAbility) : Nat :=
  countSimple ks .prowess

/-- Total cascade instances in `ks` (CR 702.85). -/
def cascadeCount (ks : Array KeywordAbility) : Nat :=
  countSimple ks .cascade

/-- Total riot instances in `ks` (CR 702.136b). -/
def riotCount (ks : Array KeywordAbility) : Nat :=
  countSimple ks (.mechanic .riot)

/-- Total toxic value across all `.toxic n` instances in `ks` (CR 702.164b). -/
def toxicTotal (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun acc k => match k with | .toxic n => acc + n | _ => acc) 0

/-- True when `ks` contains any Affinity keyword ability (CR 702.41a). -/
def hasAffinity (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .affinity _ => true | _ => false

/-- All Affinity `ObjectFilter`s in `ks`, preserving multiplicity (CR 702.41a–b). -/
def affinityFilters (ks : Array KeywordAbility) : Array ObjectFilter :=
  ks.filterMap fun | .affinity f => some f | _ => none

/-- Total number of Affinity instances in `ks` (CR 702.41b: multiple instances each apply). -/
def affinityCount (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun acc k => match k with | .affinity _ => acc + 1 | _ => acc) 0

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
def battleCry : KeywordAbility := .simple (.mechanic .battleCry)
def melee : KeywordAbility := .simple (.mechanic .melee)
def rebound : KeywordAbility := .simple (.mechanic .rebound)
def undaunted : KeywordAbility := .simple (.mechanic .undaunted)
def partner : KeywordAbility := .simple (.mechanic .partner)
def delve : KeywordAbility := .simple (.mechanic .delve)
def storm : KeywordAbility := .simple (.mechanic .storm)
def evolve : KeywordAbility := .simple (.mechanic .evolve)
def infect : KeywordAbility := .simple (.mechanic .infect)
def spree : KeywordAbility := .simple (.mechanic .spree)
def skulk : KeywordAbility := .simple (.mechanic .skulk)
def devoid : KeywordAbility := .simple (.mechanic .devoid)
def gravestorm : KeywordAbility := .simple (.mechanic .gravestorm)
def retrace : KeywordAbility := .simple (.mechanic .retrace)
def riot : KeywordAbility := .simple (.mechanic .riot)
def intimidate : KeywordAbility := .simple (.mechanic .intimidate)
def horsemanship : KeywordAbility := .simple (.mechanic .horsemanship)
def compleated : KeywordAbility := .simple (.mechanic .compleated)
def ingest : KeywordAbility := .simple (.mechanic .ingest)
def mentor : KeywordAbility := .simple (.mechanic .mentor)
def jobSelect : KeywordAbility := .simple (.mechanic .jobSelect)
def forMirrodin : KeywordAbility := .simple (.mechanic .forMirrodin)
def dethrone : KeywordAbility := .simple (.mechanic .dethrone)
def flanking : KeywordAbility := .simple (.mechanic .flanking)
def training : KeywordAbility := .simple (.mechanic .training)
def livingMetal : KeywordAbility := .simple (.mechanic .livingMetal)
def bloodthirstX : KeywordAbility := .simple (.mechanic .bloodthirstX)
def bloodthirst (n : Nat) : KeywordAbility := .counted .bloodthirst n
def tiered : KeywordAbility := .simple (.mechanic .tiered)
def unleash : KeywordAbility := .simple (.mechanic .unleash)
def aftermath : KeywordAbility := .simple (.mechanic .aftermath)
def ravenous : KeywordAbility := .simple (.mechanic .ravenous)
def soulbond : KeywordAbility := .simple (.mechanic .soulbond)
def exploit : KeywordAbility := .simple (.mechanic .exploit)
def umbraArmor : KeywordAbility := .simple (.mechanic .umbraArmor)
def readAhead : KeywordAbility := .simple (.mechanic .readAhead)
def banding : KeywordAbility := .simple (.mechanic .banding)
def jumpStart : KeywordAbility := .simple (.mechanic .jumpStart)
def provoke : KeywordAbility := .simple (.mechanic .provoke)
def haunt : KeywordAbility := .simple (.mechanic .haunt)
def phasing : KeywordAbility := .simple (.mechanic .phasing)
def doctorsCompanion : KeywordAbility := .simple (.mechanic .doctorsCompanion)
def absorb (n : Nat) : KeywordAbility := .counted .absorb n
def renown (n : Nat) : KeywordAbility := .counted .renown n
def amplify (n : Nat) : KeywordAbility := .counted .amplify n
def reinforce (n : Nat) (cost : CostSpec) : KeywordAbility := .reinforce (some n) cost
def reinforceX (cost : CostSpec) : KeywordAbility := .reinforce none cost
def transfigure (cost : CostSpec) : KeywordAbility := .transfigure cost
def transmute (cost : CostSpec) : KeywordAbility := .transmute cost
def scavenge (cost : CostSpec) : KeywordAbility := .scavenge cost
def offspring (cost : CostSpec) : KeywordAbility := .offspring cost
def entwine (cost : CostSpec) : KeywordAbility := .entwine cost
def escalate (cost : CostSpec) : KeywordAbility := .escalate cost
def buyback (cost : CostSpec) : KeywordAbility := .buyback cost
def plot (cost : CostSpec) : KeywordAbility := .plot cost
def freerunning (cost : CostSpec) : KeywordAbility := .freerunning cost
def surge (cost : CostSpec) : KeywordAbility := .surge cost
def prowl (cost : CostSpec) : KeywordAbility := .prowl cost
def cleave (cost : CostSpec) : KeywordAbility := .cleave cost
def recover (cost : CostSpec) : KeywordAbility := .recover cost
def fortify (cost : CostSpec) : KeywordAbility := .fortify cost
def auraSwap (cost : CostSpec) : KeywordAbility := .auraSwap cost
def emerge (cost : CostSpec) (fromQuality? : Option ObjectPred := none) : KeywordAbility :=
  .emerge cost fromQuality?
def emergeFrom (quality : ObjectPred) (cost : CostSpec) : KeywordAbility :=
  .emerge cost (some quality)
def offering (quality : ObjectPred) : KeywordAbility := .offering quality
def moreThanMeetsTheEye (cost : CostSpec) : KeywordAbility := .moreThanMeetsTheEye cost
def islandwalk : KeywordAbility := KeywordAbility.islandwalk
end Keyword

-- Compile-time guards for `KeywordAbility` and `CounterKind.grantedKeyword?`.

end Mtg.Engine
