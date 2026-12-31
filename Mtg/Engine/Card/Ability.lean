import Mtg.Engine.Card.AbilityTypes

/-!
# Unified CR 113.3 Ability & One-Shot `Instruction` AST

Defines the 16-type stratified `mutual` ability/instruction block
(`GrantedAbility` through `StaticAbility`), single-tuple derived `BEq` /
`HasTextChange` instances (`Repr` lives off `-O1` `CardModel` in `-O0`
`Mtg.Engine.Card.CardRepr`), `SpellAbility`, and `flatten` helpers on top of
the non-mutual leaf types in `Mtg/Engine/Card/AbilityTypes.lean`.
-/

namespace Mtg.Engine

/-! ### 4. Unified 16-Type Stratified `mutual` Block (CR 111 / 113.3 / 114 / 608 / 613 / 614) -/

mutual

/-- An ability carried by a custom token, token copy exception, or continuous grant
(CR 111.3 / 613.1f / 707.9; 4 constructors). -/
inductive GrantedAbility where
  | keyword (kw : KeywordAbility)
  | activated (ab : ActivatedAbility)
  | triggered (ab : TriggeredAbility)
  | static (ab : StaticAbility)

/-- Characteristics of a custom token (CR 111.3 / 111.4 / 111.11). -/
structure CustomTokenSpec where
  name? : Option String := none
  supertypes : Array Supertype := #[]
  types : Array CardType := #[.creature]
  subtypes : Array CardSubtype := #[]
  colors : ColorSet := ColorSet.empty
  power? : Option ValueExpr := none
  toughness? : Option ValueExpr := none
  loyalty? : Option Int := none
  keywords : Array KeywordAbility := #[]
  abilities : Array GrantedAbility

/-- Modification applied while creating a token copy or copy effect (CR 707.9; 11 constructors). -/
inductive CopyModification where
  | setName (name : String)
  | setBasePT (power toughness : Int)
  | addSupertypes (supertypes : Array Supertype)
  | addTypes (types : Array CardType)
  /-- CR 707.9b: Replace all card types with `types` (losing all other card types, e.g. Espers to Magicite). -/
  | setTypes (types : Array CardType)
  | addSubtypes (subtypes : Array CardSubtype)
  /-- CR 707.9b: Replace all subtypes (creature and noncreature) with `subtypes` (e.g. Shelob Food token, Sauron the Necromancer Wraith token). -/
  | setSubtypes (subtypes : Array CardSubtype)
  | replaceCreatureSubtypes (subtypes : Array CardSubtype)
  | addColors (colors : ColorSet)
  /-- CR 707.9b: Replace the copy's colors with `colors` (e.g. Ardyn: "except it's a 5/5 black Demon"). -/
  | setColors (colors : ColorSet)
  | removeSupertype (supertype : Supertype)
  | addKeywords (keywords : Array KeywordAbility)
  /-- Add `keyword` only if the copied object does not already have a keyword matching `tag`
  (CR 707.9b, e.g. Flesh Duplicate's vanishing 3). -/
  | addKeywordIfMissing (tag : KeywordTag) (keyword : KeywordAbility)
  | addAbilities (abilities : Array GrantedAbility)
  /-- Keep the source permanent's own triggering/activated ability on the copy (CR 707.9a, e.g. Hulkling). -/
  | keepSelfAbility
  /-- Keep all of the entering permanent's other printed abilities (everything except its copy
  replacement ability) on the copy (CR 707.9a, e.g. Sakashima of a Thousand Faces). -/
  | keepOtherAbilities
  /-- Set copy's base power and toughness to half the original creature's LKI P/T (rounded up when `roundUp`; CR 707.9b/d, e.g. Saw in Half). -/
  | setHalfOriginalPT (roundUp : Bool := true)
  /-- CR 702.129a / 707.9b: Remove mana cost from the token copy (mana value 0, e.g. Eternalize). -/
  | removeManaCost
  /-- CR 707.9b: Override starting loyalty of the planeswalker token copy (Jace, Mirror Mage). -/
  | setStartingLoyalty (loyalty : Nat)
  /-- CR 707.9b: Keep the entering permanent's own printed/prototyped power and toughness on the
  copy (e.g. Hulking Metamorph: 7/7 normally, 3/3 if prototyped). -/
  | keepSelfPT

/-- Unified, parameterized token specification (CR 111 / 707.9; 4 constructors). -/
inductive TokenSpec where
  /-- CR 111.10a–x predefined token, with optional characteristic modifications/additions (CR 111.10). -/
  | predefined (kind : PredefinedToken) (mods : Array CopyModification)
  | custom (spec : CustomTokenSpec)
  | copyOf (ref : ObjectExpr) (mods : Array CopyModification)
  | namedCard (card : NamedCardToken)

/-- Static replacement or prevention effect specification (CR 614 / 615; 32 constructors). -/
inductive StaticReplacementSpec where
  | entersTapped (subject : StaticSubject := .self) (unlessCond? : Option Condition := none)
  | entersTappedUnlessPay (cost : CostSpec) (unlessCond? : Option Condition := none)
  /-- CR 614.1c: As this permanent enters, you may have it enter tapped; if you do, you get `count` `kind` counters (e.g. Mariposa Military Base). -/
  | mayEnterTappedGetCounters (kind : CounterKind) (count : Nat)
  | entersUntapped (scope : ObjectFilter)
  /-- CR 614.1c / 616.1d / 701.27j / 701.28h / 712.11: Subject double-faced permanent enters
  the battlefield transformed or converted (back face up). -/
  | entersBackFaceUp (subject : StaticSubject := .self)
  | entersTappedAndAttacking (scope : ObjectFilter)
  | entersWithCounters (subject : StaticSubject := .self) (kind : CounterKind)
      (count : ValueExpr) (additional : Bool := false)
  /-- CR 614.1c / 702.138c: This permanent enters (or escapes) with controller's choice of one
  of `options` `(kind, count)` counters (e.g. Tizerus Charger). -/
  | entersWithChosenCounter (options : Array (CounterKind × ValueExpr))
  /-- CR 614.1c / 611.2a: Permanents matching `scope` enter as `subtypes` (and `addTypes`, with
  base P/T `basePT?`, e.g. Displaced Dinosaurs 7/7 Dinosaur creature) in addition to their other
  types indefinitely, optionally bundled with entering counters as a single replacement effect
  (e.g. Master Biomancer: additional +1/+1 counters equal to power and Mutant subtype). -/
  | entersWithAddedSubtypes (scope : ObjectFilter) (subtypes : Array CardSubtype)
      (counters? : Option (CounterKind × ValueExpr × Bool) := none)
      (addTypes : Array CardType := #[])
      (basePT? : Option (Int × Int) := none)
  /-- CR 614.1c: As this permanent enters, you may return a permanent matching `filter` already
  on the battlefield to its owner's hand; if you do, this permanent enters with `count` `kind`
  counters on it (e.g. Rescuer Sphinx). -/
  | asEntersMayBounceForCounters (filter : ObjectFilter) (kind : CounterKind) (count : ValueExpr)
  /-- CR 614.1c / 708.8: As this permanent is turned face up (and also as it enters when `alsoEnters`),
  put `count` `kind` counters on it (Bubble Smuggler, Crowd-Control Warden). -/
  | asTurnedFaceUpWithCounters (kind : CounterKind) (count : ValueExpr) (alsoEnters : Bool := false)
  /-- CR 614.1c: This permanent enters with `keywords` indefinitely (e.g. Voidpouncer kicked
  entering with haste). -/
  | entersWithKeywords (keywords : Array KeywordAbility)
  /-- CR 614.1c: As this permanent enters, it becomes controller's choice of one of `options`
  `(basePower, baseToughness, grantedKeyword)` indefinitely (e.g. Corrupted Shapeshifter). -/
  | asEntersChoosePtAndKeyword (options : Array (Int × Int × KeywordAbility))
  | entersWithDesignation (tag : PermanentDesignationTag)
  | asEntersChoose (kind : AsEntersChoiceKind)
  /-- CR 701.27 / 614.1c: As this permanent transforms into this face, make `kind` choice (e.g. Shinryu). -/
  | asTransformsChoose (kind : AsEntersChoiceKind)
  /-- CR 701.27 / 114: As this permanent transforms into this face, its controller gets `emblem` (e.g. Sephiroth). -/
  | asTransformsCreateEmblem (emblem : EmblemSpec)
  | asEntersMayCopy (copyFilter : ObjectFilter) (duration : DurationExpr := .indefinite)
      (mods : Array CopyModification) (copyCounters : Bool := false)
      (enterCountersIf : Array (ObjectPred × CounterKind × ValueExpr) := #[])
      (exileCopied : Bool := false) (entersTapped : Bool := false)
      (modsOnlyIfEmbalmed : Bool := false)
  /-- CR 614.1c / 707.2: As this permanent enters, you may exile two cards matching `cardFilter`
  (e.g. creature cards from graveyards); if you do, it enters as a copy of one of them with a
  number of additional +1/+1 counters equal to the power of the other (The Mimeoplasm). -/
  | asEntersExileTwoCopyAndCounters (cardFilter : ObjectFilter)
  | exileInsteadOfDying (scope : ObjectFilter) (bonusToken? : Option TokenSpec) (gainLife : Nat := 0)
      (bonusTokenReflexive : Bool := true) (controllerLosesLife : Nat := 0)
  | saveFromDestroyRemoveCounters (scope : ObjectFilter) (kind : CounterKind)
  /-- CR 702.89a: If enchanted permanent would be destroyed, instead remove all damage marked on it and destroy this Aura. -/
  | umbraArmor
  | multiplyTokens (who : PlayerFilter := .you) (factor : Nat := 2) (divFactor : Nat := 1)
      (tokenPred? : Option ObjectPred := none)
  | extraTokenWith (who : PlayerFilter := .you) (triggerPred : ObjectPred)
      (extraToken : TokenSpec) (count : Nat := 1) (perEvent : Bool := false)
  | replaceTokens (who : PlayerFilter := .you) (fromPred : ObjectPred)
      (replacement : TokenSpec) (optional : Bool := false)
      (firstTimeEachTurn : Bool := false)
  /-- CR 614.1a / 616.1: If `who` would create one or more tokens matching `fromPred`, instead
  create one of each token in `replacements` for each such token (e.g. Academy Manufactor). -/
  | replaceTokensWithSet (who : PlayerFilter := .you) (fromPred : ObjectPred)
      (replacements : Array TokenSpec)
  /-- CR 614.1a / 707.2 (Esix, Fractal Bloom): The first time `who` would create one or more
  tokens (optionally only during their own turns), they may instead choose a creature (other than
  this permanent when `excludeSelf`) and create that many tokens that are copies of that creature. -/
  | replaceTokensWithChosenCreatureCopy (who : PlayerFilter := .you)
      (excludeSelf : Bool := true) (firstTimeEachTurn : Bool := true)
      (duringYourTurnOnly : Bool := true)
  /-- CR 701.25 / 614.1a (Enhanced Surveillance): `who` may look at `extra` additional card(s)
  each time they surveil. -/
  | extraSurveil (who : PlayerFilter := .you) (extra : Nat := 2) (optional : Bool := true)
  | extraDraw (who : PlayerFilter := .you) (drawCount : Nat := 2)
      (exceptFirstDrawStep : Bool := false)
      (onceEachTurn : Bool := false)
      (batchAdd : Nat := 0)
  /-- CR 614.1a / 616.1: If `fromWho` would draw a card (except first draw-step draw when
  `exceptFirstDrawStep := true`), instead that player skips that draw and `toWho` draws a card
  (e.g. Notion Thief). -/
  | redirectDraw (fromWho : PlayerFilter := .opponent) (toWho : PlayerFilter := .you)
      (exceptFirstDrawStep : Bool := true)
  /-- CR 614.1a / 121.2 (Alms Collector): If a player matching `fromWho` would draw `minCards` or more cards,
  instead controller and that player each draw a card. -/
  | replaceMultiDraw (fromWho : PlayerFilter := .opponent) (minCards : Nat := 2)
  | extraDrawOnConnive (who : PlayerFilter := .you) (scope : ObjectFilter)
      (extraCards : Nat := 1)
  | modifyCountersPut (scope : ObjectFilter) (kind? : Option CounterKind := none)
      (byPlayer? : Option PlayerFilter := none) (addCount : Nat := 1) (multFactor : Nat := 1)
      (effectOnly : Bool := false) (divFactor : Nat := 1) (includePlayers : Bool := false)
  /-- CR 122.6 / 614.1a: If a player matching `who` would get one or more counters (of `kind?`,
  or any kind when `none`), they get `multFactor * n + addCount` instead (e.g. Aether Refinery). -/
  | modifyPlayerCounters (who : PlayerFilter := .you) (kind? : Option CounterKind := none)
      (addCount : Nat := 0) (multFactor : Nat := 2)
  /-- CR 122.6 / 614.1a (*Melira, the Living Cure*): If a player matching `who` would get one or
  more counters of `kind`, instead they get `cap` counters of `kind` and can't get additional
  counters of `kind` this turn. -/
  | capPlayerCountersOncePerTurn (who : PlayerFilter := .you) (kind : CounterKind := .poison)
      (cap : Nat := 1)
  | preventDamage (subject : StaticSubject := .self) (amount? : Option ValueExpr := none)
      (sourcePred? : Option ObjectPred := none) (combatOnly : Bool := false)
      (allBut? : Option Nat := none) (putCountersKind? : Option CounterKind := none)
      (dealBackToSourceOrController : Bool := false)
      (toPermanentEffect : Bool := false)
      (removeCounterKind? : Option CounterKind := none)
      (noncombatOnly : Bool := false)
      (giveEachPlayerCounterKind? : Option CounterKind := none)
      (unconditionalRemoveCounter : Bool := false)
  | preventDamageToPlayer (who : PlayerFilter) (amount? : Option ValueExpr := none)
      (combatOnly : Bool := false) (sourcePred? : Option ObjectPred := none)
      (allBut? : Option Nat := none) (dealBackToSourceOrController : Bool := false)
      (putCountersOnSource? : Option CounterKind := none)
      (nextTimeOnly : Bool := false) (dealBackToController : Bool := false)
      (millEachOpponent : Bool := false) (noncombatOnly : Bool := false)
  /-- CR 615 / 603.12: Prevent damage that would be dealt to `who` and create a reflexive trigger
  executing `reflexiveEffect` with `eventAmount` set to the damage prevented (e.g. Judgment of Alexander). -/
  | preventDamageToPlayerReflexive (who : PlayerFilter) (amount? : Option ValueExpr := none)
      (combatOnly : Bool := false) (sourcePred? : Option ObjectPred := none)
      (nextTimeOnly : Bool := false) (reflexiveEffect : Effect)
  /-- CR 615 / 603.12: Prevent damage that would be dealt to `subject` and create a reflexive
  trigger executing `reflexiveEffect` with `eventAmount` set to the damage prevented
  (e.g. Phyrexian Vindicator). -/
  | preventDamageToPermanentReflexive (subject : StaticSubject := .self)
      (combatOnly : Bool := false) (sourcePred? : Option ObjectPred := none)
      (reflexiveEffect : Effect)
  /-- CR 615: Prevent all damage (or combat damage when `combatOnly`) that would be dealt to `who`
  (optionally from `sourceObj?`, and optionally only the next time when `nextTimeOnly`, e.g.
  Ria Ivor, Bane of Bladehold); for each 1 damage prevented this way, create a `token` (e.g. Inkshield). -/
  | preventDamageCreateTokens (who : PlayerFilter) (combatOnly : Bool := true) (token : TokenSpec)
      (sourceObj? : Option ObjectExpr := none) (nextTimeOnly : Bool := false)
  /-- CR 614.9: Redirect all damage (or the next `amount` damage when `amount? := some amount`)
  that would be dealt to `fromRecipient` to `toObj` instead (if `toObj` is still on the battlefield,
  e.g. Heroic Sacrifice, Nomads en-Kor). -/
  | redirectDamage (fromRecipient : RecipientFilter) (toObj : ObjectExpr)
      (amount? : Option ValueExpr := none)
  | modifyDamage (sourceScope : ObjectFilter) (noncombatOnly : Bool := false)
      (recipient : RecipientFilter := .any) (multiplier : Nat := 1)
      (addAmount : ValueExpr := .const 0) (minAmount? : Option ValueExpr := none)
      (combatOnly : Bool := false)
  | healOtherDamageWhenDealt (subject : StaticSubject := .self)
  | unspentManaBecomesColorless (who : PlayerFilter := .you) (color? : Option Color := none)
  /-- CR 702.34a: If this card would leave the stack, exile it instead of putting it anywhere else. -/
  | exileOnLeaveStack
  /-- CR 614.1a: Exile `spell` (optionally with `counterCount` `withCounter?` counters, becoming
  plotted when `becomesPlotted := true`, e.g. Lilah, Undefeated Slickshot, or gaining suspend if
  it doesn't have suspend when `grantSuspend := true`, e.g. Gandalf of the Secret Fire) instead of
  putting it into its owner's graveyard as it resolves (does not apply if countered or self-exiled). -/
  | exileSpellOnResolve (spell : ObjectExpr) (withCounter? : Option CounterKind := none)
      (becomesPlotted : Bool := false) (counterCount : Nat := 1) (grantSuspend : Bool := false)
      (linkToSource : Bool := false)
  /-- CR 614.1a: If `subject` would be put into a graveyard from anywhere, reveal it (when `reveal`)
  and shuffle it into its owner's library instead (e.g. Nexus of Fate). -/
  | shuffleIntoLibraryInsteadOfGraveyard (subject : StaticSubject := .self) (reveal : Bool := true)
  /-- CR 614.1a: If a card (or token when `includeTokens`) matching `cardPred` would be put into
  `owner`'s graveyard from anywhere, exile it instead (optionally with a `withCounter?` counter on
  it; e.g. Necrodominance, Rest in Peace, Dauthi Voidwalker, Dryad Militant). -/
  | exileInsteadOfGraveyard (owner : PlayerFilter := .you) (includeTokens : Bool := true)
      (withCounter? : Option CounterKind := none) (cardPred : ObjectPred := .anyObject)
      (notControlledByYou : Bool := false)
  /-- CR 614.1a / 702.146: If this object would be put into a graveyard from anywhere,
  exile it instead (Disturb back faces, e.g. Luminous Phantom, Lanterns' Lift). -/
  | exileSelfInsteadOfGraveyard
  /-- CR 614.1a: If this permanent would leave the battlefield, exile it instead of putting
  it anywhere else (granted static replacement ability, e.g. Realmbreaker, the Invasion Tree). -/
  | exileSelfIfWouldLeaveBattlefield
  /-- CR 614.1a / 701.9: If a spell or ability an opponent controls causes you to discard this
  card, put it onto the battlefield (optionally with `withCounters?` counters on it, e.g. Dodecapod)
  instead of putting it into your graveyard (e.g. Obstinate Baloth). -/
  | discardSelfToBattlefieldIfOpponent (withCounters? : Option (CounterKind × Nat) := none)
  /-- CR 614.1a / 701.9: If an effect (when `effectsOnly`, not a cost) causes `who` to discard a
  card, discard it, but they may (when `optional`) put it on top of their library instead of into
  their graveyard (e.g. Library of Leng). -/
  | discardToLibraryTop (who : PlayerFilter := .you) (effectsOnly : Bool := true)
      (optional : Bool := true)
  /-- CR 702.190b / 506.2: Enters tapped and attacking the same defender as the returned creature. -/
  | entersTappedAndAttackingSameDefender
  /-- CR 119.5 / 614.1a: If `who` would gain life, they gain `multFactor * amt + addCount` instead. -/
  | modifyLifeGain (who : PlayerFilter := .you) (addCount : Nat := 0) (multFactor : Nat := 2)
  /-- CR 119.3 / 614.1a: If `who` would lose life, they lose `multFactor * amt + addCount` instead. -/
  | modifyLifeLoss (who : PlayerFilter := .you) (addCount : Nat := 0) (multFactor : Nat := 2)
  /-- CR 121.6 / 614.1a: If `who` would draw a card, they may instead choose land or nonland,
  reveal cards from the top of their library until they reveal a card of the chosen kind,
  put it into their hand, and put the rest on the bottom in a random order. -/
  | replaceDrawWithRevealUntil (who : PlayerFilter := .you) (optional : Bool := true)
  /-- CR 701.13 / 614.1a: If `who` would mill one or more cards, they mill
  `multFactor * amt + addCount` cards instead. -/
  | modifyMill (who : PlayerFilter := .opponent) (addCount : Nat := 0) (multFactor : Nat := 2)
  /-- CR 121.4 / 614.1a: If `who` would draw a card while their library has no cards in it,
  they win the game instead (e.g. Laboratory Maniac). -/
  | winOnEmptyLibraryDraw (who : PlayerFilter := .you)
  /-- CR 121.4 / 614.1a: If `who` would draw a card while their library has no cards in it,
  skip that draw instead (e.g. Living Conundrum). -/
  | skipEmptyLibraryDraw (who : PlayerFilter := .you)
  /-- CR 614.1a: While a matching player is searching their library, they exile each card they find
  (and when `controllerMayPlay`, this permanent's controller may play those cards while exiled,
  optionally spending mana as though it were any color; e.g. Opposition Agent). -/
  | exileFoundWhileSearching (who : PlayerFilter := .opponent) (controllerMayPlay : Bool := true)
      (anyColorMana : Bool := true)
  /-- CR 614.10a: If `who` would begin an extra turn, that player skips that turn instead
  (e.g. Trouble in Pairs). -/
  | skipExtraTurn (who : PlayerFilter := .opponent)
  /-- CR 701.34 / 614.1a: If `who` would proliferate, they proliferate `factor` times instead
  (e.g. Tekuthal, Inquiry Dominus). -/
  | modifyProliferate (who : PlayerFilter := .you) (factor : Nat := 2)
  /-- CR 701.48a / 614.1a (e.g. Retriever Phoenix): If `who` would learn, `who` may (when
  `optional`) instead return this card from their graveyard to the battlefield. -/
  | replaceLearnReturnSelf (who : PlayerFilter := .you) (optional : Bool := true)
  /-- CR 614.1c: As this permanent enters, remove all counters from any number of permanents
  matching `scope`; it enters with `multiplier` times the number of counters removed this way
  `addKind` counters on it (e.g. Sin, Unending Cataclysm). -/
  | entersRemovingAllCounters (scope : ObjectFilter) (addKind : CounterKind) (multiplier : Nat := 1)
  /-- CR 614.1c: As this permanent enters, exile up to `maxCount` cards matching `cardPred` from
  `zones`; it enters with `perCard` `counterKind` counters on it for each card exiled this way
  (linking exiled cards when `linkToSource`; e.g. Mimeoplasm, Revered One). -/
  | entersExilingCardsForCounters (zones : ZoneSetSpec) (cardPred : ObjectPred)
      (maxCount : ValueExpr) (counterKind : CounterKind) (perCard : Nat := 1)
      (linkToSource : Bool := true)
  /-- CR 614.1c (Blue, Loyal Raptor): For each kind of counter on this permanent, each permanent
  matching `scope` enters with a counter of that kind on it. -/
  | entersWithEachCounterKindOf (scope : ObjectFilter)
  /-- CR 614.1c (Indominus Rex, Alpha): As this permanent enters, discard any number of cards
  matching `cardPred`; it enters with one counter of each kind in `keywordCounters` for which
  at least one card discarded this way has the corresponding keyword ability. -/
  | asEntersDiscardForKeywordCounters (cardPred : ObjectPred) (keywordCounters : Array CounterKind)
  /-- CR 106.12b / 614.1a: If `who` taps a permanent (optionally matching `sourcePred?`, e.g. basic
  land on *Virtue of Strength*) for mana, it produces `factor` times as much of that mana instead
  (e.g. Nyxbloom Ancient, Virtue of Strength). -/
  | multiplyTappedMana (who : PlayerFilter := .you) (factor : Nat := 3)
      (sourcePred? : Option ObjectPred := none)
  /-- CR 614.1a / 118.3 (*Ashiok, Wicked Manipulator*): If `who` would pay life while their library
  has at least that many cards in it, exile that many cards from the top of their library instead. -/
  | replacePayLifeWithExileTop (who : PlayerFilter := .you)
  /-- CR 614.1c–d: If a permanent matching `scope` would enter the battlefield and wasn't cast,
  exile it instead (Containment Priest). -/
  | exileIfNotCast (scope : ObjectFilter)
  /-- CR 614.1a: If a player matching `who` would draw a card (except first draw-step draw when
  `exceptFirstDrawStep`), execute `replacement` instead (Hullbreacher, Magus of the Chains). -/
  | replaceDraw (who : PlayerFilter) (exceptFirstDrawStep : Bool := true) (replacement : Instruction)
  /-- CR 106.12b / 614.1a: If a permanent matching `sourcePred` is tapped for at least `minAmount`
  mana, it produces one `replacement` mana instead of any other type and amount (Contamination:
  `minAmount := 1`; Damping Sphere: `minAmount := 2`). -/
  | replaceTappedMana (sourcePred : ObjectPred) (replacement : ManaType) (minAmount : Nat := 1)
  /-- CR 616.1b: This permanent enters under the control of an opponent of your choice (Xantcha). -/
  | entersUnderChosenOpponentControl
  /-- CR 615: Prevent all damage (or combat damage when `combatOnly`) that would be dealt by
  sources matching `sourcePred` (MB2 New Master of Arms, Dromoka's Command). When
  `gainLifeController := true` (Chant of Vitu-Ghazi), controller gains life equal to the damage
  prevented this way. -/
  | preventDamageFrom (sourcePred : ObjectPred) (combatOnly : Bool := true)
      (gainLifeController : Bool := false)
  /-- CR 615 / 601.2d (Angel of Salvation): Prevent damage divided among the targets in `slot`
  according to the announcement-time division (`resolvingDivision`). -/
  | preventDividedDamage (slot : Nat := 0)
  /-- MB2 Catch of the Day: as this permanent enters, choose one keyword, one attack trigger, and one base P/T. -/
  | asEntersChooseModular (keywords : Array KeywordAbility) (attackTriggers : Array Effect)
      (sizes : Array (Int × Int))
  /-- MB2 Lich's Duel Mastery: if `who` would lose life, instead put one linked shield into their hand; if they can't, sacrifice this permanent. -/
  | replaceLifeLossWithLinkedShield (who : PlayerFilter := .you)
  /-- CR 614.1a / MB2 Liliana's Other Contract: if `who` would lose the game, execute `replacement` instead. -/
  | replaceLoseGame (who : PlayerFilter := .you) (replacement : Instruction)
  /-- MB2 Werewhat: as this enters, you may exile a matching card from `zones` to become its back face (with nightbound); draw if from hand. -/
  | asEntersExileAsBackFace (zones : Array ZoneKind) (cardPred : ObjectPred)
      (grantNightbound : Bool := true) (drawIfFromHand : Bool := true)
  /-- MB2 Pokey: if `who` would flip a coin, they may instead roll a d20 (1–10 tails, 11–20 heads). -/
  | replaceCoinFlipWithD20 (who : PlayerFilter := .you)
  /-- MB2 Pokey: if `who` would roll a d20, they may instead flip a coin (tails 1, heads 20). -/
  | replaceD20WithCoinFlip (who : PlayerFilter := .you)
  /-- CR 701.32 / 904 (Plots That Span Centuries): the next time you would set a scheme in motion,
  set `count` schemes in motion instead. -/
  | setSchemeMultiple (count : Nat := 3)
  /-- CR 615 / 615.12 (Sokrates, Athenian Teacher): if `subject` would deal combat damage to a
  player, prevent that damage; `subject`'s controller and that player each draw half that many
  cards, rounded down (draws still occur even if damage can't be prevented). -/
  | preventCombatDamageToPlayerDrawHalf (subject : StaticSubject := .self)
  /-- CR 615 (Gisela, Blade of Goldnight): if a source would deal damage to `recipient`,
  prevent half that damage (rounded up when `roundUp := true`, down otherwise). -/
  | preventHalfDamage (recipient : RecipientFilter) (roundUp : Bool := true)
  /-- CR 614.1a (Phytohydra): if damage would be dealt to `subject`, put that many `kind`
  counters on it instead (replacement effect, NOT prevention — applies to unpreventable damage). -/
  | replaceDamageWithCounters (subject : StaticSubject := .self) (kind : CounterKind)
  /-- CR 614.1a / 701.44 (Topography Tracker): if a matching creature would explore, instead it
  explores, then it explores again. -/
  | replaceExploreDouble (subject : StaticSubject := .self)
  /-- CR 614.1a / 701.44 (Twists and Turns): if a matching creature would explore, instead its
  controller scries `scryCount`, then that creature explores. -/
  | replaceExploreScry (subject : StaticSubject := .self) (scryCount : Nat := 1)
  /-- CR 614.1c / 702.167c (Dinosaur Headdress): as this Equipment becomes attached to a creature,
  choose a matching exiled card used to craft this permanent (stored in `status.chosenCraftCard`). -/
  | asAttachedChooseCraftCard (cardPred : ObjectPred := .hasType .creature)
  /-- CR 614.1a / 502.3 (Bewitching Leechcraft): if `subject` would untap during its controller's
  untap step, remove a `kind` counter from it instead; if a counter is removed this way, untap it
  (otherwise it stays tapped). -/
  | untapStepRemoveCounterInstead (subject : StaticSubject := .self)
      (kind : CounterKind := .plusOnePlusOne)
  /-- CR 701.55 / The Valeyard: If a player matching `who` would face a villainous choice,
  they face that choice `extra` additional time(s). -/
  | extraVillainousChoice (who : PlayerFilter := .opponent) (extra : Nat := 1)
  /-- CR 614.1c / Don't Blink: If one or more permanents matching `scope` would enter the
  battlefield from exile or after being cast from exile, their owners shuffle them into their
  libraries instead. -/
  | shuffleInsteadOfEnteringFromExile (scope : ObjectFilter)
  /-- CR 614.1c / Psychic Paper: As this Equipment becomes attached to a creature, make `kind` choice. -/
  | asAttachedChoose (kind : AsEntersChoiceKind)
  /-- CR 615 / Weeping Angel: If `subject` would deal combat damage to a creature, prevent that
  damage and that creature's owner shuffles it into their library. -/
  | preventCombatDamageToCreatureShuffle (subject : StaticSubject := .self)
  /-- CR 901 / Susan Foreman: If `who` would planeswalk, instead look at the top two cards of their
  planar deck, put one on bottom and the other on top, then planeswalk. -/
  | planeswalkLookTopTwo (who : PlayerFilter := .you)
  /-- CR 901 / Fixed Point in Time: If a player would planeswalk as a result of rolling the planar
  die, chaos ensues instead. -/
  | planeswalkBecomesChaos
  /-- CR 901.9 / Ichor Elixir: If `who` would roll one or more planar dice, instead roll that many
  planar dice plus one and ignore one. -/
  | rollPlanarDieExtraIgnore (who : PlayerFilter := .you)
  /-- CR 614.1a / 120.3c (Deification): If damage dealt to a planeswalker matching `scope` would
  result in all loyalty counters on it being removed, instead all but one of those counters are
  removed (the full damage is still dealt). -/
  | keepOneLoyaltyOnFatalDamage (scope : ObjectFilter)
  /-- CR 701.22 / 614.1a (Kenessos, Priest of Thassa): If `who` would scry a number of cards
  (greater than 0), they scry that many cards plus `addCount` instead. -/
  | modifyScry (who : PlayerFilter := .you) (addCount : Nat := 1)
  /-- CR 614.9 (Goblin Psychopath): Redirect damage (or combat damage when `combatOnly`, and only
  the next time when `nextTimeOnly`) that `source` would deal to `toPlayer` instead. -/
  | redirectDamageFromSource (source : ObjectExpr) (toPlayer : PlayerExpr)
      (combatOnly : Bool := true) (nextTimeOnly : Bool := true)
  | all (specs : Array StaticReplacementSpec)

/-- Emblem specification (CR 114; functions in the command zone). -/
structure EmblemSpec where
  staticAbilities : Array StaticAbility
  triggeredAbilities : Array TriggeredAbility
  activatedAbilities : Array ActivatedAbility

/-- Creation actions aligned with `RulesEvent.zone` / `ZoneEvent.created` (3 constructors). -/
inductive CreateOp where
  | tokens (who : PlayerExpr) (count : ValueExpr) (spec : TokenSpec) (mods : EnterMods := {})
  | emblem (who : PlayerExpr) (emblem : EmblemSpec)
  /-- Conjure non-token card(s) into a zone (MBA / MB2). -/
  | conjure (who : PlayerExpr) (count : ValueExpr) (spec : ConjureSpec)
      (dest : DestZoneSpec) (mods : EnterMods := {}) (shuffleAfter : Bool := false)
      (reveal : Bool := false)
  /-- CR 701.36: Populate — `who` creates a token that's a copy of a creature token they control. -/
  | populate (who : PlayerExpr := .you)
  /-- Starting with controller in turn order, each player may pay any amount of life;
  repeat until no one pays life in a full round; then each player simultaneously creates
  one `token` for each 1 life they paid this way (Plague of Vermin). -/
  | repeatPayLifeTokens (token : TokenSpec)
  /-- Tempting offer (`Tempt with Vengeance`, `Tempt with Bunnies`): controller draws `drawCards`
  card(s) and creates `count` tokens, each opponent in turn order chooses whether to accept, all
  accepting opponents simultaneously draw `drawCards` and create `count` tokens, then controller
  draws `drawCards` and creates `count` tokens for each opponent who accepted. -/
  | temptingOfferTokens (count : ValueExpr) (spec : TokenSpec) (mods : EnterMods := {})
      (drawCards : Nat := 0)
  /-- Create multiple distinct token specs simultaneously in one token-creation event
  (CR 111 / 614.6, e.g. Triplicate Titan creating three different 3/3 Golems at once). -/
  | multiTokens (who : PlayerExpr) (counts : Array ValueExpr) (specs : Array TokenSpec) (mods : EnterMods := {})
  /-- Benthic Anomaly: for each opponent, choose a creature that player controls; create a token
  that's a copy of one of those creatures, except its power is the total power of those creatures,
  its toughness is the total toughness of those creatures, and it's a colorless Eldrazi creature
  (retaining supertypes, CR 707.9b). -/
  | benthicAnomalyCopy
  /-- The Pit: starting with controller in turn order, each player chooses `tokA` or `tokB`, then
  all chosen tokens are created simultaneously. -/
  | eachPlayerChoosesToken (tokA tokB : TokenSpec)

/-- Delayed triggered ability specification (CR 603.7). -/
structure DelayedTriggerSpec where
  pattern : TriggerPattern
  grouping : BatchGrouping := .perOccurrence
  duration : DurationExpr := .untilEndOfTurn
  oneShot : Bool := true
  interveningIf? : Option Condition := none
  /-- Do not trigger during the turn this delayed trigger was created (e.g. Kav Landseeker:
  "At the beginning of the end step on your next turn"). -/
  afterCurrentTurn : Bool := false
  effect : Effect

/-- Modal effect specification (CR 700.2). Unifies modal spells, modal activated
abilities, modal triggered abilities, and resolution-time modal choices. -/
structure ModalSpec where
  minModes : ValueExpr := .const 1
  maxModes : ValueExpr := .const 1
  altCountIf? : Option (Condition × ValueExpr × ValueExpr) := none
  allowRepeat : Bool := false
  chooseAtResolution : Bool := false
  unusedThisTurn : Bool := false
  unusedEver : Bool := false
  /-- Player choosing the mode(s) when `chooseAtResolution := true` (`none` = controller;
  set for Villainous Choice CR 701.55, e.g. Damocles Base). -/
  chooser? : Option PlayerExpr := none
  /-- True when this modal choice is a CR 701.55 villainous choice (subject to The Valeyard's
  `extraVillainousChoice` replacement effect and CR 701.55b impossible-option rules). -/
  isVillainousChoice : Bool := false
  /-- When `some cond`, mode is chosen at random unless `cond` holds (e.g. Typhoid Mary). -/
  randomUnless? : Option Condition := none
  /-- True when the mode(s) are always chosen at random (CR 700.2, e.g. Summon: Magus Sisters, Umaro). -/
  atRandom : Bool := false
  /-- Per-mode additional costs for Spree / Tiered spells (CR 702.172a / 702.183a; empty otherwise). -/
  modeCosts : Array CostSpec := #[]
  /-- CR 700.2i pawprint `{P}` budget (`some 5` on Season spells; `none` for non-pawprint modal spells). -/
  pawprintBudget? : Option Nat := none
  /-- CR 700.2i per-mode pawprint `{P}` weights parallel to `modes` (empty for non-pawprint modal spells). -/
  modePawprints : Array Nat := #[]
  /-- True when the controller may choose zero modes instead of `minModes..maxModes` (e.g. Shadrix Silverquill: "you may choose two"). -/
  optional : Bool := false
  /-- True when each chosen mode must target a different player/object (e.g. Shadrix Silverquill: "Each mode must target a different player"). -/
  distinctTargetsAcrossModes : Bool := false
  /-- Optional unconditional instruction executed alongside the chosen mode(s) (e.g. Zuko, Conflicted: "choose one that hasn't been chosen and you lose 2 life"). -/
  alwaysEffect? : Option Instruction := none
  modes : Array Effect

/-- Continuous-effect & delayed-trigger installation aligned with
`RulesEvent.continuousEffect` / `RulesEvent.delayedTrigger` (4 constructors). -/
inductive InstallEffectOp where
  | applyContinuous (duration : DurationExpr) (affected : ObjectExpr)
      (mod : ContinuousModification)
  | applyRule (duration : DurationExpr) (rule : RuleModification)
  | applyReplacement (duration : DurationExpr) (spec : StaticReplacementSpec)
  | createDelayedTrigger (spec : DelayedTriggerSpec)

/-- Family-stratified one-shot instruction AST (CR 608; 20 top-level constructors:
10 action wrappers + 10 combinators). -/
inductive Instruction where
  -- 10 action wrappers aligned with `RulesEvent` families
  | moveZone (objs : ObjectExpr) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods := {})
  | create (op : CreateOp)
  | permanent (op : PermanentOp)
  | damage (op : DamageOp)
  | life (op : LifeOp)
  | player (op : PlayerOp)
  | turn (op : TurnOp)
  | stack (op : StackOp)
  | installEffect (op : InstallEffectOp)
  | queueReflexiveTrigger (whenDone : TriggeredAbility)
  -- 10 compositional combinators
  | noop
  | seq (steps : Array Instruction)
  | bind (var : VarId) (step : Instruction) (cont : Instruction)
  | ifCond (cond : Condition) (thenBranch : Instruction) (elseBranch : Instruction)
  | optional (who : PlayerExpr) (cost? : Option CostSpec) (onYes : Instruction)
      (onNo : Instruction) (maxTimes : Nat := 1)
  | unlessPays (payer : PlayerExpr) (cost : CostSpec) (ifUnpaid : Instruction)
  | chooseModes (spec : ModalSpec)
  | forEach (iter : ForEachSpec) (var : VarId) (body : Instruction)
  /-- Execute `step`, bind its outcome to `var`, and repeat while `cond` holds
  (e.g. Sphinx's Tutelage; when `optional := true`, asks controller after each iteration
  whether to repeat, e.g. Ad Nauseam). -/
  | repeatWhile (cond : Condition) (var : VarId) (step : Instruction) (optional : Bool := false)
  /-- Council's dilemma / secret council binary vote (CR 701.38, e.g. Expropriate, Seize the
  Spotlight, Elrond of the White Council): starting with controller (or first living voter in turn
  order), each player matching `voters` chooses/votes (secretly when `secret := true`, then revealed)
  for `optA` or `optB`; then execute `onA` once per `optA` choice and `onB` once per `optB` choice
  with `voterVar` bound to that player. When `isVote := true`, records vote events and triggers
  vote triggers. -/
  | councilsDilemma (optA optB : String) (voterVar : VarId) (onA onB : Instruction)
      (batched : Bool := false) (voters : PlayerFilter := .any) (isVote : Bool := true)
      (secret : Bool := false)
  /-- Will of the council (CR 207.2c / 701.38, e.g. Coercive Portal): starting with controller,
  each player votes for `optA` or `optB`; if `optA` gets more votes, execute `onAMore`, otherwise
  (`optB` gets more votes or the vote is tied) execute `onBOrTie`. -/
  | willOfTheCouncilChoice (optA optB : String) (onAMore onBOrTie : Instruction)

/-- Unified one-shot effect shared by spells, activated abilities, Saga chapters,
and triggered abilities (CR 608). `SpellCastKind`, `AbilityCastKind`, targeting
preferences, and default-mode hints are computed purely from `targets` and `body`. -/
structure Effect where
  targets : TargetSpec := .none
  /-- Unified one-shot `Instruction` body. -/
  body : Instruction

/-- Unified activated ability (CR 113.3b / 602 / 605.1a / 606.2–6 / 305.6).
Mana production (`PlayerOp.addMana`) and multiple modes (`Instruction.chooseModes`)
live directly in `effect.body`. -/
structure ActivatedAbility where
  cost : CostSpec := {}
  effect : Effect
  timing : ActivationTiming := .instant
  activeZones : Array ZoneKind := #[.battlefield]
  turnLimit? : Option Nat := none
  lifetimeLimit? : Option Nat := none
  condition? : Option Condition := none
  costReductions : Array ActivationCostReduction := #[]
  tag? : Option ActivationMechanicTag := none
  anyPlayerCanActivate : Bool := false
  opponentsOnlyCanActivate : Bool := false
  /-- True when `X` in the activation cost can't be 0 (e.g. Katara, Water Tribe's Hope). -/
  xCantBeZero : Bool := false
  /-- True when this activated ability can't be copied (e.g. Gogo, Master of Mimicry). -/
  cantBeCopied : Bool := false
  /-- True when untapped creatures you control may be tapped to pay `{1}` each of this ability's
  activation mana cost (e.g. Heirloom Epic). -/
  convokeCreatures : Bool := false
  /-- True when only mana of the color chosen on this source permanent may be spent to activate
  this ability (CR 106.6, e.g. Throne of Eldraine). -/
  spendOnlyChosenColor : Bool := false
  /-- True when mana may be spent as though it were mana of any color to activate this specific
  ability (e.g. abilities copied by Drana and Linvala via `copyActivatedFrom (spendAnyColor := true)`). -/
  spendManaAsAnyColor : Bool := false
  /-- When set (`some c`), only mana of color `c` may be spent on `{X}` in this ability's
  activation cost (CR 106.6, e.g. Crypt Rats: `"Spend only black mana on X."`). -/
  spendOnlyColorOnX? : Option Color := none

/-- Unified triggered ability (CR 113.3c / 603 / 605.1b / 700.1 / 715.2b,d).
Multiple modes (`Instruction.chooseModes`) live directly in `effect.body`. -/
structure TriggeredAbility where
  word : TriggerWord := .whenever
  pattern : TriggerPattern := TriggerPattern.thisEnters
  grouping : BatchGrouping := .perOccurrence
  interveningIf? : Option Condition := none
  activeZones : Array ZoneKind := #[.battlefield]
  limit : TriggerLimit := .unlimited
  effect : Effect
  /-- CR 702.165a: True on the ETB triggered ability synthesized by `Backup N` (e.g. Mirror-Shield Hoplite). -/
  isBackup : Bool := false

/-- Compositional Layer 1–7d continuous modification (CR 611.3 / 613; 18 constructors). -/
inductive ContinuousModification where
  | modifyTypes (mod : TypeSetMod)
  | addAllCreatureTypes
  | addChosenCreatureType
  /-- CR 205.3m / 613.1d: Replace all existing creature subtypes with the creature type chosen on
  the source permanent, keeping noncreature subtypes (Conspiracy). -/
  | setChosenCreatureType
  /-- CR 205.3m / 613.1d: Replace existing creature subtypes with the creature type chosen in step `var`, keeping noncreature subtypes (Unnatural Selection). -/
  | setCreatureTypeFromStep (var : VarId)
  /-- CR 305.7 / 613.1d: Set land subtype to the basic land type chosen in step `var`, removing
  other land types and innate abilities while preserving card types and supertypes (e.g. Elsewhere Flask). -/
  | setBasicLandTypeFromStep (var : VarId)
  /-- CR 305.7 / 613.1d: Set land subtype to the basic land type chosen on the source permanent
  (e.g. Multiversal Passage). -/
  | setChosenBasicLandType
  /-- CR 205.3i / 305.7 / 613.1d: Remove all land subtypes while retaining the Land card type (e.g. Ultima, Origin of Oblivion). -/
  | loseAllLandTypes
  /-- CR 205.3i / 305.6 / 613.1d: Affected lands gain all five basic land types (Plains, Island,
  Swamp, Mountain, Forest) in addition to their other types (Dryad of the Ilysian Grove). -/
  | addAllBasicLandTypes
  /-- CR 205.3i / 305.6 / 613.1d: Affected lands gain every land type (all basic and nonbasic land
  types) in addition to their other types (Omo, Queen of Vesuva). -/
  | addAllLandTypes
  | modifyColors (mod : ColorSetMod)
  | grantKeywords (keywords : Array KeywordAbility) (keepSourceAura : Bool := false)
  /-- CR 702.128a / 613.1f: Target creature card in graveyard gains embalm until end of turn,
  with embalm cost equal to its mana cost (Cursecloth Wrappings). -/
  | grantEmbalmEqualManaCost
  /-- CR 702.97a / 613.1f: Affected card(s) in graveyard have/gain scavenge,
  with scavenge cost equal to their mana cost (Varolz, the Scar-Striped). -/
  | grantScavengeEqualManaCost
  /-- CR 702.141a / 613.1f: Affected card(s) in graveyard have encore `{X}`, where `X` is their
  mana value (Graywater's Fixer). -/
  | grantEncoreEqualManaValue
  /-- CR 702.141a / 613.1f: Affected card(s) in graveyard have encore, with encore cost equal to
  their mana cost (Wire Surgeons). -/
  | grantEncoreEqualManaCost
  /-- CR 702.138a / 613.1f: Affected card(s) in graveyard gain escape, with escape cost equal to
  their mana cost plus `extraCost` (Desdemona, Freedom's Edge). -/
  | grantEscapeEqualManaCost (extraCost : CostSpec)
  | loseKeywords (keywords : Array KeywordAbility)
  | grantActivated (abilities : Array ActivatedAbility)
  | grantTriggered (abilities : Array TriggeredAbility)
  | grantStatic (abilities : Array StaticAbility)
  | copyActivatedFrom (source : ObjectFilter) (includeTriggered : Bool := false)
      (loyaltyOnly : Bool := false) (excludeMana : Bool := false)
      (spendAnyColor : Bool := false)
  /-- CR 613.1f / 702.167c (Locus of Enlightenment): affected permanent has each activated ability
  of every object evaluated from `source` (e.g. `.craftedWith .this`). When `onceEachTurn := true`,
  each copied ability instance carries `turnLimit? := some 1`. -/
  | copyActivatedFromExpr (source : ObjectExpr) (onceEachTurn : Bool := false)
  /-- CR 613.1f: Affected permanent(s) gain all printed abilities of `source` other than the
  resolving ability that created this effect (e.g. Symbiote Spider-Man). -/
  | gainOtherAbilitiesOf (source : ObjectExpr)
  /-- CR 613.1c: Set the affected object's name to `name` (e.g. Honest Work: "named Humble Merchant"). -/
  | setName (name : String)
  /-- CR 613.1c: Set the affected object's name to the last card name chosen on the source permanent (Psychic Paper). -/
  | setChosenCardName
  | loseAllAbilities
  | setBasePT (power? toughness? : Option ValueExpr)
  | modifyPT (power toughness : ValueExpr)
  /-- CR 701.10a–c: Double each affected creature's power (locks in +P/+0 at resolution, including negative power). -/
  | doublePower
  /-- CR 701.10a–c: Double each affected creature's power and toughness (locks in +P/+T at resolution, including negative values). -/
  | doublePT
  /-- CR 701.10a–c: Triple each affected creature's power and toughness (locks in +2P/+2T at resolution, including negative values). -/
  | triplePT
  | switchPT
  | gainControl (newController : PlayerExpr)
  | exchangeControl (other : ObjectExpr)
  | becomeCopyOf (source : ObjectExpr) (mods : Array CopyModification)
  /-- Layer 4 + Layer 7b: Copy the base power, toughness, and creature subtypes of the last
  creature card exiled with this permanent, keeping `keepSubtypes` (e.g. Duplicant Imprint). -/
  | copyLinkedCreatureStatsAndTypes (keepSubtypes : Array CardSubtype := #[])
  | setEnchantRestriction (filter : TargetSlot)
  /-- CR 613.1f: Affected permanent(s) have each keyword in `keywords` that any object in `source`
  currently has (e.g. Wretched Bonemass: flying, first strike, ..., hexproof, indestructible, haste). -/
  | shareKeywordsFrom (source : ObjectExpr) (keywords : Array KeywordTag)
  /-- CR 613.1a / 707.2 (Dinosaur Headdress): Affected creature becomes a copy of the card chosen
  for `status.chosenCraftCard` on this Equipment. -/
  | copyChosenCraftCard
  /-- CR 612.3 / 613.1c (New Blood): Replace all instances of subtype `fromType` with `toType` in
  the affected permanent's text box. -/
  | replaceSubtypeText (fromType : SubtypeRef) (toType : SubtypeRef)
  | applyRule (rule : RuleModification)
  | all (mods : Array ContinuousModification)

/-- MB2 playtest static ability specifications requiring mutual ability/effect payloads. -/
inductive PlaytestStaticSpec where
  /-- Marchesa's Surprise Party: Conspiracy Secret Mission with secret conditions and reward effect. -/
  | secretMission (objectives : Array Condition) (reward : Effect)
  /-- Map to Lorthos's Temple: Quest enchantment checklist with trigger objectives and completion reward. -/
  | questChecklist (objectives : Array TriggerPattern) (reward : Effect)
  /-- Built Bear: Legacy deckbuilding point options (parallel `pointCosts` and `abilities`). -/
  | legacyOptions (pointCosts : Array Nat) (abilities : Array GrantedAbility)
  /-- Starting Town NPC: grant an Adventure sub-face to matching cards in your hand. -/
  | grantAdventureInHand (cardPred : ObjectPred) (advName : String) (manaCost : ManaCost)
      (types : Array CardType) (effect : Effect)

/-- CR-stratified static ability (CR 113.3d / 303.4a / 601.2f / 604 / 613 / 614–616;
7 constructors). -/
inductive StaticAbility where
  | characteristicDefining (cda : CdaSpec)
  | continuous (cond? : Option Condition) (scope : ObjectFilter) (mod : ContinuousModification)
  | ruleModifying (cond? : Option Condition) (rule : RuleModification)
  | costModifier (cond? : Option Condition) (appliesTo : CostTargetSpec) (mod : CostModification)
  | replacement (cond? : Option Condition) (spec : StaticReplacementSpec)
  | enchantRestriction (filter : TargetSlot)
  | playtest (spec : PlaytestStaticSpec)

end

/-! ### 5. Default Field Values, `Inhabited`, Single-Tuple `BEq`, and `HasTextChange` -/

-- Default values for structure fields whose types belong to the mutual block.
def CustomTokenSpec.abilities._default : Array GrantedAbility := #[]
def EmblemSpec.staticAbilities._default : Array StaticAbility := #[]
def EmblemSpec.triggeredAbilities._default : Array TriggeredAbility := #[]
def EmblemSpec.activatedAbilities._default : Array ActivatedAbility := #[]
def Effect.body._default : Instruction := .noop
def DelayedTriggerSpec.effect._default : Effect := {}
def ModalSpec.modes._default : Array Effect := #[]
def ActivatedAbility.effect._default : Effect := {}
def TriggeredAbility.effect._default : Effect := {}

instance : Inhabited GrantedAbility := ⟨.keyword Keyword.flying⟩
instance : Inhabited CustomTokenSpec := ⟨{}⟩
instance : Inhabited CopyModification := ⟨.setName ""⟩
instance : Inhabited TokenSpec := ⟨.predefined .treasure #[]⟩
instance : Inhabited StaticReplacementSpec := ⟨.all #[]⟩
instance : Inhabited EmblemSpec := ⟨{}⟩
instance : Inhabited CreateOp := ⟨.emblem .you {}⟩
instance : Inhabited DelayedTriggerSpec := ⟨{ pattern := TriggerPattern.thisEnters }⟩
instance : Inhabited ModalSpec := ⟨{}⟩
instance : Inhabited InstallEffectOp := ⟨.applyRule .untilEndOfTurn (.all #[])⟩
instance : Inhabited Instruction := ⟨.noop⟩
instance : Inhabited Effect := ⟨{}⟩
instance : Inhabited ActivatedAbility := ⟨{}⟩
instance : Inhabited TriggeredAbility := ⟨{}⟩
instance : Inhabited ContinuousModification := ⟨.all #[]⟩
instance : Inhabited PlaytestStaticSpec := ⟨.legacyOptions #[] #[]⟩
instance : Inhabited StaticAbility := ⟨.ruleModifying none (.all #[])⟩

-- Derive the 17-way mutual `BEq` and `HasTextChange` instances ONCE
-- (`Repr` lives off `-O1` `CardModel` in `-O0` `Mtg.Engine.Card.CardRepr`).
deriving instance BEq, HasTextChange for GrantedAbility

instance : BEq CustomTokenSpec := ⟨instBEqGrantedAbility.beq_2⟩
instance : BEq CopyModification := ⟨instBEqGrantedAbility.beq_3⟩
instance : BEq TokenSpec := ⟨instBEqGrantedAbility.beq_4⟩
instance : BEq StaticReplacementSpec := ⟨instBEqGrantedAbility.beq_5⟩
instance : BEq EmblemSpec := ⟨instBEqGrantedAbility.beq_6⟩
instance : BEq CreateOp := ⟨instBEqGrantedAbility.beq_7⟩
instance : BEq DelayedTriggerSpec := ⟨instBEqGrantedAbility.beq_8⟩
instance : BEq ModalSpec := ⟨instBEqGrantedAbility.beq_9⟩
instance : BEq InstallEffectOp := ⟨instBEqGrantedAbility.beq_10⟩
instance : BEq Instruction := ⟨instBEqGrantedAbility.beq_11⟩
instance : BEq Effect := ⟨instBEqGrantedAbility.beq_12⟩
instance : BEq ActivatedAbility := ⟨instBEqGrantedAbility.beq_13⟩
instance : BEq TriggeredAbility := ⟨instBEqGrantedAbility.beq_14⟩
instance : BEq ContinuousModification := ⟨instBEqGrantedAbility.beq_15⟩
instance : BEq PlaytestStaticSpec := ⟨instBEqGrantedAbility.beq_16⟩
instance : BEq StaticAbility := ⟨instBEqGrantedAbility.beq_17⟩

/-- Spell ability on a card or sub-face, uniting the resolving `Effect` with
spell-level additional casting costs (CR 113.3a / 118.8). Spell-casting
restrictions and free-cast cost modifiers live on `StaticAbility`
(`.ruleModifying` / `.costModifier`, CR 113.3d / 604.2) while keyword
alternative costs expand via `KeywordAbility.expand` (`ExpandedKeyword.alternativeCosts`). -/
structure SpellAbility where
  effect : Effect := {}
  additionalCosts : Array AdditionalCostSpec := #[]
deriving Inhabited, BEq, HasTextChange

namespace StaticReplacementSpec

/-- Flatten nested `.all` replacement specs in printed order. -/
def flatten : StaticReplacementSpec → Array StaticReplacementSpec
  | .all xs => xs.attach.foldl (fun acc ⟨x, _⟩ => acc ++ flatten x) #[]
  | x => #[x]

/-- Zero-allocation predicate check across all leaf `StaticReplacementSpec`s inside nested `.all`. -/
def anyLeaf (p : StaticReplacementSpec → Bool) : StaticReplacementSpec → Bool
  | .all xs => xs.attach.any (fun ⟨x, _⟩ => anyLeaf p x)
  | x => p x
termination_by x => sizeOf x

end StaticReplacementSpec

namespace Instruction

/-- Flatten nested `.seq` instructions, eliding `.noop` steps. -/
def flatten : Instruction → Array Instruction
  | .noop => #[]
  | .seq steps => steps.attach.foldl (fun acc ⟨s, _⟩ => acc ++ flatten s) #[]
  | i => #[i]

/-- Every instruction produced by `Instruction.flatten` has `sizeOf` at most the input's `sizeOf`. -/
theorem flatten_sizeOf_le (i : Instruction) :
    ∀ x ∈ i.flatten, sizeOf x ≤ sizeOf i := by
  match i with
  | .noop =>
    intro x hx
    simp [flatten] at hx
  | .seq steps =>
    intro x hx
    unfold flatten at hx
    have hfold : ∀ (ys : List { s : Instruction // s ∈ steps }) (acc : Array Instruction),
        (∀ y ∈ acc, sizeOf y ≤ sizeOf (Instruction.seq steps)) →
        (∀ y ∈ ys.foldl (fun a ⟨s, _⟩ => a ++ s.flatten) acc, sizeOf y ≤ sizeOf (Instruction.seq steps)) := by
      intro ys
      induction ys with
      | nil => intro acc hacc; exact hacc
      | cons p rest ih =>
        intro acc hacc
        rcases p with ⟨s, hs⟩
        have hsLt : sizeOf s < sizeOf (Instruction.seq steps) := by
          have := Array.sizeOf_lt_of_mem hs
          simp only [Instruction.seq.sizeOf_spec]
          omega
        have hsRec := flatten_sizeOf_le s
        apply ih
        intro y hy
        rcases Array.mem_append.mp hy with hyAcc | hyS
        · exact hacc y hyAcc
        · have := hsRec y hyS
          omega
    rw [← Array.foldl_toList] at hx
    exact hfold steps.attach.toList #[] (by simp) x hx
  | .moveZone .. | .create .. | .permanent .. | .damage .. | .life .. | .player ..
  | .turn .. | .stack .. | .installEffect .. | .queueReflexiveTrigger ..
  | .bind .. | .ifCond .. | .optional .. | .unlessPays .. | .chooseModes ..
  | .forEach .. | .repeatWhile .. | .councilsDilemma .. | .willOfTheCouncilChoice .. =>
    intro x hx
    simp [flatten] at hx
    subst hx
    exact Nat.le_refl _
termination_by sizeOf i

end Instruction

end Mtg.Engine
