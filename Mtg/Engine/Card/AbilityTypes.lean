import Mtg.Engine.Card.AbilityResolution
import Mtg.Engine.Card.Cost
import Mtg.Engine.Card.Keywords
import Mtg.Engine.Card.ManaSpec
import Mtg.Engine.Card.Targeting
import Mtg.Engine.Card.TriggerPattern

/-!
# Non-Mutual Layer-3/4 Ability & One-Shot Instruction Leaf Types (CR 113.3 / 602–616)

Extracted ahead of the 16-type `mutual` block in `Mtg/Engine/Card/Ability.lean`
so all non-mutual activation metadata, static rule sub-families, predefined
tokens, movement/entry modifiers, and per-family one-shot instruction payloads
(`ActivationTiming` through `ForEachSpec`) compile independently of the mutual
ability/instruction block.
-/

namespace Mtg.Engine

/-! ### 1. Activation Metadata (CR 602 / 606 / 702) -/

/-- Activation timing class of an activated ability (CR 117.1b / 307.5 / 606.3). -/
inductive ActivationTiming where
  /-- Any time the player has priority (default). -/
  | instant
  /-- "Activate only as a sorcery" (CR 307.5). -/
  | sorcery
  /-- Loyalty ability timing (CR 606.3): main phase, empty stack, once per
  permanent per turn (subject to static exceptions such as instant-speed loyalty). -/
  | loyalty
deriving DecidableEq, Inhabited, BEq

/-- Keyword / mechanic tag carried by an `ActivatedAbility` so keyword-sensitive
rules (Equip CR 702.6, Cycling CR 702.29, Boast CR 702.142a, Power-up
CR 702.193a–b, Exhaust CR 702.177a, Crew CR 702.122a, Station CR 702.184a,
Loyalty CR 606) identify it directly. -/
inductive ActivationMechanicTag where
  /-- Equip (CR 702.6), with an optional extra creature filter. -/
  | equip (filter? : Option ObjectPred := none)
  /-- Fortify (CR 702.67): attach this Fortification to target land you control as a sorcery. -/
  | fortify
  /-- Aura swap (CR 702.65a): exchange this permanent with an Aura card in your hand. -/
  | auraSwap
  /-- Cycling / typecycling (CR 702.29). -/
  | cycling (subtype? : Option String := none)
  /-- Boast (CR 702.142a). -/
  | boast
  /-- Power-up (CR 702.193a–b). -/
  | powerUp
  /-- Exhaust (CR 702.177a). -/
  | exhaust
  /-- Crew N (CR 702.122a). -/
  | crew (minPower : Nat)
  /-- Saddle N (CR 702.171a). -/
  | saddle (minPower : Nat)
  /-- Station (CR 702.184a). -/
  | station
  /-- Planeswalker loyalty ability (CR 606). -/
  | loyalty
  /-- Outlast `[cost]` (CR 702.107a). -/
  | outlast
  /-- Ninjutsu `[cost]` (CR 702.49a). -/
  | ninjutsu
  /-- Commander ninjutsu `[cost]` (CR 702.49d). -/
  | commanderNinjutsu
  /-- Reinforce `N`/`X`—`[cost]` (CR 702.77a; `none` represents `Reinforce X`, e.g. Swell of Courage). -/
  | reinforce (count? : Option Nat)
  /-- Transfigure `[cost]` (CR 702.71a). -/
  | transfigure
  /-- Transmute `[cost]` (CR 702.53a). -/
  | transmute
  /-- Scavenge `[cost]` (CR 702.97a). -/
  | scavenge
  /-- Level up `[cost]` (CR 702.87a). -/
  | levelUp
  /-- MB2 Shackle `[cost]` (Avacyn's Collar). -/
  | shackle
  /-- MB2 Host `[cost]` (Immersturm Battlefield). -/
  | host
  /-- MB2 Equipment swap `[cost]` (Arcanum Things). -/
  | equipmentSwap
  /-- MB2 Library ninjutsu `[cost]` (Panglacial Shinobi). -/
  | libraryNinjutsu
  /-- Reconfigure attach ability (CR 702.151a; NOT an equip ability). -/
  | reconfigureAttach
  /-- Reconfigure unattach ability (CR 702.151a; NOT an equip ability). -/
  | reconfigureUnattach
  /-- Forecast (CR 702.57a; hand-zone ability activatable once per turn during your upkeep). -/
  | forecast
  /-- Craft (CR 702.167a; activated ability that exiles this permanent and materials to return transformed). -/
  | craft
deriving Inhabited, BEq, HasTextChange

/-- Declarative generic-mana cost reduction on an activated ability
(CR 602.2b / 601.2f). -/
structure ActivationCostReduction where
  amount : ValueExpr
  condition? : Option Condition := none
  /-- Optional colored/full mana reduction (e.g. `{1}{U}` on Flying Drone). When `some m`,
  reduces by `m` instead of generic `amount`. -/
  manaReduction? : Option ManaCost := none
deriving Inhabited, BEq, HasTextChange

/-! ### 2. Static Ability Supporting Types (CR 601.2f / 604 / 613 / 614–616) -/

/-- Characteristic-defining ability specification (CR 604.3, functions in all zones;
4 constructors). -/
inductive CdaSpec where
  /-- Layer 7a (CR 613.4a): sets power and/or toughness (`*/*`, `*/1`, `*/1+*`). -/
  | setPT (power? toughness? : Option ValueExpr)
  /-- Layer 4 (CR 613.1d): defines types/subtypes in all zones. -/
  | setTypes (mod : TypeSetMod)
  /-- Layer 4 (CR 702.73a): this card is every creature type in all zones. -/
  | allCreatureTypes
  /-- Layer 4 (CR 604.3 / 205.3i): this card is every nonbasic land type in all zones (Planar Nexus). -/
  | allNonbasicLandTypes
  /-- Layer 5 (CR 613.1e): defines colors in all zones. -/
  | setColors (colors : ColorSet)
  /-- MB2 Omnipresent Impostor: this card has all card names in all zones. -/
  | allCardNames
deriving Inhabited, BEq, HasTextChange

/-- Subject of a combat, untap, or replacement static rule (2 constructors). -/
inductive StaticSubject where
  | self
  | matching (filter : ObjectFilter)
deriving Inhabited, BEq, HasTextChange

/-- Rule-modifying static abilities affecting players (CR 104 / 119.7–8 / 305.2 /
402.3 / 601.2 / 602.5 / 702.11c / 702.16j / 702.131b / 724; 19 constructors). -/
inductive StaticPlayerRule where
  /-- Maximum hand size: `none` = no maximum hand size; `some n` = `n` (CR 402.3). -/
  | maxHandSize (who : PlayerFilter := .you) (limit? : Option Nat)
  /-- Dynamic maximum hand size equal to `limit` (CR 402.3, e.g. Winter, Misanthropic Guide). -/
  | maxHandSizeExpr (who : PlayerFilter := .opponent) (limit : ValueExpr)
  /-- Relative maximum hand size adjustment (`delta < 0` reduces, `delta > 0` increases;
  CR 402.3 / 613.7a, e.g. Jin-Gitaxias, Core Augur: `-7`). Applied in timestamp order;
  does not override "no maximum hand size" and clamps at 0. -/
  | maxHandSizeDelta (who : PlayerFilter := .opponent) (delta : Int)
  /-- Matching players may play `count` additional land(s) on each of their turns (CR 305.2). -/
  | additionalLands (who : PlayerFilter := .you) (count : Nat := 1)
  /-- Matching players can't gain life (CR 119.7). -/
  | cantGainLife (who : PlayerFilter)
  /-- Matching players can't lose life (CR 119.8). -/
  | cantLoseLife (who : PlayerFilter)
  /-- Matching players can't draw cards (CR 121.2 / 101.2, e.g. Mornsong Aria). -/
  | cantDrawCards (who : PlayerFilter)
  /-- Matching players can't get counters of `kind?` (`none` = any kind, CR 122.1 / 101.2, e.g. Melira, the Living Cure / Solemnity). -/
  | cantGetCounters (who : PlayerFilter) (kind? : Option CounterKind := none)
  /-- Matching players can't lose the game (CR 104.3). -/
  | cantLoseGame (who : PlayerFilter)
  /-- Matching players don't lose the game for having 0 or less life (CR 104.3b). -/
  | dontLoseForZeroLife (who : PlayerFilter)
  /-- Matching players can't win the game (CR 104.2). -/
  | cantWinGame (who : PlayerFilter)
  /-- Matching players have hexproof (optionally from `from?`, CR 702.11c–d). -/
  | hexproof (who : PlayerFilter) (from? : Option QualityFilter := none)
  /-- Matching players have protection from `quality` (CR 702.16j). -/
  | protectionFrom (who : PlayerFilter) (quality : ProtectionQuality)
  /-- Matching players can't cast matching spells (CR 601.2 / 101.2). When `onlyOutsideZone?`
  is `some z`, forbids casting only from zones other than `z` (e.g. Avatar's Wrath: other than hand).
  When `fromZones` is non-empty, forbids casting matching spells from any zone in `fromZones` (e.g. Grafdigger's Cage). -/
  | cantCastSpells (who : PlayerFilter) (spellPred : ObjectPred := .anyObject)
      (onlyOutsideZone? : Option ZoneKind := none)
      (fromZones : Array ZoneKind := #[])
  /-- Matching players can't sacrifice matching permanents (CR 701.21 / 101.2).
  When `fromOpponentSpellsOrAbilities := true` (Sigarda, Host of Herons), only spells and
  abilities controlled by the player's opponents can't cause them to sacrifice permanents. -/
  | cantSacrifice (who : PlayerFilter) (pred : ObjectPred)
      (fromOpponentSpellsOrAbilities : Bool := false)
  /-- Matching players can't attack (CR 508.1c / 101.2). -/
  | cantAttack (who : PlayerFilter)
  /-- Matching players may activate abilities of matching permanents as though they had haste. -/
  | activateAsThoughHaste (who : PlayerFilter := .you) (scope : ObjectFilter)
  /-- Each matching ability of matching permanents may be activated `extra` additional time(s).
  When `setMaxPerTurn := true` (Oath of Teferi), sets the base limit to `1 + extra` rather than
  adding cumulatively across copies. -/
  | extraAbilityActivation (tag : ActivationMechanicTag) (scope : ObjectFilter) (extra : Nat := 1)
      (setMaxPerTurn : Bool := false)
  /-- Matching players' life totals can't change (CR 119.8). -/
  | lifeTotalCantChange (who : PlayerFilter)
  /-- Matching players can't activate abilities carrying `tag` (CR 101.2 / 602.5). -/
  | forbidAbilityActivation (who : PlayerFilter) (tag : ActivationMechanicTag)
  /-- Static designation check (e.g. permanent Ascend CR 702.131b / Storied). -/
  | gainDesignation (who : PlayerFilter := .you) (designation : PlayerDesignation)
  /-- CR 724: you control matching player(s) during their next turn (or only during their next
  combat phase when `combatOnly := true`, e.g. Secret of Bloodbending). When
  `extraTurnAfter := true` (Emrakul, the Promised End), that player takes an extra turn after
  that controlled turn. -/
  | controlPlayer (who : PlayerFilter) (combatOnly : Bool := false)
      (extraTurnAfter : Bool := false)
  /-- Matching players can't activate abilities (including mana abilities; CR 101.2 / 602.5). -/
  | cantActivateAbilities (who : PlayerFilter)
  /-- Matching players play with their hands revealed (CR 402.2 / 701.16). -/
  | playWithHandRevealed (who : PlayerFilter)
  /-- Matching players can't cast more than `limit` spell(s) matching `spellPred` each turn
  (CR 101.2 / 601.2, e.g. Deafening Silence). -/
  | maxSpellsPerTurn (who : PlayerFilter := .any) (limit : Nat := 1)
      (spellPred : ObjectPred := .anyObject)
  /-- Matching players skip `step` (CR 614.10, e.g. Necrodominance). -/
  | skipStep (who : PlayerFilter := .you) (step : Step)
  /-- Matching players can't play lands (CR 305.3 / 101.2, e.g. Ward of Bones). -/
  | cantPlayLands (who : PlayerFilter)
  /-- Matching players can't play cards matching `cardPred` (cast spells or play lands) from `zone`
  (CR 101.2 / 305.3 / 601.2, e.g. Memory Vessel, Tomik, Distinguished Advokist). -/
  | cantPlayFromZone (who : PlayerFilter) (zone : ZoneKind) (cardPred : ObjectPred := .anyObject)
  /-- Matching players may spend mana (optionally of color `fromColor?`) as though it were
  mana of any color (or any type when `anyType := true`, CR 609.4b), optionally restricted to
  activation costs of this permanent's abilities or spells matching `spellPred?`
  (e.g. Chromatic Orrery, Quicksilver Elemental, Vizier of the Menagerie). -/
  | spendManaAsAnyColor (who : PlayerFilter := .you) (fromColor? : Option Color := none)
      (forAbilitiesOfThisOnly : Bool := false) (spellPred? : Option ObjectPred := none)
      (anyType : Bool := false) (abilitySourcePred? : Option ObjectPred := none)
  /-- CR 724: you control matching players while they're searching their libraries (e.g. Opposition Agent). -/
  | controlWhileSearching (who : PlayerFilter := .opponent)
  /-- Any time matching players could activate a mana ability, they may pay 1 life to add `{C}` (e.g. Channel). -/
  | payLifeForColorlessAsManaAbility (who : PlayerFilter := .you)
  /-- Damage that would reduce matching players' life total to less than 1 reduces it to 1 instead (CR 120.4c / 614.1a, e.g. Angel's Grace). -/
  | damageReducesLifeToAtLeastOne (who : PlayerFilter := .you)
  /-- All damage dealt to matching players is dealt as though its source had infect (CR 120.3b / 702.90, e.g. Phyrexian Unlife). -/
  | damageDealtAsInfect (who : PlayerFilter := .you)
  /-- Matching players don't lose unspent mana (optionally restricted to `color?`) as steps and
  phases end (CR 106.4 / 500.4, e.g. The Last Agni Kai). -/
  | dontLoseUnspentMana (who : PlayerFilter := .you) (color? : Option Color := none)
  /-- For each mana symbol of `color` in a cost, matching players may pay `lifeAmount` life rather
  than pay that mana (CR 118.3 / 601.2h, e.g. K'rrik, Son of Yawgmoth). -/
  | mayPayLifeForColoredMana (who : PlayerFilter := .you) (color : Color) (lifeAmount : Nat := 2)
  /-- Matching players can cast spells only any time they could cast a sorcery
  (CR 101.2 / 307.5, e.g. Teferi, Mage of Zhalfir). -/
  | castSpellsOnlyAsSorcery (who : PlayerFilter := .opponent)
  /-- Matching players may activate exhaust abilities as though they haven't been activated
  (CR 702.177, e.g. Elvish Refueler). -/
  | mayActivateExhaustAsUnused (who : PlayerFilter := .you)
  /-- Matching players can't draw more than `limit` card(s) each turn (CR 121.2 / 101.2, e.g. Spirit of the Labyrinth, Narset). -/
  | maxDrawsPerTurn (who : PlayerFilter := .any) (limit : Nat := 1)
  /-- Matching players' maximum life total is `limit` (MB2 You Compleat Me). -/
  | maxLifeTotal (who : PlayerFilter := .you) (limit : Nat)
  /-- Matching players may ignore "Activate only as a sorcery" while activating abilities (MB2 Terry Pin). -/
  | ignoreSorceryActivationTiming (who : PlayerFilter := .you)
  /-- Matching players lose the game at the beginning of this turn's end step (queued extra turn rule, e.g. Final Fortune). -/
  | loseAtEndOfTurn (who : PlayerFilter := .you)
  /-- Matching players gain life rather than lose life from radiation (CR 729.1, Strong, the Brutish Thespian). -/
  | gainLifeFromRadiation (who : PlayerFilter := .you)
  /-- Matching players draw cards from the bottom of their libraries rather than the top (River Song). -/
  | drawFromBottom (who : PlayerFilter := .you)
  /-- While voting, matching players may (when `optional`) vote `extra` additional time(s) (CR 701.38 / The Valeyard). -/
  | extraVote (who : PlayerFilter := .you) (extra : Nat := 1) (optional : Bool := true)
  /-- Triggered abilities controlled by `who` can't cause `who` to sacrifice or exile permanents matching `pred`
  (The Master, Multiplied). -/
  | cantSacrificeOrExileFromOwnTriggers (who : PlayerFilter := .you) (pred : ObjectPred)
deriving Inhabited, BEq, HasTextChange

/-- Special action available from hand any time a player could mulligan (CR 103.5 / 113.6m). -/
inductive MulliganActionKind where
  /-- Serum Powder: exile all cards from your hand, then draw that many cards. -/
  | exileHandAndDraw
  /-- MB2 No-Regrets Egret: reveal this card to look at the top `count` cards of your library. -/
  | revealAndLookTop (count : Nat)
deriving DecidableEq, Inhabited, BEq

/-- Pre-game Commander deckbuilding rulebreaker exception (MBC; 3 constructors). -/
inductive RulebreakerSpec where
  /-- A deck with this commander can have cards matching `cardPred` of any color
  identity (and any basic land cards when `anyBasicLands := true`). -/
  | anyColorIdentity (cardPred : ObjectPred) (anyBasicLands : Bool := true)
  /-- If this card is your commander, the color identity of cards matching `cardPred`
  in your deck can include one color of your choice not in your commander's color
  identity (and your deck can have any basic land cards when `anyBasicLands := true`). -/
  | extraColorFor (cardPred : ObjectPred) (anyBasicLands : Bool := true)
  /-- A deck with this commander has no maximum deck size. -/
  | noMaxDeckSize
  /-- If this card is your commander, choose a color before the game begins; this card is the chosen color (Clara Oswald). -/
  | chooseCommanderColor
deriving Inhabited, BEq, HasTextChange

/-- Rule-modifying static abilities affecting play permissions, timing,
counterability, opening-hand placement, and commander eligibility
(CR 101.2 / 103.6 / 401.2 / 601.2–3 / 606.3 / 702.138 / 903.3; 12 constructors). -/
inductive StaticPlayRule where
  /-- Players may look at (or play with revealed when `revealedToAll := true`)
  the top card of their library any time (CR 401.2 / 401.5). -/
  | lookAtTopOfLibrary (who : PlayerFilter := .you) (revealedToAll : Bool := false)
  /-- Players may play lands (`landsAllowed`) or cast matching spells from `fromZone`
  (and optionally `secondZone?`), optionally from another player's zone (`zoneOwner?`),
  once each turn, with an entry counter, or via beam me up (CR 702.196). -/
  | mayPlayFrom (who : PlayerFilter := .you) (fromZone : ZoneKind)
      (pred : ObjectPred := .anyObject) (landsAllowed : Bool := false)
      (linkedExile : Bool := false) (castAnyColorMana : Bool := false)
      (freeCast : Bool := false) (onceEachTurn : Bool := false)
      (secondZone? : Option ZoneKind := none)
      (enterCounter? : Option CounterKind := none)
      (asBeamMeUp : Bool := false) (cantReturnSource : Bool := false)
      (zoneOwner? : Option PlayerFilter := none)
      (extraCost? : Option CostSpec := none)
      (altCost? : Option CostSpec := none)
      (thisCardOnly : Bool := false)
      (grantDieExileGainLife? : Option Nat := none)
      (asSneak : Bool := false)
      (enterCounterCreaturesOnly : Bool := false)
      (exiledThisTurnOnly : Bool := false)
      (perPermanentTypeEachTurn : Bool := false)
      (asFlash : Bool := false)
      (duringYourTurnOnly : Bool := false)
      (castAnyTypeMana : Bool := false)
      (payLifeInsteadOfMana : Bool := false)
      (asWarp : Bool := false)
      (asBlitz : Bool := false)
      (entersTapped : Bool := false)
      (grantHaste : Bool := false)
      (onlyLifeLossMana : Bool := false)
      (onceLandAndOnceSpellEachTurn : Bool := false)
      -- Restricts this graveyard/exile play permission to casting via the card's Bestow ability
      -- (CR 702.103a, e.g. Detective's Phoenix).
      (asBestow : Bool := false)
      -- Subtype added to spells cast via this permission on the stack and as the resulting permanent
      -- (The Tomb of Aclazotz: Vampire in addition to its other types).
      (enterAddSubtype? : Option CardSubtype := none)
      -- Restricts casting to cards the caster doesn't own (Ian Malcolm, Chaotician).
      (notOwnedByCaster : Bool := false)
      -- Permanents cast/played via this permission gain "If this permanent would leave the battlefield,
      -- exile it instead of putting it anywhere else." (The Eighth Doctor).
      (exileIfWouldLeaveBattlefield : Bool := false)
      -- Reflexive trigger: "When you do, create a Food token." (The Fourth Doctor).
      (reflexiveCreateFood : Bool := false)
  /-- Players may cast matching spells (or this spell when `thisSpell := true`) as though
  they had flash (CR 601.3b), optionally requiring an additional cost `extraCost?` when cast
  this way (e.g. Molten Exhale: behold a Dragon as an additional cost), or scheduling sacrifice
  of the resulting permanent at the next cleanup step when cast using this flash ability at
  non-sorcery timing (`sacrificeAtNextCleanupIfNonSorcery := true`, e.g. Necromancy). -/
  | castAsThoughFlash (who : PlayerFilter := .you) (spellPred : ObjectPred := .anyObject)
      (thisSpell : Bool := false) (nthEachTurn? : Option Nat := none)
      (nextOnly : Bool := false) (extraCost? : Option CostSpec := none)
      (sacrificeAtNextCleanupIfNonSorcery : Bool := false)
  /-- This spell (`spellPred := none`) or matching spells (and abilities when `includeAbilities`)
  can't be countered (CR 101.2 / 701.6, e.g. Spider-Punk). -/
  | spellCantBeCountered (spellPred : Option ObjectPred := none) (includeAbilities : Bool := false)
  /-- This spell (`spellPred := none`) or matching spells can't be copied (CR 101.2 / 707.10,
  e.g. Choreographed Sparks). -/
  | spellCantBeCopied (spellPred : Option ObjectPred := none)
  /-- The next matching spell cast by `who` can't be countered (CR 101.2 / 701.6). -/
  | nextSpellCantBeCountered (who : PlayerFilter := .you) (spellPred : ObjectPred := .anyObject)
  /-- Matching spells cast by `who` (or only the next matching spell when `nextOnly := true`,
  or the `nthEachTurn?` matching spell each turn, optionally `duringYourTurnOnly`)
  have keyword `kw` (e.g. replicate CR 702.56, undaunted CR 702.125, assist CR 702.132,
  demonstrate CR 702.144). -/
  | grantKeywordToSpells (who : PlayerFilter := .you) (spellPred : ObjectPred := .anyObject)
      (kw : KeywordAbility) (nextOnly : Bool := false)
      (nthEachTurn? : Option Nat := none) (duringYourTurnOnly : Bool := false)
      (manaSpentPred? : Option ManaSpentPred := none)
      (gainAsYouCast : Bool := false)
      (fromZone? : Option ZoneKind := none)
      (notFromZone? : Option ZoneKind := none)
      (costEqualManaCost : Bool := false)
      (count : Nat := 1)
  /-- Each card matching `cardPred` in `who`'s hand without foretell has foretell; its foretell
  cost is equal to its mana cost reduced by `{reduceGeneric}` (CR 702.143 / Singing Towers of Darillium). -/
  | grantForetell (who : PlayerFilter := .you) (cardPred : ObjectPred) (reduceGeneric : Nat := 2)
  /-- Each card matching `cardPred` in `who`'s graveyard has escape with escape cost
  equal to the card's mana cost plus `extraCost` (CR 702.138a, e.g. Underworld Breach). -/
  | grantEscape (who : PlayerFilter := .you) (cardPred : ObjectPred) (extraCost : CostSpec)
  /-- Each card matching `cardPred` in `who`'s graveyard has flashback with flashback cost
  equal to its mana cost (`fixedCost? := none`) or `fixedCost? := some cs`
  (CR 702.34a, e.g. Iroh, Grand Lotus). -/
  | grantFlashback (who : PlayerFilter := .you) (cardPred : ObjectPred)
      (fixedCost? : Option CostSpec := none)
  /-- Each card matching `cardPred` in `who`'s graveyard has mayhem with mayhem cost
  equal to its mana cost (`fixedCost? := none`) or `fixedCost? := some cs`
  (CR 702.187b, e.g. Green Goblin). -/
  | grantMayhem (who : PlayerFilter := .you) (cardPred : ObjectPred)
      (fixedCost? : Option CostSpec := none)
  /-- Each card matching `cardPred` owned by `who` that isn't on the battlefield has madness
  with madness cost equal to its mana cost (`fixedCost? := none`) or `fixedCost? := some cs`
  (CR 702.35a, e.g. Falkenrath Gorger). -/
  | grantMadness (who : PlayerFilter := .you) (cardPred : ObjectPred)
      (fixedCost? : Option CostSpec := none)
  /-- Each spell matching `spellPred` cast by `who` has emerge (or emerge from `fromQuality?`)
  with emerge cost equal to its mana cost (`fixedCost? := none`) or `fixedCost? := some cs`
  (CR 702.119a–b, e.g. Herigast, Erupting Nullkite). -/
  | grantEmerge (who : PlayerFilter := .you) (spellPred : ObjectPred := .anyObject)
      (fromQuality? : Option ObjectPred := none) (fixedCost? : Option CostSpec := none)
  /-- Each card matching `cardPred` in `who`'s hand has miracle `cost` (or its mana cost reduced
  by `{n}` when `manaCostReducedBy? := some n`, CR 702.94a, e.g. Molecule Man, Aminatou, Veil Piercer). -/
  | grantMiracle (who : PlayerFilter := .you) (cardPred : ObjectPred) (cost : CostSpec)
      (manaCostReducedBy? : Option Nat := none)
  /-- Each card matching `cardPred` in `who`'s graveyard has sneak `cost` (CR 702.190a, e.g. Ninja Teen). -/
  | grantSneak (who : PlayerFilter := .you) (cardPred : ObjectPred) (cost : CostSpec)
  /-- Each card matching `cardPred` in `who`'s hand has warp `cost` (CR 702.185a, e.g. Tannuk, Steadfast Second). -/
  | grantWarp (who : PlayerFilter := .you) (cardPred : ObjectPred) (cost : CostSpec)
  /-- CR 702.170f: The top card of `who`'s library has plot; its plot cost is equal to its mana cost
  (e.g. Fblthp, Lost on the Range). -/
  | grantPlotTopOfLibrary (who : PlayerFilter := .you)
  /-- CR 702.170f: `who` may plot cards matching `cardPred` from `fromZone` (e.g. Fblthp:
  `"You may plot nonland cards from the top of your library."`). -/
  | mayPlotFrom (who : PlayerFilter := .you) (fromZone : ZoneKind) (cardPred : ObjectPred := .anyObject)
  /-- This spell can't be cast unless `unlessCond` holds (CR 601.2 / 101.2). -/
  | castRestriction (unlessCond : Condition)
  /-- If this card is in your opening hand (optionally only when not the starting player),
  you may begin the game with it on the battlefield (optionally with a counter of kind
  `withCounter?` on it, and optionally exiling a card from your hand if you do; CR 103.6). -/
  | mayBeginOnBattlefield (notStartingPlayer : Bool := false)
      (withCounter? : Option CounterKind := none)
      (exileCardFromHand : Bool := false)
  /-- This card can be your commander (CR 903.3). -/
  | canBeCommander
  /-- Pre-game Commander deckbuilding rulebreaker exception (MBC). -/
  | rulebreaker (spec : RulebreakerSpec)
  /-- Loyalty abilities of matching planeswalkers `who` controls may be activated any
  time they could cast an instant (CR 606.3). -/
  | activateLoyaltyAsInstant (who : PlayerFilter := .you)
      (planeswalkerPred : ObjectPred := .hasType .planeswalker)
  /-- Upper bound on the value chosen for `X` when casting this spell (e.g. Open the Way). -/
  | maxXValue (limit : ValueExpr)
  /-- Cards matching `cardPred` owned by `who` that aren't on the battlefield have flash
  (CR 702.8a, e.g. Teferi, Mage of Zhalfir). -/
  | cardsNotOnBattlefieldHaveFlash (who : PlayerFilter := .you) (cardPred : ObjectPred)
  /-- As `who` cascades, they may put a land card from among the exiled cards onto the
  battlefield tapped (CR 702.85a, e.g. Averna, the Chaos Bloom). -/
  | cascadeMayPutLandTapped (who : PlayerFilter := .you)
  /-- You can't spend mana to cast this spell (CR 101.2 / 601.2h, e.g. Hogaak). -/
  | cantSpendManaToCast
  /-- Any time you could mulligan and this card is in your hand, you may take `kind` action (Serum Powder, No-Regrets Egret). -/
  | mulliganAction (kind : MulliganActionKind)
  /-- CR 103.6 / 603.7: You may reveal this card from your opening hand; if you do, at the beginning
  of your first upkeep, look at the top `lookCount` cards of your library, put up to `keepTopCount`
  back on top, and exile the rest (e.g. Devourer of Destiny). -/
  | mayRevealOpeningHandUpkeepLook (lookCount : Nat := 4) (keepTopCount : Nat := 1)
  /-- Matching players may look at face-down creatures their opponents control any time (CR 708.5, e.g. Found Footage). -/
  | lookAtOpponentsFaceDown (who : PlayerFilter := .you)
  /-- Matching players may activate equip abilities any time they could cast an instant (CR 702.6, e.g. Forge Anew; does not apply to reconfigure). -/
  | activateEquipAsInstant (who : PlayerFilter := .you)
  /-- CR 101.2 / 113.6b: You may cast this card from your `fromZone`, but not from anywhere else
  (e.g. Haakon, Stromgald Scourge). Functions in all zones and overrides other cast permissions. -/
  | castOnlyFromZone (fromZone : ZoneKind)
deriving Inhabited, BEq, HasTextChange

/-- Rule-modifying static abilities affecting combat declarations and combat damage
assignment (CR 508 / 509 / 510 / 701.15 / 701.43; 25 constructors). -/
inductive StaticCombatRule where
  /-- Matching creatures can't attack (CR 508.1c). -/
  | cantAttack (subject : StaticSubject := .self)
  /-- Matching creatures can't attack alone (CR 508.1c). -/
  | cantAttackAlone (subject : StaticSubject := .self)
  /-- Matching creatures can only attack alone (CR 508.1c, e.g. Master of Cruelties). -/
  | canOnlyAttackAlone (subject : StaticSubject := .self)
  /-- Matching creatures can't block alone (CR 509.1b, e.g. Mogg Flunkies). -/
  | cantBlockAlone (subject : StaticSubject := .self)
  /-- Matching creatures can't attack unless `unlessCond` holds (CR 508.1c). -/
  | cantAttackUnless (subject : StaticSubject := .self) (unlessCond : Condition)
  /-- Creatures matching `attackerPred` can't attack `defending` (and planeswalkers `defending`
  controls when `includePlaneswalkers := true`) unless their controller pays `costPerAttacker`
  (or `{dynamicGeneric}` when `dynamicGeneric?` is set, e.g. Sphere of Safety; multiplied by
  counter count on that creature when `perCounterOnAttacker := true`, e.g. Nils)
  for each (CR 508.1d / 508.1h). -/
  | attackTax (attackerPred : ObjectPred := .hasType .creature)
      (defending : PlayerFilter := .you) (costPerAttacker : CostSpec)
      (includePlaneswalkers : Bool := false) (perCounterOnAttacker : Bool := false)
      (dynamicGeneric? : Option ValueExpr := none)
  /-- Creatures matching `attackerPred` can't attack planeswalkers matching
  `planeswalkerPred` unless their controller pays `costPerAttacker` (CR 508.1d). -/
  | attackPlaneswalkerTax (attackerPred : ObjectPred := .hasType .creature)
      (planeswalkerPred : ObjectPred) (costPerAttacker : CostSpec)
  /-- Creatures matching `blockerPred` can't block unless their controller pays `costPerBlocker`
  for each of those creatures (CR 509.1c / 509.1d, e.g. Archangel of Tithes). -/
  | blockTax (blockerPred : ObjectPred := .hasType .creature) (costPerBlocker : CostSpec)
  /-- Creatures matching `attackerPred` can't attack `defending` (when `includePlayer` is true)
  or planeswalkers matching `planeswalkerPred?` controlled by `defending` (CR 508.1c). -/
  | cantAttackPlayer (attackerPred : ObjectPred) (defending : PlayerFilter := .you)
      (planeswalkerPred? : Option ObjectPred := none) (includePlayer : Bool := true)
  /-- Matching creatures can't attack their owner (CR 508.1c, e.g. Alexios, Deimos of Kosmos;
  still permits attacking planeswalkers the owner controls or battles they protect). -/
  | cantAttackOwner (subject : StaticSubject := .self)
  /-- Matching creatures attack each combat if able (CR 508.1d), optionally targeting `targetPlayer?`,
  optionally preferring a player other than `attacksOtherThan?` if able (Maximum Carnage),
  optionally restricted to attacking a player when `playerOnly := true` (Nahiri, the Unforgiving),
  and optionally negated when `unlessCond?` holds (e.g. Galactus, Silver Surfer). -/
  | attacksEachCombatIfAble (subject : StaticSubject := .self)
      (targetPlayer? : Option PlayerExpr := none)
      (unlessCond? : Option Condition := none)
      (attacksOtherThan? : Option PlayerExpr := none)
      (targetObject? : Option ObjectExpr := none)
      (playerOnly : Bool := false)
  /-- Matching creatures are goaded by this effect's controller (CR 701.15b). -/
  | goaded (subject : StaticSubject := .self)
  /-- Matching creatures may be exerted as they attack (CR 701.43a–b). -/
  | mayExertAsItAttacks (subject : StaticSubject := .self)
      (onlyIfNotExertedThisTurn : Bool := true)
  /-- Matching creatures can attack as though they didn't have defender (CR 702.3b).
  When `againstPlayersWhoAttackedYouLastTurnOnly := true` (Weathered Sentinels), applies only
  against players who attacked this permanent's controller during their last turn. -/
  | attackDespiteDefender (subject : StaticSubject := .self)
      (againstPlayersWhoAttackedYouLastTurnOnly : Bool := false)
  /-- No more than `maxAttackers` creature(s) can attack `subject` each combat (CR 508.1c). -/
  | maxAttackersPerPermanent (subject : StaticSubject := .self) (maxAttackers : Nat)
  /-- No more than `maxAttackers` creature(s) can attack `defending` each combat
  (CR 508.1c, e.g. Mirri, Weatherlight Duelist; does not restrict attacking planeswalkers). -/
  | maxAttackersAtPlayer (defending : PlayerFilter := .you) (maxAttackers : Nat := 1)
  /-- No more than `maxAttackers` creature(s) can attack each combat overall (CR 508.1c, e.g. Dueling Grounds). -/
  | maxAttackersEachCombat (maxAttackers : Nat := 1)
  /-- Matching creatures can't attack a player they have already attacked this turn
  (CR 508.1c, e.g. Port Razer; does not restrict attacking planeswalkers). -/
  | cantAttackPlayerAlreadyAttackedThisTurn (subject : StaticSubject := .self)
  /-- Matching creatures can't block, or can't block unless `unlessCond?` holds (CR 509.1b). -/
  | cantBlock (subject : StaticSubject := .self) (unlessCond? : Option Condition := none)
  /-- Creatures matching `blockerPred` can't block creatures matching `attackerPred` (CR 509.1b). -/
  | cantBlockMatching (blockerPred : ObjectPred) (attackerPred : ObjectPred)
  /-- Matching players can't block with more than `maxBlockers` creature(s) this combat
  (CR 509.1b, e.g. Mirri, Weatherlight Duelist). -/
  | maxBlockersPerPlayer (who : PlayerFilter := .opponent) (maxBlockers : Nat := 1)
  /-- No more than `maxBlockers` creature(s) can block each combat overall (CR 509.1b, e.g. Dueling Grounds). -/
  | maxBlockersEachCombat (maxBlockers : Nat := 1)
  /-- Matching creatures can't be blocked (CR 509.1b). -/
  | cantBeBlocked (subject : StaticSubject := .self)
  /-- Matching creatures can't be blocked by creatures matching `blockerPred` (CR 509.1b). -/
  | cantBeBlockedBy (subject : StaticSubject := .self) (blockerPred : ObjectPred)
  /-- Matching creatures can't be blocked except by `min` or more creatures (CR 509.1b). -/
  | minBlockers (subject : StaticSubject := .self) (min : Nat)
  /-- Matching creatures can't be blocked by more than `max` creature(s) (CR 509.1b). -/
  | maxBlockers (subject : StaticSubject := .self) (max : Nat)
  /-- Matching creatures must be blocked if able (CR 509.1c, e.g. Raphael, Ninja Destroyer). -/
  | mustBeBlockedIfAble (subject : StaticSubject := .self)
  /-- Matching creatures must block this turn/combat if able (CR 509.1c, e.g. Peema Aether-Seer). -/
  | mustBlockIfAble (subject : StaticSubject := .self)
  /-- Matching creatures attack or block this turn if able (CR 508.1d / 509.1c, e.g. Hustle). -/
  | mustAttackOrBlockIfAble (subject : StaticSubject := .self)
  /-- Matching creatures must block `attacker` this turn/combat if able (CR 509.1c, e.g. Maraleaf Rider). -/
  | mustBlockObject (subject : StaticSubject := .self) (attacker : ObjectExpr)
  /-- All creatures able to block matching creatures must do so (CR 509.1c, e.g. Taunting Challenge). -/
  | mustBeBlockedByAll (subject : StaticSubject := .self)
  /-- Matching creatures assign combat damage equal to toughness rather than power (CR 510.1a). -/
  | assignCombatDamageByToughness (scope : ObjectFilter) (onlyIfToughnessGreater : Bool := false)
  /-- If a matching creature's power is negative, it assigns combat damage as though
  its power were positive (CR 510.1a). -/
  | assignNegativePowerAsPositive (subject : StaticSubject := .self)
  /-- For each matching blocked attacking creature, its controller may have it assign its
  combat damage as though it weren't blocked (CR 510.1c, e.g. Ruxa, Patient Professor). -/
  | mayAssignDamageAsUnblocked (scope : ObjectFilter)
  /-- Matching players can't attack with a number of creatures of `parity` (MB2 Rule with an Even Hand). -/
  | cantAttackWithParity (who : PlayerFilter := .you) (parity : ParityRef := .odd)
  /-- Matching creatures can block any number of creatures (CR 509.1a, e.g. Noble Ox). -/
  | canBlockAnyNumber (subject : StaticSubject := .self)
  /-- Matching creatures assign combat damage equal to their mana value rather than power (MB2 Narod). -/
  | assignCombatDamageByManaValue (scope : ObjectFilter)
  /-- Matching creatures assign no combat damage (CR 510.1a; NOT damage prevention, e.g. Master of Cruelties). -/
  | assignsNoCombatDamage (subject : StaticSubject := .self)
  /-- Matching creatures must be blocked by a creature matching `blockerPred` if able (CR 509.1c / Ace's Baseball Bat). -/
  | mustBeBlockedByMatching (subject : StaticSubject := .self) (blockerPred : ObjectPred)
  /-- Matching creatures can't be blocked unless attacking their owner or a permanent their owner controls
  (CR 509.1b / Become the Pilot). -/
  | cantBeBlockedUnlessAttackingOwner (subject : StaticSubject := .self)
  /-- Matching creatures can block `extra` additional creature(s) each combat (CR 509.1a, Entourage of Trest). -/
  | canBlockAdditional (subject : StaticSubject := .self) (extra : Nat := 1)
  /-- Matching creatures can't be blocked unless all creatures defending player controls block it (CR 509.1b, Tromokratis). -/
  | cantBeBlockedUnlessAllBlock (subject : StaticSubject := .self)
  /-- Effect controller chooses which creatures block this combat and how those creatures block (CR 509.1a, Odric, Master Tactician). -/
  | youChooseBlockers
  /-- Each player may attack only the nearest opponent in the chosen direction (`left`/`right` from `directionFromStep`)
  and planeswalkers controlled by that opponent (CR 508.1c, Teyo, Geometric Tactician). -/
  | attackNearestOpponent (directionFromStep : VarId)
  /-- Each player matching `who` must attack `targetPlayer` (or a planeswalker controlled by
  `targetPlayer` when `includePlaneswalkers := true`) with at least one creature each combat
  if able (CR 508.1d, e.g. Trove of Temptation). -/
  | mustAttackWithAtLeastOne (who : PlayerFilter := .opponent)
      (targetPlayer : PlayerFilter := .you) (includePlaneswalkers : Bool := true)
deriving Inhabited, BEq, HasTextChange

/-- Rule-modifying static abilities affecting triggered abilities (CR 603.2 / 603.2d;
2 constructors). -/
inductive StaticTriggerRule where
  /-- If a triggered ability of a permanent matching `sourceScope` triggers
  (optionally caused by `causeEvent?`, optionally also applying to emblems you own, and optionally
  also applying to spells you control matching `includeControlledSpellsPred?`, e.g. Echoes of Eternity),
  it triggers `extra` additional time(s) (CR 603.2d). -/
  | extraTrigger (sourceScope : ObjectFilter) (extra : Nat := 1)
      (causeEvent? : Option EventPattern := none)
      (includeEmblemsOwnedByYou : Bool := false)
      (includeControlledSpellsPred? : Option ObjectPred := none)
  /-- Permanents matching `enteringScope` entering the battlefield don't cause abilities
  (optionally restricted to abilities of permanents matching `triggerSourceScope?`, e.g.
  *Elesh Norn, Mother of Machines*) to trigger (CR 603.2 / 101.2). -/
  | suppressEnteringTriggers (enteringScope : ObjectFilter)
      (triggerSourceScope? : Option ObjectFilter := none)
deriving Inhabited, BEq, HasTextChange

/-- Rule-modifying static abilities affecting untap rules, phase locks, state-based
actions, beam me up, phasing, targeting, crew/station power scaling, counter
placement prohibitions, and regeneration prohibitions (CR 122.1 / 502.3 / 701.19 /
702.26 / 702.122 / 702.184 / 702.196b / 704.5i,j; 13 constructors). -/
inductive StaticGameRule where
  /-- Matching permanents don't untap during their controller's untap step, optionally
  unless `unlessCond?` holds (CR 502.3). -/
  | doesntUntapDuringUntapStep (subject : StaticSubject := .self)
      (unlessCond? : Option Condition := none)
  /-- Matching permanents untap during each other player's untap step (CR 502.3). -/
  | untapDuringOthersUntapStep (scope : ObjectFilter)
  /-- Matching permanents may choose not to untap during their controller's untap step (CR 502.3). -/
  | mayChooseNotToUntap (subject : StaticSubject := .self)
  /-- Matching permanents can't become untapped (CR 101.2 / 502.3). -/
  | cantBecomeUntapped (subject : StaticSubject := .self)
  /-- Matching creatures station Spacecraft and crew Vehicles as though their power
  were multiplied by `factor` (CR 702.122 / 702.184). -/
  | crewStationPowerMultiplier (subject : StaticSubject := .self) (factor : Nat := 3)
  /-- Matching creatures saddle Mounts and crew Vehicles (or only crew Vehicles when `crewOnly := true`,
  e.g. Hotshot Mechanic) as though their power were `bonus` greater (CR 702.122 / 702.171). -/
  | saddleCrewPowerBonus (subject : StaticSubject := .self) (bonus : Nat := 2)
      (crewOnly : Bool := false)
  /-- Matching creatures saddle Mounts and crew Vehicles (or only crew Vehicles when `crewOnly := true`,
  e.g. Giant Ox) using their toughness rather than their power (CR 702.122 / 702.171). -/
  | saddleCrewByToughness (subject : StaticSubject := .self) (crewOnly : Bool := false)
  /-- Matching permanents can't be beamed up (CR 702.196b). -/
  | cantBeBeamedUp (subject : StaticSubject := .self)
  /-- Matching permanents can't phase in (CR 702.26). -/
  | cantPhaseIn (scope : ObjectFilter)
  /-- Matching permanents can't be targeted by matching spells/abilities (CR 115 / 101.2). -/
  | cantBeTargetedBy (subject : StaticSubject := .self) (sourcePred : ObjectPred)
      (controller : PlayerFilter) (abilitiesOnly : Bool := false)
  /-- During `phase`, matching players can't cast spells or activate non-mana abilities. -/
  | lockNonManaDuringPhase (phase : Phase) (who : PlayerFilter := .any)
  /-- Planeswalkers matching `scope` aren't put into their owners' graveyards for having
  0 loyalty (CR 704.5i). -/
  | planeswalkersSurviveZeroLoyalty (scope : ObjectFilter)
  /-- Matching permanents can't have counters of `counterKind?` (`none` = any) put on them (CR 122.1). -/
  | cantHaveCountersPutOn (scope : ObjectFilter) (counterKind? : Option CounterKind)
  /-- Matching permanents can't have more than `limit` counters of `kind` on them (CR 122.4 / 704.5r, e.g. Rasputin Dreamweaver). -/
  | maxCounters (subject : StaticSubject := .self) (kind : CounterKind) (limit : Nat)
  /-- Counters of `counterKind?` (`none` = any) can't be removed from matching permanents (CR 122.1, e.g. Fear of Sleep Paralysis). -/
  | cantRemoveCounters (scope : ObjectFilter) (counterKind? : Option CounterKind)
  /-- The legend rule doesn't apply to permanents controlled by `who` (optionally limited
  to permanents matching `scope?`, CR 704.5j, e.g. Council of Reeds). -/
  | legendRuleDisabled (who : PlayerFilter := .you) (scope? : Option ObjectPred := none)
  /-- Matching permanents can't be regenerated (CR 701.19, e.g. Disintegrate). -/
  | cantBeRegenerated (subject : StaticSubject := .self)
  /-- Activated abilities of matching permanents/sources can't be activated by `activator`
  (CR 101.2 / 602.5, e.g. Secure Detention, Petrified Hamlet, Grand Abolisher). When
  `unlessManaAbility := true`, mana abilities remain activatable. -/
  | cantActivateAbilitiesOf (subject : StaticSubject := .self) (unlessManaAbility : Bool := false)
      (activator : PlayerFilter := .any)
  /-- Damage (or only combat damage when `combatOnly := true`, e.g. Frenzied Baloth;
  optionally restricted to sources matching `sourcePred?`, e.g. Questing Beast / Questing Role)
  can't be prevented (CR 615.12). -/
  | damageCantBePrevented (combatOnly : Bool := false) (sourcePred? : Option ObjectPred := none)
  /-- Matching creatures station permanents using toughness rather than power (CR 702.184, e.g. Tapestry Warden). -/
  | stationByToughness (scope : ObjectFilter) (onlyIfToughnessGreater : Bool := true)
  /-- All damage is dealt as though its source had wither (CR 702.80, e.g. Everlasting Torment). -/
  | allDamageDealtAsWither
  /-- Permanents matching `scope` can't have any of `keywords` (CR 101.2 / 613.1f, e.g. Arcane Lighthouse). -/
  | cantHaveKeywords (scope : ObjectFilter) (keywords : Array KeywordAbility)
  /-- Damage isn't removed from matching permanents during cleanup steps (CR 514.2, e.g. Ancient Adamantoise). -/
  | damageNotRemovedDuringCleanup (subject : StaticSubject := .self)
  /-- The first time `who` flips one or more coins each turn, those coins come up heads and they win those flips (CR 705, e.g. Edgar, King of Figaro). -/
  | firstCoinFlipsComeUpHeads (who : PlayerFilter := .you)
  /-- Matching permanents can't transform (CR 701.28 / 101.2, e.g. Bound by Moonsilver). -/
  | cantTransform (subject : StaticSubject := .self)
  /-- Cards matching `cardPred` in any zone in `zones` can't enter the battlefield (CR 101.2, e.g. Grafdigger's Cage). -/
  | cantEnterFromZones (cardPred : ObjectPred) (zones : Array ZoneKind)
  /-- Matching players can't untap more than `maxUntaps` permanents during their untap steps (CR 502.3, e.g. Static Orb). -/
  | maxUntapsDuringUntapStep (who : PlayerFilter := .any) (maxUntaps : Nat := 2)
  /-- Matching face-down permanents can't be turned face up (CR 708.8 / 101.2, e.g. Unable to Scream). -/
  | cantBeTurnedFaceUp (subject : StaticSubject := .self)
  /-- Permanents matching `scope` can be targeted as though they didn't have hexproof, and their
  ward abilities don't trigger (CR 702.11 / 702.21, e.g. Nowhere to Run). -/
  | ignoreHexproofAndWard (scope : ObjectFilter)
  /-- Matching permanents can't become suspected (CR 701.60 / 101.2, e.g. Airtight Alibi). -/
  | cantBecomeSuspected (subject : StaticSubject := .self)
  /-- Counters remain on matching objects as they move to any zone other than `excludedZones`
  (CR 122.2 / Me, the Immortal). -/
  | countersRemainAcrossZones (subject : StaticSubject := .self)
      (excludedZones : Array ZoneKind := #[.hand, .library])
  /-- Matching permanents can't become tapped unless they're being declared as attackers (Ood Sphere). -/
  | cantBecomeTappedExceptAttacking (scope : ObjectFilter)
  /-- Lethal damage dealt to matching creatures is determined by their power rather than their toughness (CR 704.5g, Zilortha). -/
  | lethalDamageByPower (scope : ObjectFilter)
  /-- CR 901.9 / Chaotic Aether: Each blank roll of the planar die is a `{CHAOS}` roll. -/
  | blankPlanarDieIsChaos
deriving Inhabited, BEq, HasTextChange

/-- Target spells or activated abilities of a cost modifier
(CR 601.2f / 602.2b / 113.6m; 3 constructors). -/
inductive CostTargetSpec where
  /-- This spell itself (active on the stack during CR 601.2f cost determination). -/
  | thisSpell
  /-- Spells cast by `caster` matching `spellPred`. -/
  | spells (caster : PlayerFilter := .you) (spellPred : ObjectPred := .anyObject)
      (nthEachTurn? : Option Nat := none) (notFromZone? : Option ZoneKind := none)
      (activeZones : Array ZoneKind := #[.battlefield])
      (fromZone? : Option ZoneKind := none)
      (duringYourTurnOnly : Bool := false)
      (onceEachTurn : Bool := false)
      (secondFromZone? : Option ZoneKind := none)
      (exceptDuringControllersTurn : Bool := false)
  /-- Activated abilities matching `tag?` on sources matching `sourceScope`. -/
  | abilities (activator : PlayerFilter := .you)
      (tag? : Option ActivationMechanicTag := none)
      (sourceScope : ObjectFilter := { zones := .battlefield, pred := .anyObject })
      (targetPred? : Option ObjectPred := none)
      (nthEachTurn? : Option Nat := none)
      (duringYourTurnOnly : Bool := false)
      (excludeMana : Bool := false)
  /-- Unlock costs paid by `who` to unlock locked doors of Rooms (CR 709.5e, e.g. Inquisitive Glimmer). -/
  | unlockDoors (who : PlayerFilter := .you)
  /-- CR 702.170e: Special-action plot costs paid by `who` to plot cards from their hand (e.g. Doc Aurlock). -/
  | plotFromHand (who : PlayerFilter := .you)
  /-- CR 702.168b: This permanent's own disguise turn-face-up cost (e.g. Fugitive Codebreaker). -/
  | thisDisguise
deriving Inhabited, BEq, HasTextChange

/-- Cost modification applied by `StaticAbility.costModifier` or `RuleModification.costMod`
(CR 601.2f / 602.2b / 118.9; 4 constructors). -/
inductive CostModification where
  /-- Reduce generic mana cost by `amount` (CR 601.2f / 118.7a). -/
  | reduceGeneric (amount : ValueExpr)
  /-- Reduce generic mana cost by `amount`, without reducing total mana cost below
  `minRemainingMana` mana (CR 118.7a / 602.2b, e.g. Training Grounds). -/
  | reduceGenericMin (amount : ValueExpr) (minRemainingMana : Nat)
  /-- Reduce colored and/or generic mana cost by `cost` (CR 601.2f / 118.7b, e.g. Brush Off `{1}{U}`).
  When `coloredOnly := true` (applied at CR 601.2f as a card-text exception to CR 118.7b–c,
  e.g. Morophon, the Boundless), reduces only the amount of colored mana paid and never
  reduces generic or colorless mana. -/
  | reduceMana (cost : ManaCost) (coloredOnly : Bool := false)
  /-- Reduce `color` mana (and generic mana with any excess, CR 118.7b–c) by `amount`
  (e.g. Eluge, the Shoreless Sea: `"costs {U} (or {1}) less to cast for each ..."`). -/
  | reduceColorOrGeneric (color : Color) (amount : ValueExpr)
  /-- Increase generic mana cost by `amount` (CR 601.2f). -/
  | increaseGeneric (amount : ValueExpr)
  /-- Increase cost by an additional `amount` life (CR 601.2f, e.g. Terror of the Peaks). -/
  | increaseLife (amount : ValueExpr)
  /-- Alternative cost `{0}` — cast or activate without paying mana / equip cost (CR 118.9). -/
  | alternativeFree
  /-- Alternative cost `cost` paid rather than the spell's mana cost (CR 118.9). When `asFlash`
  is `true`, a spell cast using this alternative cost may also be cast as though it had flash
  (e.g. Primal Prayers). -/
  | alternativeCost (cost : CostSpec) (asFlash : Bool := false)
  /-- Strive / per-extra-target mana cost increase: costs `cost` more for each target beyond the first (CR 601.2f, e.g. Twinflame). -/
  | increaseManaPerExtraTarget (cost : ManaCost)
deriving Inhabited, BEq, HasTextChange

/-- Named card created as a castable outside-the-game copy (CR 707.13, e.g. Garth One-Eye, MB2 Jund 'Em Out, The Heron Moon, The Colossal Dreadmaw). -/
inductive NamedCopyCard where
  | disenchant
  | braingeyser
  | terror
  | shivanDragon
  | regrowth
  | blackLotus
  | abruptDecay
  | blightning
  | bloodbraidElf
  | lightningBolt
  | lilianaOfTheVeil
  | tarmogoyf
  | emrakulThePromisedEnd
  | colossalDreadmaw
deriving DecidableEq, Inhabited, BEq

/-- MB2 playtest rule-modifying static abilities, nested under `RuleModification.playtest`. -/
inductive PlaytestRuleMod where
  /-- Omnipresent Impostor: as you search your library for one or more cards, you may choose this card as one of them. -/
  | mayFindWhileSearching
  /-- Abbot of the Sacred Meeple: Eurogame production-phase static rule. -/
  | eurogameProductionRule
  /-- Intangible Vibes: all creatures are tokens. -/
  | allCreaturesAreTokens
  /-- Heart of a Duelist: matching players may draw cards from anywhere in their library. -/
  | drawFromAnywhereInLibrary (who : PlayerFilter := .you)
  /-- Planeswalkerificate: matching permanents' toughness becomes their loyalty. -/
  | toughnessIsLoyalty (scope : ObjectFilter)
  /-- Snap Judgment: the player who wins this game also wins the match. -/
  | winnerWinsMatch
  /-- The Colossal Dreadmaw: matching players may cast matching cards from `fromZone` as though they were `asCard`. -/
  | castAsNamedCard (who : PlayerFilter := .you) (cardPred : ObjectPred)
      (fromZone : ZoneKind := .hand) (asCard : NamedCopyCard)
  /-- Spuzzem Strategist: you make all choices for matching permanents. -/
  | makeAllChoicesFor (scope : ObjectFilter)
  /-- Glimpse, the Unthinkable: matching permanents can't be chosen. -/
  | cantBeChosen (subject : StaticSubject := .self)
  /-- Glimpse, the Unthinkable: this card's name can't be chosen. -/
  | nameCantBeChosen
  /-- Orb of Origin: matching artifacts are mono (non-tap activated abilities cost additional `{T}`) and continuous (lose all abilities while tapped). -/
  | monoAndContinuousArtifacts (scope : ObjectFilter)
  /-- Runed Terror: instead of taking turns as normal, players take their phases sequentially. -/
  | sequentialPhases
deriving Inhabited, BEq, HasTextChange

/-- Stratified rule-modifying static ability payload (CR 604 / 101.2; 8 constructors). -/
inductive RuleModification where
  | player (rule : StaticPlayerRule)
  | play (rule : StaticPlayRule)
  | combat (rule : StaticCombatRule)
  | trigger (rule : StaticTriggerRule)
  | game (rule : StaticGameRule)
  /-- Duration-scoped spell/ability cost modification (CR 601.2f / 118.9). -/
  | costMod (appliesTo : CostTargetSpec) (mod : CostModification) (nextOnly : Bool := false)
  /-- MB2 playtest rule-modifying static ability (`PlaytestRuleMod`). -/
  | playtest (rule : PlaytestRuleMod)
  | all (rules : Array RuleModification)
deriving Inhabited, BEq, HasTextChange

namespace RuleModification

/-- Flatten nested `.all` rules in printed order. -/
def flatten : RuleModification → Array RuleModification
  | .all rs => rs.attach.foldl (fun acc ⟨r, _⟩ => acc ++ flatten r) #[]
  | r => #[r]

/-- Zero-allocation predicate check across all leaf `RuleModification`s inside nested `.all`. -/
def anyLeaf (p : RuleModification → Bool) : RuleModification → Bool
  | .all rs => rs.attach.any (fun ⟨r, _⟩ => anyLeaf p r)
  | r => p r
termination_by r => sizeOf r

end RuleModification

/-- Choice made as a permanent enters the battlefield (CR 614.1c / 614.12; 7 constructors). -/
inductive AsEntersChoiceKind where
  | color
  | colorExcept (excluded : Color)
  /-- Choose two distinct colors (CR 614.12 / Seal of the Guildpact). -/
  | twoColors
  | creatureType
  | creatureTypeOf (allowed : Array CardSubtype)
  | planeswalkerType
  | cardType (allowed : Array CardType := #[])
  /-- Choose any card type other than `excluded` (optionally after looking at an opponent's hand;
  CR 614.12 / 205.2a, e.g. Arachne, Psionic Weaver). -/
  | cardTypeExcept (excluded : CardType) (lookAtOpponentHand : Bool := false)
  /-- Choose a card type shared among two exiled cards used to craft this permanent
  (CR 614.12 / 702.167c, e.g. Apex Observatory). -/
  | sharedCraftCardType
  /-- Choose a basic land type (Plains, Island, Swamp, Mountain, or Forest; CR 205.3i, e.g. Multiversal Passage). -/
  | basicLandType
  | nonlandCardName
  /-- Choose any card name (optionally after looking at an opponent's hand; e.g. Sorcerous Spyglass). -/
  | anyCardName (lookAtOpponentHand : Bool := false)
  | oddOrEven
  | namedAnchors (options : Array String)
  | numberRange (lo hi : Nat)
  | anyNumber
  /-- CR 614.12 / 119.4: Pay any amount of life (including 0) as this permanent enters (e.g. Phyrexian Processor). -/
  | payAnyLife
  | opponent
  | player
  /-- Choose two distinct players as this permanent enters (CR 614.12, Sower of Discord). -/
  | twoPlayers
  /-- Choose both a creature card name and a creature type (Psychic Paper). -/
  | creatureNameAndType
deriving DecidableEq, Inhabited, BEq

/-! ### 3. Predefined Tokens & One-Shot Instruction Sub-Families (Every Enum < 100 Ctors) -/

/-- Predefined tokens defined directly by CR 111.10a–x (plus MB2 Questing Role). -/
inductive PredefinedToken where
  /-- CR 111.10a: Colorless Treasure artifact token. -/
  | treasure
  /-- CR 111.10c: Colorless Gold artifact token ("Sacrifice this token: Add one mana of any color."). -/
  | gold
  /-- CR 111.10d: 2/2 black Zombie creature token named Walker. -/
  | walker
  /-- CR 111.10b: Colorless Food artifact token. -/
  | food
  /-- CR 111.10f: Colorless Clue artifact token. -/
  | clue
  /-- CR 111.10g: Colorless Blood artifact token ("{1}, {T}, Discard a card, Sacrifice this token: Draw a card."). -/
  | blood
  /-- CR 111.10h: Colorless Powerstone artifact token. -/
  | powerstone
  /-- CR 111.10i: Transforming colorless Incubator artifact token. -/
  | incubator
  /-- CR 111.10s: Colorless Map artifact token. -/
  | map
  /-- CR 111.10t: Colorless Junk artifact token. -/
  | junk
  /-- CR 111.10u: Colorless Lander artifact token. -/
  | lander
  /-- CR 111.10v: Colorless Mutagen artifact token. -/
  | mutagen
  /-- CR 111.10w: Colorless Vibranium artifact token. -/
  | vibranium
  /-- CR 111.10x: Red and green Heartwood artifact token. -/
  | heartwood
  /-- CR 111.10j: Colorless Cursed Role enchantment Aura token ("Enchant creature; base P/T 1/1"). -/
  | cursedRole
  /-- CR 111.10k: Colorless Monster Role enchantment Aura token ("Enchant creature; +1/+1 and trample"). -/
  | monsterRole
  /-- CR 111.10m: Colorless Royal Role enchantment Aura token ("Enchant creature; +1/+1 and ward {1}"). -/
  | royalRole
  /-- CR 111.10n: Colorless Sorcerer Role enchantment Aura token ("Enchant creature; +1/+1 and attack scry 1"). -/
  | sorcererRole
  /-- CR 111.10p: Colorless Virtuous Role enchantment Aura token ("Enchant creature; Enchanted creature gets +1/+1 for each enchantment you control."). -/
  | virtuousRole
  /-- CR 111.10q: Colorless Wicked Role enchantment Aura token ("Enchant creature; +1/+1; LTB to GY each opponent loses 1 life"). -/
  | wickedRole
  /-- CR 111.10r: Colorless Young Hero Role enchantment Aura token ("Enchant creature; attack trigger if toughness ≤ 3 put +1/+1 counter"). -/
  | youngHeroRole
  /-- MB2 Questing Cosplayer: Questing Role enchantment Aura token granting all abilities of Questing Beast. -/
  | questingRole
  /-- CR 111.10e: Colorless Shard enchantment token ("{2}, Sacrifice this token: Scry 1, then draw a card."). -/
  | shard
deriving DecidableEq, Inhabited, BEq

/-- Named-card reference token (CR 111.11). -/
inductive NamedCardToken where
  | akromaAngelOfWrath
  | scrybSprites
  | lordOfThePit
  | baneslayerAngel
  | giantBadger
  | blackLotus
  | ferozsBan
  | mutavault
  | lorthosTheTidemaker
  | manaConfluence
  | eleshNornMotherOfMachines
  | jinGitaxiasProgressTyrant
  | sheoldredTheApocalypse
  | urabraskHereticPraetor
  | vorinclexMonstrousRaider
  | ebonPraetor
  | tarmogoyf
  | spellgorgerWeird
deriving DecidableEq, Inhabited, BEq

/-- Named non-token card created by conjure effects (MBA / MB2). -/
inductive NamedConjuredCard where
  | moxRuby
  | moxEmerald
  | moxPearl
  | moxSapphire
  | moxJet
  | ancestralRecall
  | blackLotus
  | timetwister
  | timeWalk
  | fblthpTheLost
  | stabWound
  | foodFight
  | chitterspitter
  | sigardianEvangel
  | bloodArtist
  | lightningBolt
  | midnightClock
  | deathOfAThousandStings
  | lethalSting
  | stingingShot
  | gunk
deriving DecidableEq, Inhabited, BEq

/-- Specification of card(s) conjured into the game (MBA / MB2; 3 constructors). -/
inductive ConjureSpec where
  /-- One (or `count`) copy of a specific named card. -/
  | namedCard (card : NamedConjuredCard)
  /-- All nine cards of the Power Nine (Oracle of the Alpha). -/
  | powerNine
  /-- One card chosen at random from `cards` (MB2 Pinchy McStingbutt). -/
  | randomOf (cards : Array NamedConjuredCard)
deriving DecidableEq, Inhabited, BEq

/-- Combined back-face card produced by Meld (CR 701.42 / 713). -/
inductive NamedMeldCard where
  | ragnarokDivineDeliverance
  | briselaVoiceOfNightmares
  | chitteringHost
  | hanweirTheWrithingTownship
  | mishraLostToPhyrexia
  | titaniaGaeaIncarnate
  | urzaPlaneswalker
deriving DecidableEq, Inhabited, BEq

namespace NamedMeldCard

def oracleName : NamedMeldCard → String
  | .ragnarokDivineDeliverance => "Ragnarok, Divine Deliverance"
  | .briselaVoiceOfNightmares => "Brisela, Voice of Nightmares"
  | .chitteringHost => "Chittering Host"
  | .hanweirTheWrithingTownship => "Hanweir, the Writhing Township"
  | .mishraLostToPhyrexia => "Mishra, Lost to Phyrexia"
  | .titaniaGaeaIncarnate => "Titania, Gaea Incarnate"
  | .urzaPlaneswalker => "Urza, Planeswalker"

def ofName? (s : String) : Option NamedMeldCard :=
  match s.trimAscii.copy with
  | "Ragnarok, Divine Deliverance" => some .ragnarokDivineDeliverance
  | "Brisela, Voice of Nightmares" => some .briselaVoiceOfNightmares
  | "Chittering Host" => some .chitteringHost
  | "Hanweir, the Writhing Township" => some .hanweirTheWrithingTownship
  | "Mishra, Lost to Phyrexia" => some .mishraLostToPhyrexia
  | "Titania, Gaea Incarnate" => some .titaniaGaeaIncarnate
  | "Urza, Planeswalker" => some .urzaPlaneswalker
  | _ => none

end NamedMeldCard

/-- Whose zone, control, or choice a moved object uses (3 constructors). -/
inductive DestOwnerSpec where
  /-- The resolving ability/spell's controller (control, zone, or chooser). -/
  | controller
  /-- Each moved object's owner (control, zone, or chooser; CR 400.3). -/
  | owner
  /-- The evaluated player (control, zone, or chooser). -/
  | player (who : PlayerExpr)
deriving Inhabited, BEq, HasTextChange

/-- Destination zone for `Instruction.moveZone` and library searches (5 constructors). -/
inductive DestZoneSpec where
  | battlefield (under : DestOwnerSpec := .owner)
  | graveyard
  | hand (to : DestOwnerSpec := .owner)
  | exile
  | command
  | library (whose : DestOwnerSpec := .owner) (pos : LibraryPosSpec := .bottom)
      (ownerChoosesTopOrBottom : Bool := false)
      (controllerChoosesTopOrBottom : Bool := false)
deriving Inhabited, BEq, HasTextChange

/-- Play / cast permission granted to moved or referenced cards (CR 601.2 / 611.2b). -/
structure GrantPlayPermSpec where
  duration : DurationExpr := .untilEndOfTurn
  landsAllowed : Bool := true
  freeCast : Bool := false
  anyManaColor : Bool := false
  /-- Cast spells via this permission spending mana as though it were mana of any type (including `{C}`; e.g. Outrageous Robbery). -/
  anyManaType : Bool := false
  payLifeInsteadOfMana : Bool := false
  /-- Copy the exiled cards and allow casting the copies (CR 707.12). -/
  copyAndCast : Bool := false
  /-- Flashback permission granting cast from graveyard with mana cost as flashback cost. -/
  asFlashback : Bool := false
  /-- Harmonize permission granting cast from graveyard with mana cost as harmonize cost (CR 702.180a, e.g. Songcrafter Mage). -/
  asHarmonize : Bool := false
  /-- Cast immediately during resolution rather than granting a later-in-turn play permission (CR 608.2g). -/
  castNow : Bool := false
  /-- If an instant or sorcery spell cast this way would be put into its owner's graveyard, exile it instead. -/
  exileOnResolveInstead : Bool := false
  /-- If a spell cast this way would be put into a graveyard, put it on the bottom of its owner's library instead (Quintorius, Loremaster). -/
  bottomOfLibraryOnGraveyard : Bool := false
  maxCasts? : Option Nat := none
  maxTotalManaValue? : Option ValueExpr := none
  condition? : Option Condition := none
  filter? : Option ObjectPred := none
  /-- Extra generic mana cost added to spells cast via this permission (e.g. Zero, Incorporeal Sensate). -/
  extraGenericCost : Nat := 0
  /-- When true, `extraGenericCost` applies only when an opponent of the effect's controller
  casts the spell (e.g. Soul Partition). -/
  extraGenericCostOpponentOnly : Bool := false
  /-- Optional additional cost required in addition to other costs when casting spells via this
  permission (e.g. Ogre Battlecaster paying `{R}{R}` in addition to its other costs). -/
  extraCost? : Option CostSpec := none
  /-- Player granted the permission (`none` = controller of the resolving effect). -/
  beneficiary? : Option PlayerExpr := none
  /-- Cast from exile by waterbending `{X}`, where `X` is the spell's mana value (Hama, the Bloodbender). -/
  waterbendManaValue : Bool := false
  /-- Restrict this play permission to the beneficiary's own turn (Hama, the Bloodbender). -/
  duringYourTurnOnly : Bool := false
  /-- Optional explicit alternative cost replacing the spell's mana cost (e.g. Airbend `{2}`). -/
  altCost? : Option CostSpec := none
  /-- Lands played via this permission enter the battlefield tapped (e.g. Lightstall Inquisitor). -/
  landEntersTapped : Bool := false
  /-- Permission only allows casting after the current turn has ended (CR 702.185a Warp). -/
  afterCurrentTurn : Bool := false
  /-- Triple Triad: play the card you own exiled this way and each other card exiled this way with lesser mana value than it. -/
  lesserMvThanOwnedCard : Bool := false
  /-- Permission allows casting the card only as an Adventure (CR 716, e.g. Hildibrand Manderville). -/
  asAdventureOnly : Bool := false
  /-- Generic mana cost reduction applied to spells cast via this permission (e.g. Urianger Augurelt). -/
  reduceGenericCost : Nat := 0
  /-- If a creature spell is cast via this permission, it gains haste and "At the beginning of the end step, sacrifice this creature." (e.g. Strago and Relm). -/
  grantCreatureHasteAndEndStepSacrifice : Bool := false
  /-- If a modal spell is cast via this permission, caster may choose an additional mode (MB2 Your Wish Is My Command). -/
  extraModalMode : Bool := false
  /-- For each nonland card type, caster may cast one spell of that type from among the granted cards (Aminatou's Augury). -/
  onePerNonlandCardType : Bool := false
  /-- Castable only if the card's mana value is strictly less than the mana value of `lesserMvThanObj?` (Rashmi, Eternities Crafter). -/
  lesserMvThanObj? : Option ObjectExpr := none
  /-- Beneficiary may look at the face-down granted cards while they remain exiled (e.g. Arvinox, the Mind Flail). -/
  mayLookAt : Bool := false
  /-- Whenever the beneficiary plays a land or casts a spell via this permission, that card's
  owner draws a card (CR 603.7, e.g. Apple of Eden, Isu Relic). -/
  ownerDrawsOnPlay : Bool := false
  /-- Whenever the beneficiary plays a land or casts a spell via this permission, the source deals
  `dealDamageToEachPlayerOnPlay` damage to each player (CR 603.7, e.g. Fires of Mount Doom). -/
  dealDamageToEachPlayerOnPlay : Nat := 0
  /-- Spells matching `pred` cast via this permission may optionally be cast without paying their
  mana costs (CR 118.9 / 601.2b, e.g. Nahiri, Forged in Fury: Equipment spells). -/
  optionalFreeCastFilter? : Option ObjectPred := none
  /-- Keywords granted to spells cast via this permission (CR 601.2f / 702.41a,
  e.g. Chiss-Goria, Forge Tyrant granting affinity for artifacts). -/
  grantKeywords : Array KeywordAbility := #[]
deriving Inhabited, BEq, HasTextChange

/-- Blink / temporary exile return specification on `MoveMods` (4 constructors). -/
inductive DelayedReturnSpec where
  /-- Exile then immediately return to the battlefield (CR 400.7). -/
  | immediately (tapped : Bool := false) (under : DestOwnerSpec := .owner) (attacking : Bool := false)
  /-- Return to the battlefield at the beginning of the next end step (CR 603.7),
  entering tapped unconditionally (`tapped := true`) or when matching `tappedIfPred?`. -/
  | atNextEndStep (tapped : Bool := false) (under : DestOwnerSpec := .owner)
      (tappedIfPred? : Option ObjectPred := none)
      (enterCounters : Array (CounterKind × ValueExpr) := #[])
      (ifEnteredUnderYourControl? : Option (CounterKind × ValueExpr) := none)
      (enterCountersIf : Array (ObjectPred × CounterKind × ValueExpr) := #[])
  /-- At the beginning of the next end step, controller may pay `cost`; if they don't,
  return the exiled card to the battlefield under `under` (CR 603.7, e.g. Koya, Death from Above). -/
  | atNextEndStepUnlessPays (cost : CostSpec) (tapped : Bool := false) (under : DestOwnerSpec := .owner)
  /-- Return to the battlefield immediately, then exile it at the beginning of the next end step. -/
  | returnThenExileAtEndStep (tapped : Bool := false) (under : DestOwnerSpec := .controller)
  /-- If moved object satisfies `cond`, return it immediately and exile it at the next end step. -/
  | returnIfThenExileAtEndStep (cond : ObjectPred) (tapped : Bool := false)
      (under : DestOwnerSpec := .controller)
  /-- Return the exiled card to the battlefield under its owner's control at the beginning of that
  player's next declare attackers step (after attackers are declared, CR 508.8 / Noctis, Heir Apparent). -/
  | atOwnersNextDeclareAttackers (tapped : Bool := true) (attacking : Bool := true)
      (cantBeBlockedThisCombat : Bool := true)
  /-- Return to the battlefield at the beginning of the next upkeep of `whose` (CR 603.7, e.g. Nahiri's Resolve). -/
  | atNextUpkeep (whose : TurnOwnerSpec := .player .you) (tapped : Bool := false)
      (under : DestOwnerSpec := .owner)
  /-- Return the moved permanent to `dest` at the beginning of the next `step`
  (CR 603.7, e.g. Arthur, Marigold Knight: return to owner's hand at end of combat). -/
  | toZoneAtStep (step : Step) (dest : DestZoneSpec)
deriving Inhabited, BEq, HasTextChange

/-- Dynamic count range for resolution choices, counter removal, and searches (4 constructors). -/
inductive ExprCountRange where
  | exact (n : ValueExpr)
  | upTo (n : ValueExpr)
  | between (lo hi : ValueExpr)
  | anyNumber
deriving Inhabited, BEq, HasTextChange

/-- Interactive selection parameters for `MoveMods.choice?`. -/
structure MoveChoiceSpec where
  chooser : DestOwnerSpec := .controller
  count : ExprCountRange := .exact (.const 1)
  filter? : Option ObjectPred := none
  groupConstraint? : Option GroupTargetConstraint := none
  /-- Move the UNCHOSEN objects instead of the chosen ones (e.g. "choose up to two, destroy the rest"). -/
  invertSelection : Bool := false
  atRandom : Bool := false
  revealFirst : Bool := false
  /-- "Discard N cards unless you discard a card matching `pred`." -/
  unlessMatching? : Option ObjectPred := none
  /-- Restrict choices to objects achieving the extremum (`true` = max, `false` = min) of `metric`. -/
  extremeMetric? : Option (Bool × ObjectMetric) := none
  /-- Choose up to one permanent of each listed `CardType` (a multi-type permanent may satisfy
  multiple types; CR 608.2c, e.g. Tragic Arrogance). -/
  onePerType : Array CardType := #[]
  /-- Choose up to one matching card for each listed mana value, then move all chosen cards
  simultaneously (CR 608.2c, e.g. Queen Kayla bin-Kroog: mana values 1, 2, and 3). -/
  onePerManaValue : Array Nat := #[]
  /-- First pick a random player whose matching zone is non-empty, then pick from that player's zone (MB2 Call from the Grave). -/
  randomOwnerZone : Bool := false
  /-- For each player in turn order, `chooser` must choose one matching object controlled by that
  player if able (Unstable Glyphbridge). -/
  onePerPlayer : Bool := false
deriving Inhabited, BEq, HasTextChange

/-- Modifiers applied to objects moved by `Instruction.moveZone` (CR 608.2c / 610.3). -/
structure MoveMods where
  tapped : Bool := false
  attacking : Bool := false
  attackingPlayer? : Option PlayerExpr := none
  goaded : Bool := false
  attachTo? : Option ObjectExpr := none
  attachToPlayer? : Option PlayerExpr := none
  enterCounters : Array (CounterKind × ValueExpr) := #[]
  /-- Conditional entry counters applied when the entering object matches the predicate. -/
  enterCountersIf : Array (ObjectPred × CounterKind × ValueExpr) := #[]
  enterFaceDown : Bool := false
  /-- CR 701.40: Enters face down as a manifested 2/2 creature (can turn face up for its
  mana cost if it's a creature card). -/
  enterAsManifest : Bool := false
  /-- CR 701.58: Enters face down as a cloaked 2/2 creature with ward `{2}` (can turn face up
  for its mana cost if it's a creature card). -/
  enterAsCloak : Bool := false
  /-- CR 701.72: Assimilate the moved card as it enters (Borg artifact creature + +1/+1 counter). -/
  assimilateOnEnter : Bool := false
  /-- CR 701.19: Destroyed permanent(s) can't be regenerated. -/
  cantBeRegenerated : Bool := false
  mayTransformOnEnter : Bool := false
  /-- CR 610.3: exile until the source permanent leaves the battlefield. -/
  exileUntilSourceLeaves : Bool := false
  /-- CR 610.3: exile until the permanent evaluated by `exileUntilLeaves?` leaves the battlefield (Calix, Destiny's Hand). -/
  exileUntilLeaves? : Option ObjectExpr := none
  /-- CR 607: link exiled cards to the source object. -/
  linkToSource : Bool := false
  /-- CR 702.72c: mark exiled permanent(s) as championed by the source permanent. -/
  championExile : Bool := false
  delayedReturn? : Option DelayedReturnSpec := none
  grantPlayPerm? : Option GrantPlayPermSpec := none
  choice? : Option MoveChoiceSpec := none
  shuffleAfter : Bool := false
  /-- Optional entering type modification (e.g. enters as a Food artifact in addition to other types). -/
  enterTypeMod? : Option TypeSetMod := none
  /-- Optional entering color modification (e.g. Necromantic Selection: black in addition to other colors). -/
  enterColorMod? : Option ColorSetMod := none
  /-- Optional predefined-token ability grant on enter (e.g. Food `{2}, {T}, Sacrifice: Gain 3 life`). -/
  enterAsPredefined? : Option PredefinedToken := none
  enterKeywords : Array KeywordAbility := #[]
  /-- Keywords granted to the moved permanent(s) until end of turn (e.g. Break Out). -/
  enterKeywordsUntilEot : Array KeywordAbility := #[]
  enterLoseAllAbilities : Bool := false
  /-- CR 702.62: If exiled card doesn't have suspend, it gains suspend (e.g. Kang Prime, Doom's Time Platform). -/
  grantSuspend : Bool := false
  /-- CR 726: Exile until an opponent becomes the monarch (e.g. Palace Jailer). -/
  exileUntilOpponentBecomesMonarch : Bool := false
  /-- CR 702.84a: If the entering permanent would leave the battlefield, exile it instead
  (unless it is already moving to exile; Unearth). -/
  exileIfWouldLeaveBattlefield : Bool := false
  /-- CR 712.11a: Return/put onto the battlefield transformed (back face up); if the object is not
  a double-faced card, it stays in its previous zone and does not enter the battlefield. -/
  enterTransformed : Bool := false
  /-- If the moved card matches this predicate, it enters tapped and attacking (e.g. Summoner's Grimoire). -/
  enterTappedAndAttackingIf? : Option ObjectPred := none
  /-- Enters attacking the same player/planeswalker/battle as the creature returned to pay this
  ability's cost (CR 702.49c Ninjutsu). -/
  sameDefenderAsCostPaid : Bool := false
  /-- Shuffle into library transformed (back face active in library/hand, MB2 Plant a Sapling). -/
  shuffleTransformed : Bool := false
  /-- Controller may choose whether the entering card enters face up or face down as a 2/2 creature (Deathmist Raptor). -/
  mayEnterFaceDown : Bool := false
  /-- Enters face down as a colorless Forest land with no other types or abilities (CR 708.2, e.g. Yedora, Grave Gardener). -/
  enterFaceDownAsForestLand : Bool := false
  /-- Enters face down as a 2/2 colorless nameless Cyberman artifact creature with no abilities (CR 708.2 / WHO). -/
  enterFaceDownAsCyberman : Bool := false
  /-- Exiling effect's controller may look at the face-down exiled card(s) any time (CR 406.3 / Ugin, the Ineffable). -/
  controllerMayLookAt : Bool := false
  /-- CR 702.170d: Cards exiled by this instruction become plotted (owner may cast them as a sorcery
  on a later turn without paying their mana cost; e.g. Aven Interrupter, Jace Reawakened, Kellan Joins Up, Make Your Own Luck). -/
  becomesPlotted : Bool := false
  /-- CR 702.143: Cards exiled face down by this instruction become foretold (The Foretold Soldier). -/
  becomesForetold : Bool := false
  /-- Returning/entering permanent enters as an Aura with `enchant <slot>` (CR 303.4f, e.g. Harold and Bob, First Numens).
  If no legal permanent matches `slot`, the card remains in its current zone instead of entering. -/
  enterAsEnchant? : Option TargetSlot := none
  /-- Entering creature enters the battlefield blocking the attacking creature evaluated from `blocking?`
  (CR 509.4, e.g. Aetherplasm). -/
  blocking? : Option ObjectExpr := none
  /-- CR 702.55a Haunt: exile this card haunting the creature evaluated from `hauntTarget?`. -/
  hauntTarget? : Option ObjectExpr := none
  /-- CR 702.167a Craft return: returns the self card exiled by this Craft activation transformed
  and records the exiled craft materials on the returned permanent (`status.craftedWith`). -/
  craftReturn : Bool := false
  /-- Returning Auras may only legally enchant creatures (CR 303.4f, e.g. Retether). -/
  onlyEnchantCreatures : Bool := false
deriving Inhabited, BEq, HasTextChange

/-- Delayed cleanup scheduled on tokens created by `CreateOp.tokens` (4 constructors). -/
inductive DelayedTokenAction where
  | sacrificeAtEndStep
  /-- Sacrifice at the beginning of the token/copy's controller's end step (e.g. Mizzix, Replica Rider). -/
  | sacrificeAtYourEndStep
  | sacrificeAtNextUpkeep
  | destroyAtEndStep
  | exileAtEndStep
  | exileAtEndOfCombat
  | sacrificeAtEndOfCombat
  | sacrificeAtEndStepUnless (cond : Condition)
  | exileAtEndStepUnless (cond : Condition)
  /-- Exile these tokens when the creating source permanent leaves the battlefield (Mysterio, Master of Illusion). -/
  | exileWhenSourceLeaves
deriving Inhabited, BEq, HasTextChange

/-- Entry modifiers applied to tokens created by `CreateOp.tokens` (CR 111.3 / 508.4). -/
structure EnterMods where
  tapped : Bool := false
  attacking : Bool := false
  attackingPlayer? : Option PlayerExpr := none
  /-- When true and `attackingPlayer?` is `some p`, the token enters attacking only `p` itself
  (not a planeswalker `p` controls, e.g. Stampede Surfer). -/
  attackingPlayerOnly : Bool := false
  /-- Token must attack `player` this turn if able (CR 508.1d, e.g. Encore, Furygale Flocking). -/
  mustAttackPlayer? : Option PlayerExpr := none
  /-- Token attacks this combat if able (CR 508.1d, e.g. Legion Warboss). -/
  attacksThisCombatIfAble : Bool := false
  /-- Link created tokens to objects evaluated from `expr` via `linkedObjects` (CR 607, e.g. Hofri Ghostforge). -/
  linkObjects? : Option ObjectExpr := none
  /-- Append created token IDs onto the creating source permanent's `linkedObjects` (CR 607, Faerie Artisans). -/
  linkCreatedToSource : Bool := false
  goaded : Bool := false
  goadIndefinitely : Bool := false
  attachTo? : Option ObjectExpr := none
  attachToPlayer? : Option PlayerExpr := none
  counters : Array (CounterKind × ValueExpr) := #[]
  grantKeywordsUntilEot : Array KeywordAbility := #[]
  /-- Non-copiable indefinite keyword grants on created tokens (CR 611.2a / 707.2, e.g. Helm of the Host). -/
  grantKeywordsIndefinite : Array KeywordAbility := #[]
  delayedAction? : Option DelayedTokenAction := none
  /-- When true and creating a `.copyOf`, prompt controller to choose one object from the evaluated copy sources (e.g. Twilight Diviner). -/
  chooseOneCopySource : Bool := false
  /-- When true and creating a `.copyOf`, create `count` token copies of *each* object in the evaluated copy sources simultaneously (e.g. March of Progress overloaded). -/
  copyEachSource : Bool := false
  /-- True when the token is created by resolving an Embalm ability (CR 702.128a; Vizier of Many Faces). -/
  isEmbalmed : Bool := false
  /-- Token enters the battlefield blocking the attacking creature evaluated from `blocking?`
  (CR 509.4, e.g. Brimaz, King of Oreskos). -/
  blocking? : Option ObjectExpr := none
  /-- Controller chooses a custom name for the created token (MB2 A Girl and Her Dogs). -/
  chooseName : Bool := false
  /-- True when created via the CR 701.16 `investigate` keyword action (distinguishes
  investigating from direct Clue creation for `Erdwal Illuminator` and CR 701.16 rulings). -/
  isInvestigate : Bool := false
deriving Inhabited, BEq, HasTextChange

/-- Damage recipient expression for `DamageOp.deal` (CR 120). -/
inductive RecipientExpr where
  | objects (objs : ObjectExpr)
  | players (who : PlayerExpr)
  /-- Any announced target at slot `slot` (creature, planeswalker, battle, or player; CR 115.4). -/
  | targetSlot (slot : Nat := 0)
  /-- Both matching objects and matching players simultaneously. -/
  | both (objs : ObjectExpr) (players : PlayerExpr)
  /-- Controller chooses at resolution either player `who` or a planeswalker `who` controls
  (CR 608.2d, e.g. Vial Smasher the Fierce). -/
  | playerOrControlledPlaneswalker (who : PlayerExpr)
  /-- The player or planeswalker that `obj` is attacking (or was attacking per LKI, e.g. Myr Battlesphere). -/
  | defendingTargetOf (obj : ObjectExpr)
  /-- Controller chooses a creature or player at resolution without targeting (e.g. Comet, Stellar Pup). -/
  | chosenCreatureOrPlayer
  /-- All announced targets across slots. -/
  | allTargets
deriving Inhabited, BEq, HasTextChange

/-- Modifier flags for `DamageOp.deal` (CR 120 / 601.2d). -/
structure DamageFlags where
  divided : Bool := false
  /-- Damage divided evenly, rounded down, among legal targets at resolution (CR 608.2c, e.g. Fireball). -/
  dividedEvenly : Bool := false
  trackExcess : Bool := false
  /-- CR 120.4a: Excess damage beyond lethal is dealt to that creature's controller instead (e.g. Ravenous Tyrannosaurus). -/
  excessToController : Bool := false
  cantBePrevented : Bool := false
deriving DecidableEq, Inhabited, BEq

/-- Damage actions aligned with `RulesEvent.damage` (CR 120 / 701.14; 3 constructors). -/
inductive DamageOp where
  | deal (source : ObjectExpr) (to : RecipientExpr) (amount : ValueExpr)
      (flags : DamageFlags := {})
  /-- Simultaneous multi-branch conditional damage (CR 120.4 / Firespout): evaluate every
  branch's condition, recipients, and damage amount up front, then deal all applicable damage
  in a single simultaneous batch. -/
  | dealConditional (source : ObjectExpr)
      (branches : Array (Condition × RecipientExpr × ValueExpr))
  | fight (a b : ObjectExpr) (oneWay : Bool := false) (useToughness : Bool := false)
  /-- Simultaneous 1-to-1 paired fights between objects in `sideA` and distinct objects in `sideB`
  (CR 701.14, e.g. Ezuri's Predation). Extra objects on either side do not fight. -/
  | pairFights (sideA sideB : ObjectExpr)
  /-- Each creature in `sources` simultaneously deals damage equal to its power to `to`
  (CR 120.4, e.g. Master of the Wild Hunt). -/
  | eachDealsPowerTo (sources : ObjectExpr) (to : RecipientExpr)
  /-- `source` deals `amount` damage divided as `chooser` chooses among any number of objects in
  `candidates` at resolution time (CR 120 / 608.2d, e.g. Master of the Wild Hunt). -/
  | dealDividedAtResolution (source : ObjectExpr) (chooser : PlayerExpr)
      (candidates : ObjectExpr) (amount : ValueExpr)
deriving Inhabited, BEq, HasTextChange

/-- Life actions aligned with `RulesEvent.life` (CR 119; 3 constructors). -/
inductive LifeOp where
  | gain (who : PlayerExpr) (amount : ValueExpr)
  | lose (who : PlayerExpr) (amount : ValueExpr)
  | set (who : PlayerExpr) (amount : ValueExpr)
  /-- CR 701.10 / 119.8: Exchange `who`'s life total with `obj`'s toughness (e.g. Tree of Perdition). -/
  | exchangeWithToughness (who : PlayerExpr) (obj : ObjectExpr)
  /-- CR 701.12c / 119.7–119.8: Exchange life totals between `a` and `b` (e.g. Mister Negative). -/
  | exchangePlayers (a b : PlayerExpr)
  /-- CR 119.5 / Gatherer ruling 9193: Redistribute any number of players' life totals
  (each affected player gains or loses the difference; e.g. You Live Only Because I Will It). -/
  | redistribute
deriving Inhabited, BEq, HasTextChange

/-- Counter modification mode for `PermanentOp.modifyCounters` (CR 122; 9 constructors). -/
inductive CounterModifyMode where
  | put (kind : CounterKind) (count : ValueExpr) (upTo : Bool := false)
  | distribute (kind : CounterKind) (count : ValueExpr) (upTo : Bool := false)
  | remove (kind? : Option CounterKind) (count : ExprCountRange) (allCounters : Bool := false)
      (leaveCount : Nat := 0)
  | moveAll (fromObj : ObjectExpr) (kind? : Option CounterKind := none)
  | moveOne (fromObj : ObjectExpr) (kind : CounterKind)
  /-- Move a counter of controller's choice from `fromObj` onto recipient (CR 122.5, e.g. Nesting Grounds). -/
  | moveAnyOne (fromObj : ObjectExpr)
  /-- Remove any number (or up to `maxCount?`) of counters (optionally restricted to `kind?`)
  from among matching permanents on the battlefield (e.g. Eventide's Shadow, Sensational Spider-Man). -/
  | removeAnyAmong (kind? : Option CounterKind := none) (maxCount? : Option ValueExpr := none)
      (exactCount : Bool := false)
  | moveCount (fromObj : ObjectExpr) (kind : CounterKind) (count : ValueExpr)
  /-- Controller may move any number of counters (or one or more when `minOne := true`,
  Goldberry, River-Daughter; of `kind`, or of any kind(s) when `kind? := none`)
  from `fromObj` onto targets/other permanents (Forgotten Ancient, Resourceful Defense). -/
  | moveAnyNumber (fromObj : ObjectExpr) (kind? : Option CounterKind := none) (minOne : Bool := false)
  /-- Move one counter of each kind present on `fromObj` that is not on the recipient onto the
  recipient (Goldberry, River-Daughter). -/
  | moveOneOfEachMissingKind (fromObj : ObjectExpr)
  | copyFromLki (fromObj : ObjectExpr)
  | copyMissingKeywords (fromObj : ObjectExpr)
  | double (kind? : Option CounterKind := none)
  | putAnotherOfChosen
  /-- Put counters matching the triggering counter-placement event onto recipients.
  When `onePerKind := false` (default), puts the same number and kind of counters;
  when `onePerKind := true` (Aragorn, Company Leader), puts one counter of each of those kinds. -/
  | putEventCounters (onePerKind : Bool := false)
  /-- Controller chooses one counter kind from `kinds` and puts one counter of that kind on each recipient (e.g. Reluctant Role Model). -/
  | putChoiceOf (kinds : Array CounterKind)
deriving Inhabited, BEq, HasTextChange

/-- Direction of an effect-driven Room door lock/unlock instruction (CR 709.5f–g). -/
inductive DoorChangeMode where
  | unlock
  | lock
  | lockOrUnlock
deriving DecidableEq, Inhabited, BEq

/-- Permanent-state actions aligned with `RulesEvent.permanent` (CR 701; 13 constructors). -/
inductive PermanentOp where
  | setTapped (objs : ObjectExpr) (tapped : Bool) (choice? : Option MoveChoiceSpec := none)
  /-- Controller chooses whether to tap or untap matching permanent(s) (e.g. Rejoinder). -/
  | tapOrUntap (objs : ObjectExpr)
  | modifyCounters (mode : CounterModifyMode) (objs : ObjectExpr)
      (choice? : Option MoveChoiceSpec := none)
  | attach (attachment : ObjectExpr) (toObj : ObjectExpr) (chooseFromPool : Bool := false)
  /-- CR 701.3d: Unattach matching permanent(s) from whatever they are attached to. -/
  | unattach (objs : ObjectExpr)
  /-- CR 701.42 / 713: Exile this permanent and a partner permanent matching `partnerPred`
  that you both own and control, then meld them into `result` (entering tapped and/or
  attacking when set, e.g. Mishra, Claimed by Gix). -/
  | meld (partnerPred : ObjectPred) (result : NamedMeldCard)
      (tapped : Bool := false) (attacking : Bool := false)
  /-- CR 303.4d / 701.3: Attach a player-enchanting Aura to player `who` (optionally chosen at random). -/
  | attachToPlayer (attachment : ObjectExpr) (who : PlayerExpr) (atRandom : Bool := false)
  | transform (objs : ObjectExpr)
  | turnFaceUp (objs : ObjectExpr) (choice? : Option MoveChoiceSpec := none)
  /-- CR 708.2: Turn matching permanent(s) face down (each becomes a 2/2 colorless nameless
  typeless creature with no abilities, or a 2/2 Cyberman artifact creature when `asCyberman := true`;
  e.g. Obscuring Aether, Cyber Conversion). -/
  | turnFaceDown (objs : ObjectExpr) (asCyberman : Bool := false)
  | phaseOut (objs : ObjectExpr) (untilPlayerNextTurn? : Option PlayerExpr := none)
      (untilSourceLeaves : Bool := false) (untilPlaneswalk : Bool := false)
  /-- CR 702.26: Immediately phase in matching phased-out permanent(s) (The Pandorica, The Doctor's Childhood Barn). -/
  | phaseIn (objs : ObjectExpr)
  /-- Choose a counter on each matching permanent or suspended card; remove it and/or put another
  of that kind on it (Clockspinning, The Caves of Androzani). -/
  | chooseCounterModify (objs : ObjectExpr) (allowRemove : Bool := true)
      (allowAdd : Bool := true) (optional : Bool := false)
  /-- Put existing battlefield creature(s) into combat attacking `defending` (not declared as attackers;
  CR 508.4 / Midnight Crusader Shuttle). -/
  | setAttacking (objs : ObjectExpr) (defending : PlayerExpr)
  | setDesignation (objs : ObjectExpr) (tag : PermanentDesignationTag) (value : Bool := true)
  /-- CR 506.4: Remove matching permanents from combat. -/
  | removeFromCombat (objs : ObjectExpr)
  /-- Record the `ManaType` spent on the current activation cost on `obj` (Jeweled Amulet). -/
  | noteActivationManaType (obj : ObjectExpr)
  /-- CR 701.72: Assimilate permanent(s) or permanent card(s) (put onto battlefield /
  gain control with a +1/+1 counter; becomes a Borg artifact creature). When
  `linkToSource := true`, links assimilated object(s) to the source (CR 607). -/
  | assimilate (objs : ObjectExpr) (choice? : Option MoveChoiceSpec := none)
      (linkToSource : Bool := false)
  /-- CR 506.3b / 508.1b: Reselect which player or permanent each attacking creature
  in `objs` is attacking (ignoring attack requirements, restrictions, and costs). -/
  | reselectAttackTarget (objs : ObjectExpr) (optional : Bool := true)
  /-- CR 506.3b: Change the attack target of each attacking creature in `attackers` so it is now
  attacking `targetPlayer` (ignoring attack requirements, restrictions, and costs; does not
  re-trigger attack triggers; e.g. Portal Manipulator). -/
  | setAttackTarget (attackers : ObjectExpr) (targetPlayer : PlayerExpr)
  /-- For each keyword tag in `keywords`, if any permanent in `fromScope` has a matching
  keyword, grant all concrete matching keywords to `toObjs` for `duration`. -/
  | shareKeywords (fromScope : ObjectFilter) (toObjs : ObjectExpr)
      (keywords : Array KeywordTag) (duration : DurationExpr := .untilEndOfTurn)
  /-- CR 701.37: Monstrosity N — if this creature isn't monstrous, put N +1/+1 counters on it
  and it becomes monstrous. -/
  | monstrosity (objs : ObjectExpr) (n : ValueExpr)
  /-- CR 701.19: Regenerate matching permanent(s) (creates a one-shot regeneration shield until EOT). -/
  | regenerate (objs : ObjectExpr)
  /-- CR 701.35a: Detain matching permanent(s) — until your next turn, they can't attack or block
  and their activated abilities can't be activated. -/
  | detain (objs : ObjectExpr)
  /-- CR 702.100a–b: Put a +1/+1 counter on `obj` as the result of its evolve ability
  resolving; emits `PermanentEvent.evolved` if one or more +1/+1 counters are actually put on it. -/
  | evolve (obj : ObjectExpr)
  /-- CR 702.149a / 702.149c: Put a +1/+1 counter on `obj` as the result of its training ability
  resolving; emits `PermanentEvent.trained` if one or more +1/+1 counters are actually put on it. -/
  | train (obj : ObjectExpr)
  /-- CR 702.134a: Put a +1/+1 counter on `target` as the result of a mentor ability resolving;
  emits `PermanentEvent.mentored` for `(source, target)` so `"whenever ... mentors a creature"`
  triggers fire (e.g. Aegis of the Legion). -/
  | mentor (target : ObjectExpr)
  /-- CR 701.66a–b: Earthbend `counters` — target land you control becomes a 0/0 land creature with
  haste in addition to its other types, put `counters` +1/+1 counters on it, create a delayed
  trigger returning it tapped when it dies or is exiled, and record an earthbend event. -/
  | earthbend (land : ObjectExpr) (counters : ValueExpr)
  /-- CR 702.24a: Cumulative upkeep — put an age counter on this permanent, then controller may
  pay `cost` for each age counter on it; if they don't, sacrifice it. -/
  | cumulativeUpkeep (cost : CostSpec)
  /-- CR 701.63a–b: Endure `amount` — permanent's controller chooses to put `amount` `+1/+1`
  counters on it or create an `amount`/`amount` white Spirit creature token; if counters can't be
  put on it (e.g. left the battlefield or counter-prevention), create the Spirit token instead. -/
  | endure (objs : ObjectExpr) (amount : ValueExpr)
  /-- For each color (W, U, B, R, G), put a `kind` counter on a permanent you control matching
  `pred` of that color (non-targeting choice); if `winIfDistinctCount? := some n`, you win the game
  if you put counters on at least `n` distinct permanents this way (Call the Spirit Dragons). -/
  | putCounterPerColor (pred : ObjectPred) (kind : CounterKind) (winIfDistinctCount? : Option Nat := none)
  /-- CR 702.110a: Exploit — you may sacrifice a creature (including this creature itself);
  if a creature is sacrificed this way, emits `PermanentEvent.exploited`. -/
  | exploit
  /-- CR 702.95a: Soulbond — you may pair this creature with another unpaired creature you control
  (or with `partner` when `partner? := some partner`). -/
  | pairSoulbond (partner? : Option ObjectExpr := none)
  /-- MB2 Indicate: target permanent(s) without further effect. -/
  | indicate (objs : ObjectExpr)
  /-- MB2 Champion of the Hareish: write one of `obj`'s creature types onto controller's buddy list. -/
  | writeTypeToBuddyList (obj : ObjectExpr)
  /-- CR 509.1h / MB2 Noble Ox: each attacking creature in `attackers` becomes blocked by `blocker`. -/
  | becomeBlockedBy (attackers : ObjectExpr) (blocker : ObjectExpr)
  /-- MB2 Immersturm Battlefield: host `creature` at Realm `realm`. -/
  | hostAtRealm (creature : ObjectExpr) (realm : ObjectExpr)
  /-- MB2 Arcanum Things: exchange `equip` with an Equipment card in controller's hand, preserving attachment. -/
  | swapEquipmentWithHand (equip : ObjectExpr)
  /-- CR 702.65a–b (Aura swap): optionally exchange `aura` on the battlefield with an Aura card in
  controller's hand, preserving attachment (CR 701.12e) or choosing a legal host if unattached
  (CR 303.4f). Has no effect if either half of the exchange can't be completed. -/
  | swapAuraWithHand (aura : ObjectExpr)
  /-- Cause spell `spell` to enter the battlefield with additional `counters` (1 of each when
  `count? := none`, or `n` of each when `count? := some n`; e.g. Tenacious Pup, Communal Brewing). -/
  | spellEntersWithCounters (spell : ObjectExpr) (counters : Array CounterKind)
      (count? : Option ValueExpr := none)
  /-- CR 709.5f–g: Lock, unlock, or lock/unlock a door of matching Room permanent(s). -/
  | changeRoomDoor (objs : ObjectExpr) (mode : DoorChangeMode)
  /-- CR 708.5 / 708.8: Reveal face-down permanent(s) in `objs`; if a printed creature card (when `creatureCardOnly`),
  controller may turn it face up (e.g. Hauntwoods Shrieker). -/
  | revealAndMayTurnFaceUp (objs : ObjectExpr) (creatureCardOnly : Bool := true)
  /-- CR 122.1: Remove all counters from the permanent or player targeted at `slot` (e.g. Mutated Cultist).
  Binds `stepMetric .countersChanged` to the total number of counters removed. -/
  | removeAllCountersFromTarget (slot : Nat := 0)
  /-- CR 122.1: Remove `count` counters (optionally of `kind?`) from the permanent or player
  targeted at `slot` (e.g. Etched Slith: `"remove a counter from another target permanent or opponent"`). -/
  | removeCountersFromTarget (slot : Nat := 0) (kind? : Option CounterKind := none)
      (count : ExprCountRange := .exact (.const 1))
  /-- CR 303.4 / 701.3: Attach `aura` (which must be attached to a permanent) to another legal
  permanent controlled by the current enchanted permanent's controller (Simic Guildmage). -/
  | moveAuraToAnotherSameController (aura : ObjectExpr)
  /-- CR 701.69a: Heal marked damage already dealt to matching battlefield permanent(s).
  When `amount? = none`, removes all marked damage (e.g., `"All damage already dealt to target
  creature is healed"` or `"Heal all damage marked on target creature"`); when `amount? = some v`,
  removes up to `v` marked damage (clamped at `0`). When `passive = true`, attributes removal to
  each permanent's controller (`"is healed"`, CR 701.69a). -/
  | healDamage (objs : ObjectExpr) (amount? : Option ValueExpr := none) (passive : Bool := false)
  /-- CR 701.43a–c: One-shot exert instruction (`"Exert <objs>"` or `"<who> exerts <objs>"`).
  Each matching phased-in battlefield permanent is exerted by the spell/ability's controller
  (when `actor? = none`) or by each living player matching `actor?` (so it won't untap during
  that player's next untap step), even if it is untapped or has already been exerted this turn.
  Objects not on the battlefield can't be exerted (CR 701.43c). -/
  | exert (objs : ObjectExpr) (actor? : Option PlayerExpr := none)
deriving Inhabited, BEq, HasTextChange

/-- Card source inspected by `PlayerOp.inspectLibrary`. -/
inductive InspectSource where
  | topCards (who : PlayerExpr) (count : ValueExpr) (reveal : Bool := false)
  | revealUntil (who : PlayerExpr) (matchPred : ObjectPred)
      (matchCount : ValueExpr := .const 1) (exileWhileRevealing : Bool := false)
  /-- Exile cards from the top of `who`'s library until cards with total mana value ≥ `minTotalMv`
  have been exiled (e.g. Improvisation Capstone). -/
  | exileUntilTotalMv (who : PlayerExpr) (minTotalMv : ValueExpr)
  | millCards (who : PlayerExpr) (count : ValueExpr)
  | allButBottom (who : PlayerExpr) (keepCount : Nat := 1)
  /-- As many times as `who` chooses, exile the top card of their library (Dance with Calamity). -/
  | exileAsManyAsYouChoose (who : PlayerExpr)
  | outsideTheGame (who : PlayerExpr) (count : Nat)
  /-- Reveal cards from `who`'s sideboard at random until a card matching `matchPred` is revealed (MB2 Wormhole Warp). -/
  | revealSideboardRandomUntil (who : PlayerExpr) (matchPred : ObjectPred)
deriving Inhabited, BEq, HasTextChange

/-- Where unchosen cards from `PlayerOp.inspectLibrary` go (8 constructors). -/
inductive RestPlacement where
  | leaveInPlace
  | topAnyOrder
  | bottomRandom
  | bottomAnyOrder
  | hand
  | graveyard
  | optionalGraveyard
  | optionalBottom
  | exile
  | shuffleIntoLibrary
deriving DecidableEq, Inhabited, BEq

/-- What happens to inspected cards in `PlayerOp.inspectLibrary` (6 constructors). -/
inductive InspectAction where
  /-- Choose matching cards from the inspected set and move them to `dest`.
  When `splitDest? := some (splitPred, d2, m2)`, taken cards matching `splitPred` move to `d2`
  with `m2` first, and remaining taken cards move to `dest` with `mods` (e.g. Zimone's Experiment). -/
  | takeMatching (filter : ObjectPred) (count : ExprCountRange) (dest : DestZoneSpec)
      (mods : MoveMods := {}) (revealTaken : Bool := false) (atRandom : Bool := false)
      (secondTake? : Option (ObjectPred × ExprCountRange × DestZoneSpec × MoveMods) := none)
      (splitDest? : Option (ObjectPred × DestZoneSpec × MoveMods) := none)
      (groupConstraint? : Option GroupTargetConstraint := none)
      (attachEquipmentTo? : Option ObjectPred := none)
      -- Optional alternative destination offered when `cond` holds; if declined or `cond` is false,
      -- the taken card goes to `dest` instead (e.g. Whiskervale Forerunner).
      (altDestIf? : Option (Condition × DestZoneSpec × MoveMods) := none)
      -- When true, `splitDest?` is optional ("you may put it onto the battlefield... If you didn't, put it into your hand", e.g. Break Out).
      (splitDestOptional : Bool := false)
  /-- Sequentially pick one remaining inspected card for each `(dest, mods)` in order
  (e.g. Expressive Iteration, Memories Returning). When `byChosenOpponent[i]? == some true`,
  an opponent chosen by the controller makes that pick. -/
  | sequentialPicks (picks : Array (DestZoneSpec × MoveMods)) (byChosenOpponent : Array Bool := #[])
  /-- Split inspected cards into piles (`Fact or Fiction`, `Riddles in the Dark`, `Curator of Destinies`).
  When `faceDownAndFaceUp := true`, separates into a face-down pile and a face-up pile. -/
  | splitIntoPiles (splitter : PlayerExpr) (chooser : PlayerExpr) (pileCount : Nat := 2)
      (chosenDest : DestZoneSpec) (otherDest : DestZoneSpec)
      (faceDownAndFaceUp : Bool := false)
  /-- Exile top `countEach` face-down and top `countEach` face-up piles; `chooser` picks one pile
  to move to `chosenDest`; controller looks at the other pile, may cast via `otherCastPerm`,
  and puts the rest into `otherRestDest` (e.g. Abstract Performance). -/
  | faceDownFaceUpPiles (countEach : ValueExpr) (chooser : PlayerExpr)
      (chosenDest : DestZoneSpec) (otherCastPerm : GrantPlayPermSpec) (otherRestDest : DestZoneSpec)
  /-- `chooser` chooses one card from among the inspected/exiled cards to exclude, then controller
  may cast spells from among the remaining cards via `castPerm` (e.g. Plargg and Nassari). -/
  | excludeOneThenCast (chooser : PlayerExpr) (castPerm : GrantPlayPermSpec)
  /-- Put matched cards onto the battlefield and distribute one under each opponent's control. -/
  | distributeEachOpponent (dest : DestZoneSpec) (mods : MoveMods := {})
  /-- Move all inspected cards matching `filter` to `dest` with `mods`. -/
  | moveAll (dest : DestZoneSpec) (mods : MoveMods := {}) (filter : ObjectPred := .anyObject)
  /-- For each color among permanents you control, you may exile a revealed card of that color,
  then grant `castPerm` to the exiled cards (Sanar, Innovative First-Year). -/
  | exileOnePerControlledColor (castPerm : GrantPlayPermSpec)
  /-- For each card type (or each card type among `onlyTypesOf?`, e.g. Hurkyl, Master Wizard),
  you may put a card of that type from among the revealed cards into `dest` (Atraxa, Grand Unifier;
  multi-type cards may be chosen for any one of their types). -/
  | takeOnePerCardType (dest : DestZoneSpec := .hand .controller)
      (onlyTypesOf? : Option ObjectExpr := none)
  /-- For each two-color pair (WU, UB, BR, RG, GW, WB, UR, BG, RW, GU), choose up to one card
  that's exactly those two colors from among the revealed cards and put them into `dest`
  (Niv-Mizzet Reborn). -/
  | takeOnePerExactColorPair (dest : DestZoneSpec := .hand .controller)
  /-- Just look/reveal (subsequent `.bind` inspects `stepObjects`). -/
  | none
deriving Inhabited, BEq, HasTextChange

/-- Declarative library/mill/wish inspection specification unifying look-at-top,
reveal-until, mill-then-put, pile-splitting, and sideboard wishes. -/
structure InspectLibrarySpec where
  source : InspectSource
  action : InspectAction
  rest : RestPlacement := .bottomRandom
  chooser : PlayerExpr := .you
deriving Inhabited, BEq, HasTextChange

/-- Declarative library (or library + graveyard/hand) search specification (CR 701.23). -/
structure SearchLibrarySpec where
  searcher : PlayerExpr := .you
  zones : ZoneSetSpec := .yourLibrary
  filter : ObjectPred := .anyObject
  count : ExprCountRange := .upTo (.const 1)
  groupConstraint? : Option GroupTargetConstraint := none
  dest : DestZoneSpec := .hand .controller
  mods : MoveMods := {}
  /-- Optional split destination for a second found card (e.g. one to battlefield tapped, one to hand). -/
  secondDest? : Option (DestZoneSpec × MoveMods) := none
  /-- Number of found cards routed to `dest` before spilling remaining found cards to `secondDest?`
  (defaults to `1`, e.g. Cultivate; `2` on Viewpoint Synchronization). -/
  firstDestCount : Nat := 1
  /-- Optional alternative destination for the found card (player chooses between `dest` and `altDest?`,
  e.g. Dina's Guidance "into your hand or graveyard", or gated by `altDestIf?` on Scholar of New Horizons). -/
  altDest? : Option (DestZoneSpec × MoveMods) := none
  /-- Optional condition gating whether `altDest?` may be chosen (e.g. Scholar of New Horizons). -/
  altDestIf? : Option Condition := none
  reveal : Bool := true
  shuffle : Bool := true
  /-- Exile all unchosen cards from the searched zones (e.g. Doomsday). -/
  exileRest : Bool := false
  /-- Optional condition checked after entering tapped to untap the found card. -/
  untapIf? : Option Condition := none
  /-- Optional opponent-choice split after revealing searched cards (e.g. Turtles Forever:
  an opponent chooses `n` of the revealed cards to put into controller's hand; the rest
  are shuffled into controller's library). -/
  oppChooseToHand? : Option (PlayerExpr × Nat) := none
  /-- Optional extra object(s) (such as a previously exiled nontoken card) put into `dest`
  simultaneously with the searched card(s) in a single batch (e.g. Sword of Hearth and Home). -/
  alsoPutToDest? : Option ObjectExpr := none
  /-- Optional conditional override destination: when `cond` holds and a found card matches `pred`,
  put it into `dest2` with `mods2` instead of `dest` (e.g. Celestial Reunion). -/
  conditionalDest? : Option (Condition × ObjectPred × DestZoneSpec × MoveMods) := none
  /-- Optional second predicate for dual-card library searches ("search your library for a
  `<filter>` card and a `<secondFilter>` card", e.g. Aang's Journey kicked). -/
  secondFilter? : Option ObjectPred := none
  /-- Optional extra per-slot predicates for multi-card searches of 3+ distinct categories
  (e.g. Lotuslight Dancers: a black card, a green card, and a blue card). -/
  extraFilters : Array ObjectPred := #[]
  /-- Optional destination override for cards chosen by opponent in `oppChooseToHand?`: when
  `some (chosenDest, chosenMods)`, the opponent's chosen cards move to `chosenDest` and the
  remaining found cards move to `dest` with `mods` (e.g. Elemental Teachings). -/
  oppChooseDest? : Option (DestZoneSpec × MoveMods) := none
  /-- Optional non-targeting attachment predicate applied after putting found Equipment/Aura onto
  the battlefield (CR 701.3 / 301.5 / Stonehewer Giant rulings 13145, 13202: controller chooses
  a legal permanent matching this predicate to attach it to, or leaves it unattached if none). -/
  attachToMatching? : Option ObjectPred := none
  /-- True when searching the library is mandatory alongside hand/graveyard ("graveyard, hand,
  and library ... then that player shuffles", CR 701.23, e.g. Surgical Extraction, Pick the Brain,
  Invasive Surgery) rather than optional ("hand and/or library ... If you search your library this
  way, shuffle"). -/
  mandatoryLibrary : Bool := false
deriving Inhabited, BEq, HasTextChange

/-- Player status/designation granted by `PlayerOp.setStatus` (4 constructors). -/
inductive PlayerStatusKind where
  | designation (d : PlayerDesignation)
  | monarch
  | winGame
  | loseGame
deriving DecidableEq, Inhabited, BEq

/-- Resolution-time choice bound into `stepEnv` via `Instruction.bind`. -/
inductive ResolutionChoiceKind where
  | creatureType (excluded : Array CardSubtype := #[])
  | color
  | colorOrColorless
  | oddOrEven
  | keyword (options : Array KeywordAbility) (recipient? : Option ObjectExpr := none)
      (atRandom : Bool := false)
  | playerWithMostLife
  | cardName
  | landCardName
  | opponent
  | player
  /-- Choose two distinct players as this permanent enters (CR 614.12, Sower of Discord). -/
  | twoPlayers
  | opponentAtRandom (pred : PlayerPred := .any)
  | playerAtRandom (pred : PlayerPred := .any)
  /-- Choose a creature card name (recording it on the source permanent when `recordOnSource := true`, Day of the Moon). -/
  | creatureCardName (recordOnSource : Bool := true)
  | numberRange (lo hi : Nat)
  | nonbasicLandType
  /-- Choose a basic land type (Plains, Island, Swamp, Mountain, or Forest; e.g. Elsewhere Flask). -/
  | basicLandType
  /-- Choose a card type (restricted to `options` when non-empty; e.g. Winding Way: creature or land). -/
  | cardType (options : Array CardType := #[])
  /-- Choose land or nonland (Abundant Harvest). -/
  | landOrNonland
  /-- Choose a planeswalker type (Leori, Sparktouched Hunter). -/
  | planeswalkerType
  /-- Choose left or right (Teyo, Geometric Tactician). -/
  | leftOrRight
deriving Inhabited, BEq, HasTextChange

/-- Player actions aligned with `RulesEvent.player` (CR 106 / 121 / 701 / 705 / 706 / 726). -/
inductive PlayerOp where
  | drawCards (who : PlayerExpr) (amount : ValueExpr) (upTo : Bool := false) (revealDrawn : Bool := false)
  | scry (who : PlayerExpr) (amount : ValueExpr)
  | surveil (who : PlayerExpr) (amount : ValueExpr)
  /-- CR 701.29a: `who` looks at the top `amount` cards of an opponent's library, then
  puts any number of them on the bottom of that library in any order and the rest on top
  in any order. -/
  | fateseal (who : PlayerExpr) (amount : ValueExpr)
  | inspectLibrary (spec : InspectLibrarySpec)
  | searchLibrary (spec : SearchLibrarySpec)
  | reveal (who : PlayerExpr) (objs : ObjectExpr) (count? : Option ExprCountRange := none)
      (atRandom : Bool := false) (lookOnly : Bool := false)
  | shuffle (who : PlayerExpr)
  | addMana (who : PlayerExpr) (spec : ManaProductionSpec)
  /-- Matching players lose all unspent mana (CR 106.4, e.g. Power Sink). When
  `transferTo?` is `some dst`, `dst` adds the exact mana lost this way with all
  producer provenance, spending restrictions, and additional effects unchanged
  (CR 106.13, e.g. Drain Power). -/
  | emptyManaPool (who : PlayerExpr) (transferTo? : Option PlayerExpr := none)
  | proliferate (who : PlayerExpr) (times : ValueExpr := .const 1)
      (targetOnly? : Option ObjectExpr := none)
  /-- CR 701.56a: `who` time travels `times` time(s) — choosing any number of permanents they
  control with one or more time counters on them and/or suspended cards they own in exile with
  one or more time counters on them and, for each of those objects, putting a time counter on
  it or removing a time counter from it. -/
  | timeTravel (who : PlayerExpr) (times : ValueExpr := .const 1)
  /-- CR 701.48a: `who` learns `times` time(s) — each time, `who` may discard a card to draw
  a card; if they didn't discard a card, they may reveal a Lesson card they own from outside
  the game and put it into their hand. -/
  | learn (who : PlayerExpr := .you) (times : ValueExpr := .const 1)
  | temptWithRing (who : PlayerExpr)
  | explore (objs : ObjectExpr) (times : ValueExpr := .const 1)
  | amass (who : PlayerExpr) (subtype : CardSubtype) (amount : ValueExpr)
  | connive (objs : ObjectExpr) (amount : ValueExpr := .const 1)
  | empowerPlaneswalker (subtype : CardSubtype) (amount : ValueExpr)
  | discover (who : PlayerExpr) (amount : ValueExpr)
  | setStatus (who : PlayerExpr) (kind : PlayerStatusKind)
      (condition? : Option Condition := none)
  | choose (who : PlayerExpr) (kind : ResolutionChoiceKind)
  /-- Give `amount` counters of `kind` to each player evaluated from `who` (CR 122.1). -/
  | giveCounters (who : PlayerExpr) (kind : CounterKind) (amount : ValueExpr)
  /-- Remove all counters (or all counters of `kind`) from each player evaluated from `who` (CR 122.1, e.g. Final Act). -/
  | removeCounters (who : PlayerExpr) (kind? : Option CounterKind := none)
  /-- Double the number of each kind of counter (or of `kind`) on each player evaluated from `who`
  (CR 122.1 / 701.10, e.g. Aetheric Amplifier). -/
  | doubleCounters (who : PlayerExpr) (kind? : Option CounterKind := none)
  /-- Each player matching `bidders` secretly chooses a number 0 or greater; numbers are
  revealed. When `trackAllExtremes := false`, controller chooses one bidder tied for the
  highest number (`stepPlayers` = winner, `stepMetric .chosenNumber` = highest bid).
  When `trackAllExtremes := true` (Wheel of Misfortune), `stepPlayers` = all players who
  chose the highest number, `stepSecondaryPlayers` = all players who did not choose the
  lowest number, and `stepMetric .chosenNumber` = highest bid. -/
  | secretNumberBid (bidders : PlayerFilter) (trackAllExtremes : Bool := false)
  /-- CR 705.2: `who` flips `count` coin(s) (binds `stepSucceeded := won` for 1 coin, and
  `stepMetric .headsCount` for the number of heads/wins across all flips). When `uncalled := true`
  (CR 705.2 / Ral Zarek), no player calls the flips so nobody wins or loses them. -/
  | flipCoin (who : PlayerExpr) (count : ValueExpr := .const 1) (uncalled : Bool := false)
  /-- CR 705.2: Controller flips a coin for each live object in `objs` without priority between flips,
  binding `stepObjects` to those whose coin came up heads (when `keepHeads := true`) or tails
  (when `keepHeads := false`, e.g. Rakdos, the Showstopper). -/
  | flipCoinForEach (objs : ObjectExpr) (keepHeads : Bool := false)
  /-- CR 706.1a: `who` rolls `count` `sides`-sided dice (binds `stepMetric .dieResult`,
  `stepMetric .oddCount`, and `stepMetric .evenCount`). -/
  | rollDie (who : PlayerExpr) (sides : Nat := 6) (count : ValueExpr := .const 1)
  /-- CR 701.68a: `who` blights `amount` (puts `amount` `-1 / -1` counters on a creature they control;
  binds the chosen creature into `stepObjects`). -/
  | blight (who : PlayerExpr) (amount : ValueExpr)
  /-- CR 701.39a: `who` bolsters `amount` (chooses a creature they control with the least
  toughness or tied for least toughness among creatures they control and puts `amount`
  `+1 / +1` counters on that creature; binds the chosen creature(s) into `stepObjects`). -/
  | bolster (who : PlayerExpr) (amount : ValueExpr)
  /-- Non-targeted resolution choice of `count` objects from `objs` by `chooser`
  (binds chosen objects into `stepObjects`; when `linkToSource := true`, stores chosen IDs
  in `source.linkedObjects` for CR 607.2d linked abilities like Zenos yae Galvus). -/
  | chooseObjects (chooser : PlayerExpr) (objs : ObjectExpr) (count : ExprCountRange)
      (linkToSource : Bool := false) (atRandom : Bool := false)
      (groupConstraint? : Option GroupTargetConstraint := none)
  /-- For each player, `chooser` chooses a matching permanent that player controls; then each player
  simultaneously sacrifices all other matching permanents they control that don't share a creature type
  with the chosen permanent they control (Winnowing). -/
  | chooseOnePerPlayerThenSacrificeUnshared (chooser : PlayerExpr) (filter : ObjectPred)
  /-- Choose one permanent matching `pool` for each subtype in `subtypes` present on the battlefield
  (a permanent with multiple matching subtypes may be chosen more than once); binds `stepObjects`
  to the chosen permanents (e.g. Sundering Titan). -/
  | chooseOnePerSubtype (chooser : PlayerExpr) (subtypes : Array CardSubtype) (pool : ObjectFilter)
  /-- CR 701.30: `who` clashes with `withOpponent` (both reveal top library card, put top/bottom in
  APNAP order; binds `stepSucceeded := won`). -/
  | clash (who : PlayerExpr) (withOpponent : PlayerExpr)
  /-- CR 701.65a–b: Airbend `objs` — exile each permanent/spell in `objs`, grant each exiled card's
  owner indefinite permission to cast it from exile for `{2}`, and record an airbend event. -/
  | airbend (objs : ObjectExpr)
  /-- Each player in APNAP order chooses any number of creatures they control with total power
  `maxPower` or less, then all players simultaneously sacrifice all other creatures they control
  (Destined Confrontation). -/
  | chooseSubsetTotalPowerThenSacrificeRest (maxPower : Int)
  /-- CR 700.8d (*Stick Together*): each player in `who` (in APNAP order) chooses a party from among
  creatures they control (up to one each of Cleric, Rogue, Warrior, and Wizard, each creature filling
  at most one role), then all those players simultaneously sacrifice all other creatures they control. -/
  | choosePartyThenSacrificeRest (who : PlayerExpr := .eachPlayer)
  /-- Starting with controller (or next opponent when `startingWithNextOpponent := true`, e.g. Sadistic Shell Game;
  or active player when `ownControlOnly := true`, e.g. Foreboding Steamboat)
  in turn order, each player chooses up to `maxPerPlayer` permanent(s) (or exactly `maxPerPlayer` / all if fewer
  when `exactCount := true`) matching `filter` (restricted to permanents that player controls when `ownControlOnly`),
  then exile (or destroy when `destroyInstead`; until source leaves battlefield when `untilSourceLeaves`)
  all chosen permanents simultaneously (The Legend of Yangchen Chapter I, Druid of Purification, Foreboding Steamboat). -/
  | eachPlayerChoosesThenExile (filter : ObjectPred) (maxPerPlayer : Nat := 1)
      (destroyInstead : Bool := false) (startingWithNextOpponent : Bool := false)
      (ownControlOnly : Bool := false) (exactCount : Bool := false)
      (untilSourceLeaves : Bool := false) (phaseOutUnchosen : Bool := false)
  /-- Choose a card matching `filter` from `source`'s linked exile and store it as `source`'s
  `linkedObjects` (replacing any prior choice, e.g. Koh, the Face Stealer). -/
  | chooseLinkedObject (source : ObjectExpr) (filter : ObjectPred)
  /-- Each player matching `who` discards all cards in their hand simultaneously, then draws
  `max 0 (discardedCount + delta)` cards (e.g. Dark Deal with `delta := -1`). -/
  | discardHandThenDrawDelta (who : PlayerFilter := .any) (delta : Int := -1)
  /-- Two players each reveal the top card of their library, each lose life equal to the mana value
  of the card revealed by the other player, then each put their revealed card into their hand (Parker Luck). -/
  | mutualTopCardRevealLifeLoss (players : PlayerExpr)
  /-- Each player in APNAP order chooses exactly `maxKeep` permanents matching `filter` they control
  (or all matching permanents, if they control fewer than `maxKeep`), then all players simultaneously
  sacrifice (or destroy when `destroyInstead := true`, e.g. Fall of the First Civilization) all other
  matching permanents they control (Planetary Annihilation). -/
  | chooseUpToThenSacrificeRest (filter : ObjectPred) (maxKeep : Nat) (destroyInstead : Bool := false)
      (destroyFilter? : Option ObjectPred := none)
  /-- Each player in `players` (sequentially in turn order, CR 608.2d) chooses to discard a card
  matching `cardPred` or sacrifice a permanent matching `permPred`; binds all objects put into a
  graveyard this way into `stepObjects` (Eumidian Wastewaker). -/
  | eachDiscardOrSacrifice (players : Array PlayerExpr) (cardPred : ObjectPred := .anyObject)
      (permPred : ObjectPred := .anyObject)
  /-- Starting with the next opponent in turn order, each opponent chooses a distinct card in
  `zones` matching `filter` that hasn't been chosen, then all chosen cards enter the battlefield
  under controller's control simultaneously (Rejoin the Fight). -/
  | eachOpponentChoosesDistinctToBattlefield (zones : ZoneSetSpec) (filter : ObjectPred)
  /-- In APNAP order, each player chooses whether to discard their hand and draw `drawCount` cards;
  then all players who chose yes discard their hands simultaneously and draw `drawCount` cards
  (even if their hand was empty). Binds players who chose yes (or opponents only when
  `recordOpponentsOnly := true`) into `stepPlayers` (Ruin Grinder, Snort). -/
  | eachMayDiscardHandAndDraw (drawCount : Nat) (recordOpponentsOnly : Bool := false)
  /-- Modify each player's speed by `delta` (clamped below at `minSpeed` and above at 4;
  CR 702.179, e.g. Spikeshell Harrier reducing speed by 1, not below 1). -/
  | modifySpeed (who : PlayerExpr) (delta : Int) (minSpeed : Nat := 1)
  /-- CR 700.3: `splitter` separates all permanents `owner` controls into two piles; `owner`
  chooses one of the piles and sacrifices all permanents in that pile (Liliana of the Veil). -/
  | separatePermanentsAndSacrificePile (owner : PlayerExpr) (splitter : PlayerExpr := .you)
  /-- Starting with the next opponent in turn order (APNAP), any opponent may have `source`
  deal `amount` damage to them; binds `stepSucceeded := true` if a player did (Vexing Devil). -/
  | anyOpponentMayTakeDamage (source : ObjectExpr) (amount : ValueExpr)
  /-- Reveal the top card of `who`'s library; starting with the next opponent in turn order after
  controller, any opponent may have `who` put that card into their graveyard, in which case `source`
  immediately deals damage equal to that card's mana value to that opponent and the action ends;
  otherwise put that card into `who`'s hand (Sin Prodder). -/
  | revealTopOpponentMayMillForDamage (source : ObjectExpr) (who : PlayerExpr := .you)
  /-- In turn order, each opponent may sacrifice a permanent they control matching `pred`;
  binds `stepSucceeded := true` if at least one player sacrificed a permanent (Desecration Demon). -/
  | anyOpponentMaySacrifice (pred : ObjectPred)
  /-- For each matching permanent in `scope`, its controller chooses in APNAP order whether to
  pay `lifeCost` life for each of their matching permanents, then all players simultaneously pay
  the total chosen life and sacrifice each unchosen matching permanent (Killing Wave). -/
  | killingWave (scope : ObjectFilter) (lifeCost : ValueExpr)
  /-- Lim-Dûl's Vault: look at top `lookCount` cards; repeatedly optionally pay `lifeCost` life,
  put them on bottom in any order, and look at top `lookCount`; then shuffle the rest and put the
  last looked-at cards on top in any order. -/
  | limDulsVault (who : PlayerExpr := .you) (lookCount : Nat := 5) (lifeCost : Nat := 1)
  /-- CR 701.24 / MB2 Plain Walker: planeswalk to the next plane (in Planechase). -/
  | planeswalk
  /-- MB2 Blurry Visionary: look at top two cards of `who`'s library, merge them back-to-back into
  a modal double-faced card, and put that card into `who`'s hand. -/
  | mergeTopTwoIntoMdfcToHand (who : PlayerExpr := .you)
  /-- MB2 Duelists' Convocation International: choose a `count`-digit number at random and record it on the source. -/
  | chooseRandomDigits (count : Nat := 10)
  /-- MB2 Duelists' Convocation International: cross out one uncrossed digit matching `obj`'s mana value,
  draw a card, and win the game if all digits are crossed out. -/
  | crossOutDigitAndCheckWin (obj : ObjectExpr)
  /-- MB2 All-Star Kicker: your team may pass the ball (give a permanent or card in hand to a teammate). -/
  | passTheBall
  /-- CR 701.62: `who` manifests dread `times` time(s), one at a time; binds all manifested creatures into `stepObjects`. -/
  | manifestDread (who : PlayerExpr := .you) (times : ValueExpr := .const 1)
  /-- Trial of Agony: opponent who controls the chosen target creatures chooses one; source deals `damageToChosen`
  damage to that creature, and the other can't block this turn. -/
  | opponentPicksOneOfTwoTargets (damageToChosen : ValueExpr)
  /-- Each player matching `players` in turn order chooses to sacrifice a permanent matching `permPred`,
  discard a card matching `cardPred`, or do neither; all chosen actions occur simultaneously, and
  players who did neither are bound into `stepSecondaryPlayers` (Osseous Sticktwister). -/
  | eachMayDiscardOrSacrifice (players : PlayerFilter := .opponent)
      (cardPred : ObjectPred := .anyObject) (permPred : ObjectPred := .anyObject)
  /-- CR 701.32 / 701.33 / 904: Archenemy scheme action (`abandonSelf = true` abandons this ongoing
  scheme; `abandonSelf = false` sets the triggering scheme in motion again, e.g. My Laughter Echoes). -/
  | schemeAction (abandonSelf : Bool := true)
  /-- For each card type among objects evaluated from `cardTypeSource`, controller may put a
  permanent card of that type from their hand onto the battlefield (Only I Know What Awaits). -/
  | putOnePerCardTypeFromHand (cardTypeSource : ObjectExpr)
  /-- Parley (e.g. Selvala, Explorer Returned, Innocuous Researcher): each player reveals the top
  card of their library; for each nonland card revealed this way, controller either investigates
  (when `investigateInstead := true`) or adds one `manaColor` mana and gains `lifePerNonland` life;
  then when `eachDraws := true`, each player draws a card. -/
  | parley (manaColor : Color) (lifePerNonland : Nat := 1) (eachDraws : Bool := true)
      (investigateInstead : Bool := false)
  /-- Tempting offer library search (`Tempt with Discovery`): controller searches their library
  for a card matching `filter` and puts it into `dest` with `mods`; each opponent in turn order
  may do the same; for each opponent who searched, controller searches again; then each player
  who searched shuffles. -/
  | temptingOfferSearch (filter : ObjectPred) (dest : DestZoneSpec) (mods : MoveMods := {})
  /-- Each player in APNAP order may draw `drawCount` card(s), then each player who actually drew
  a card this way gains `lifePerDrawer` life (e.g. Kwain, Itinerant Meddler). -/
  | eachPlayerMayDrawThenGainLife (drawCount : Nat := 1) (lifePerDrawer : Nat := 1)
  /-- CR 701.58: Exile `objs` and the top `topLibCount` cards of your library in a face-down pile,
  shuffle that pile, then cloak those cards (entering tapped when `enterTapped`; e.g. Become Anonymous). -/
  | exileAndCloakPile (objs : ObjectExpr) (topLibCount : ValueExpr) (enterTapped : Bool := true)
  /-- Selective Obliteration: each player in APNAP order chooses a color, then exile each permanent
  unless it's colorless or it's only the color its controller chose. -/
  | selectiveObliteration
  /-- Wheel of Potential: in APNAP order each player may choose to exile their hand and draw
  `drawCount` cards; all opting players exile their hands simultaneously and draw `drawCount` cards,
  binding all cards exiled this way into `stepObjects`. -/
  | eachMayExileHandAndDraw (drawCount : ValueExpr)
  /-- Eladamri, Korvecdal: `who` chooses either to reveal a card from their hand or the top card
  of their library; if the revealed card matches `pred`, put it onto the battlefield under `who`'s control. -/
  | revealHandOrTopAndPut (who : PlayerExpr) (pred : ObjectPred)
  /-- Step Between Worlds: in APNAP order each player chooses whether to shuffle their hand and
  graveyard into their library (even if empty); all opting players then simultaneously shuffle their
  hand and graveyard into their library and draw `drawCount` cards. -/
  | eachMayShuffleHandGraveyardDraw (drawCount : Nat := 7)
  /-- Hollow Marauder: in APNAP order each player in `who` secretly chooses a card in hand (if able);
  all chosen cards are discarded simultaneously; then controller draws a card for each player in `who`
  who didn't discard a card matching `qualifyingPred`. -/
  | eachDiscardThenDrawIfNot (who : PlayerExpr) (qualifyingPred : ObjectPred)
  /-- Will of the council / secret vote (CR 701.38, e.g. Council's Judgment, Vault 11: Voter's Dilemma):
  starting with controller in turn order, each player votes for a permanent matching `filter` (or up to
  one when `upToOne := true`); then exile (or destroy when `destroyInstead := true`) each permanent
  with the most votes or tied for most votes (if any permanent received votes). Binds `stepSucceeded`
  to whether at least one permanent received votes. -/
  | willOfTheCouncilExile (filter : ObjectPred) (secret : Bool := false)
      (upToOne : Bool := false) (destroyInstead : Bool := false)
      (zones : ZoneSetSpec := .battlefield) (dest? : Option DestZoneSpec := none)
  /-- CR 729.1 inherent precombat-main rad counters trigger resolution for `ctx.controller`. -/
  | resolveRadiation
  /-- Controller and `opp` each secretly choose an integer in `minVal..maxVal`, then reveal;
  binds `stepSucceeded := (choiceYou == choiceOpp)` (Expert-Level Safe). -/
  | secretNumberMatch (opp : PlayerExpr) (minVal maxVal : Nat)
  /-- Controller and `other` each draw a card, then discard a card; binds `stepSucceeded` to whether
  controller discarded a card whose mana value is greater than or equal to every card discarded this way
  (`false` if controller did not discard a card; Cait, Cage Brawler). -/
  | drawThenDiscardCompareMv (other : PlayerExpr)
  /-- CR 701.59: `who` collects evidence `amount` (or chosen `X ≥ 0` when `amount? := none`, e.g. Incinerator of the Guilty).
  When `optional := true`, `who` may decline; if accepted, binds `stepMetric .chosenNumber` to the collected N/X and `stepSucceeded := true`. -/
  | collectEvidence (who : PlayerExpr := .you) (amount? : Option ValueExpr := none) (optional : Bool := false)
  /-- Secretly choose one creature subtype from `options` and record both the subtype and the choosing player on the source (A Killer Among Us). -/
  | secretChooseSubtype (options : Array CardSubtype)
  /-- Secretly choose an opponent and record both the opponent and the choosing player on the source (Stalking Leonin). -/
  | secretChooseOpponent
  /-- Starting with controller in turn order, each player may choose a creature they control that
  can have `counterKind` counters put on it (knowing prior choices), then all chosen creatures
  simultaneously receive `count` `counterKind` counters. When `goadPut := true` (Agitator Ant),
  goads each creature that actually received counters this way; when `cantAttackYouUntilNextTurn := true`
  (Orzhov Advokist), creatures each opting player controls can't attack you or planeswalkers you
  control until your next turn. -/
  | eachPlayerMayPutCounters (counterKind : CounterKind) (count : ValueExpr)
      (goadPut : Bool := false) (cantAttackYouUntilNextTurn : Bool := false)
  /-- Secret council (CR 701.38, e.g. Mob Verdict): each player secretly votes for another player
  (no abstaining), then votes are revealed. For each vote an opponent received, source deals
  `damagePerOppVote` damage to that player and each creature they control; for each vote you
  received, draw `drawPerYouVote` card(s). -/
  | secretCouncilVoteOtherPlayer (damagePerOppVote : Nat := 2) (drawPerYouVote : Nat := 1)
  /-- Each opponent secretly chooses `optA` or `optB`, then choices are revealed (Prisoner's Dilemma):
  if all opponents chose `optA`, source deals `allADmg` to each; if all chose `optB`, source deals
  `allBDmg` to each; otherwise source deals `mixedADmg` to each opponent who chose `optA`. -/
  | secretBinaryChoiceDamage (optA optB : String) (allADmg allBDmg mixedADmg : Nat)
  /-- In APNAP order, each player matching `who` chooses a card matching `cardPred` in their hand
  or a permanent matching `permPred` they control, then all chosen objects are exiled simultaneously
  (Nicol Bolas, Dragon-God `+1`). -/
  | eachExilesCardOrPermanent (who : PlayerFilter := .opponent)
      (cardPred : ObjectPred := .anyObject) (permPred : ObjectPred := .anyObject)
  /-- Note a creature type that hasn't been noted for `source` yet (Long List of the Ents);
  records the chosen type on `source.status.notedCreatureTypes` and binds it into `stepEnv`. -/
  | noteUnusedCreatureType (source : ObjectExpr := .this)
  /-- Controller chooses land or nonland, an opponent guesses whether the top card of `owner`'s
  library is the chosen kind, then reveal that top card (Gollum, Scheming Guide; binds
  `stepSucceeded := guessedRight`; if library is empty, guess is wrong per ruling 12919). -/
  | opponentGuessesTopCardKind (owner : PlayerExpr := .you)
  /-- Secret council (CR 701.38, e.g. Círdan the Shipwright): each player secretly votes for any
  living player, then votes are revealed. In APNAP order, each player draws a card for each vote
  they received; then in APNAP order, each player who received 0 votes may put a permanent card
  from their hand onto the battlefield (ruling 13036). -/
  | secretCouncilVotePlayer
  /-- Secret council (CR 701.38, e.g. Trap the Trespassers): each player secretly votes for a
  permanent matching `filter`, then votes are revealed. For each permanent with one or more votes,
  put that many `counterKind` counters on it, then tap it when `tapAfter` (rulings 13184, 13186). -/
  | secretCouncilVotePermanentCounters (filter : ObjectPred)
      (counterKind : CounterKind := .stun) (tapAfter : Bool := true)
  /-- In APNAP order, each opponent chooses a creature with the greatest power among creatures they
  control, then all chosen creatures are exiled simultaneously; if `damageIfCond?` holds, source
  deals damage to each opponent equal to the LKI power of the creature they exiled
  (Olórin's Searing Light rulings 13073, 13100, 13235). -/
  | eachOpponentExilesGreatestPower (damageIfCond? : Option Condition := none)
  /-- In APNAP order, each player chooses up to `maxPerPlayer` cards in their graveyard, then all
  chosen cards are returned to their owners' hands simultaneously (Sail into the West ruling 13126). -/
  | eachPlayerReturnsFromGraveyard (maxPerPlayer : Nat := 2)
  /-- In active-player turn order (APNAP, CR 101.4), each living player matching `who` chooses a
  permanent they control matching `filter` (if able), binding all chosen permanents into
  `stepObjects` without changing control until all choices finish (e.g. Fell Beast's Shriek with
  `.matching .opponent .any`; Elrond of the White Council ruling 13037 with `.stepPlayers vVoter`). -/
  | eachOpponentChoosesPermanent (filter : ObjectPred) (who : PlayerExpr := .matching .opponent .any)
  /-- The Face of Boe: controller may cast a spell with suspend from hand paying its suspend cost
  rather than its mana cost. -/
  | mayCastWithSuspendCostFromHand
  /-- The Seventh Doctor: choose a card in hand; defending player guesses whether its mana value
  is greater than the number of artifacts you control; if wrong, you may cast it free; if you
  don't cast a spell this way, investigate. -/
  | seventhDoctorGuess
  /-- The Toymaker's Trap: secretly choose an unchosen number 1..5; an opponent guesses; if wrong
  they lose that much life and you draw a card; if right, sacrifice this enchantment. -/
  | toymakersTrapGuess
  /-- `who` may (when `optional`) exile a card matching `cardPred` from their hand with a number of
  time counters equal to its mana value; if it doesn't have suspend, it gains suspend
  (The Eleventh Doctor, The Wedding of River Song, Amy's Home). -/
  | exileHandWithMvSuspend (who : PlayerExpr) (cardPred : ObjectPred := .anyObject) (optional : Bool := true)
  /-- The Second Doctor: each player may draw a card; each opponent who does can't attack you or
  permanents you control during their next turn. -/
  | eachPlayerMayDrawNoAttackNextTurn
  /-- Secret council binary vote (CR 701.38 / Truth or Consequences): each player secretly votes
  for `optA` or `optB`, then votes are revealed; binds `stepMetric .optACount` and `.optBCount`. -/
  | secretVoteCount (optA optB : String)
  /-- CR 311.7 / Missy: chaos ensues. -/
  | chaosEnsues
  /-- Two Streams Facility: each player in `who` chooses one of `options` (or swaps between them
  when `swapExisting := true`). -/
  | chooseNamedAnchor (who : PlayerExpr) (options : Array String) (swapExisting : Bool := false)
  /-- Caught in a Parallel Universe: each player chooses a creature controlled by the player to
  their left and creates a token copy of it (with menace when `grantMenace`). -/
  | eachPlayerCopiesLeftCreature (grantMenace : Bool := true)
  /-- Human–Time Lord Meta-Crisis: each player chooses 1 or 2 creatures they control, creates a
  nonlegendary token copy of the first, and if a second was chosen puts +1/+1 counters on the
  token equal to the second creature's power. -/
  | humanTimeLordMetaCrisis
  /-- Each player in APNAP order chooses a creature type; binds all chosen types into `stepEnv` (Harsh Mercy). -/
  | eachPlayerChoosesCreatureType
  /-- Join forces (CR 207.2c, Minds Aglow): starting with controller, each player may pay any amount of mana;
  binds `stepMetric .chosenNumber` to the total amount of mana paid this way. -/
  | joinForcesPayMana
  /-- Each player in `who` exiles cards from the top of their library until they exile a nonland card,
  puts the rest on the bottom in a random order, then each player in turn order may cast the nonland
  card they exiled without paying its mana cost (Guff Rewrites History). -/
  | eachExileUntilNonlandAndCast (who : PlayerExpr)
  /-- CR 901.9 / Fractured Powerstone: Roll the planar die as an effect (no-op in non-Planechase games;
  does not count toward the special-action planar die cost). -/
  | rollPlanarDie
  /-- CR 901.11 / Planechase planar-deck reveal: reveal cards from the top of the planar deck until
  `count` Plane card(s) are revealed.
  - When `chaosOnly := true` (The Fertile Lands of Saulvinia): trigger chaos on the revealed plane
    only (not the current plane), then put all revealed cards on the bottom of the planar deck.
  - When `keepExisting := true` (Norn's Seedcore): planeswalk to the revealed plane without
    planeswalking away from any currently face-up plane, and put the rest on bottom.
  - Otherwise (Spatial Merging, `count := 2`): planeswalk away from current plane/phenomenon and
    simultaneously planeswalk to all `count` revealed planes, putting all other revealed cards on bottom. -/
  | planeswalkRevealPlanes (count : Nat := 1) (keepExisting : Bool := false) (chaosOnly : Bool := false)
  /-- `who` reveals their hand; controller chooses a card matching `handPred` from it, then chooses
  a card matching `gyPred` from `who`'s graveyard; exile the chosen cards simultaneously
  (CR 608.2c, e.g. Dreams of Steel and Oil). -/
  | revealHandChooseAndGraveyardExile (who : PlayerExpr) (handPred : ObjectPred) (gyPred : ObjectPred)
  /-- Exile top `pileSize` cards of your library in a face-down pile, then top `pileSize` in
  another face-down pile; controller looks at both piles and turns one pile of their choice face up;
  `chooser` chooses one of those piles to put into `chosenDest` and the other into `otherDest`
  (CR 700.3, e.g. Hostile Negotiations). -/
  | twoFaceDownPilesTurnOneUp (pileSize : Nat := 3) (chooser : PlayerExpr := .matching .opponent .any)
      (chosenDest : DestZoneSpec := .hand .controller) (otherDest : DestZoneSpec := .graveyard)
  /-- Each player reveals a number of cards from the top of their library equal to the number of
  permanents matching `countPred` they control, simultaneously puts all revealed cards matching
  `putPred` onto the battlefield under their control, and puts the rest into `restDest`
  (CR 101.4, e.g. Over the Top). -/
  | eachRevealCountPutRest (countPred : ObjectPred) (putPred : ObjectPred := .isPermanentCard)
      (restDest : DestZoneSpec := .graveyard)
deriving Inhabited, BEq, HasTextChange

namespace PlayerOp

/-- Smart constructor for lasting player designations (Ascend CR 702.131a, Storied). -/
def setPlayerDesignation (who : PlayerExpr) (d : PlayerDesignation)
    (condition? : Option Condition := none) : PlayerOp :=
  .setStatus who (.designation d) condition?

/-- Smart constructor for becoming the monarch (CR 726). -/
def becomeMonarch (who : PlayerExpr := .you) : PlayerOp :=
  .setStatus who .monarch none

end PlayerOp

/-- Turn-structure actions aligned with `RulesEvent.turn` (CR 500.7–8 / 725). -/
inductive TurnOp where
  | extraTurn (who : PlayerExpr) (rule? : Option RuleModification := none)
      (loseAtEndStep : Bool := false) (count : ValueExpr := .const 1)
  | extraPhase (phase : Phase) (afterCurrent : Bool := true)
      (afterPhase? : Option Phase := none) (followedByMain : Bool := false)
      (untapAttackedAtStart : Bool := false)
      (attackerPred? : Option ObjectPred := none)
      (untapAllControlledAtStart : Bool := false)
      (mainOnly : Bool := false)
      (count : Nat := 1)
  | extraStep (step : Step) (afterCurrent : Bool := true) (count : ValueExpr := .const 1)
      (afterPhase : Bool := false)
  /-- CR 725: End the current `phase` immediately (exile stack, perform SBAs,
  skip straight to the next phase/step; does nothing if not currently in `phase`). -/
  | endPhase (phase : Phase)
  /-- CR 725: End the current turn immediately (exile all objects from stack, remove
  attacking/blocking creatures from combat, check SBAs, skip straight to cleanup step). -/
  | endTurn
  /-- CR 614.10: `who` skips their next `count` turn(s) (e.g. Ral Zarek, Guest Lecturer). -/
  | skipTurns (who : PlayerExpr) (count : ValueExpr)
  /-- CR 614.10: `who` skips all `phase` phases of their next turn (e.g. Empty City Ruse). -/
  | skipPhaseNextTurn (who : PlayerExpr) (phase : Phase)
  /-- CR 901 / Temple of Atropos: reverse the game's turn order. -/
  | reverseTurnOrder
  /-- CR 725: Restart the game, optionally leaving `keepExiled?` cards in exile and putting them
  onto the battlefield under `enterAfterStartUnder?`'s control after pregame procedures complete
  and before the first turn begins (Karn Liberated `-14`). -/
  | restartGame (keepExiled? : Option ObjectExpr := none)
      (enterAfterStartUnder? : Option PlayerExpr := none)
deriving Inhabited, BEq, HasTextChange

/-- Stack & mid-resolution cast actions aligned with `RulesEvent.stackObject` /
`RulesEvent.cast` (CR 115.7d / 601 / 701.5 / 707.10 / 707.13 / 702.144; 7 constructors). -/
inductive StackOp where
  | counterStack (objs : ObjectExpr) (exileInstead : Bool := false)
      (ifPermanentMayCastFree : Bool := false)
      (ifMatchingToBattlefield? : Option ObjectPred := none)
      (includeAbilities : Bool := false)
      (ifAnySpellMayCastFree : Bool := false)
      (toHandInstead : Bool := false)
      (whileExiledMayCastFree : Bool := false)
      (exilePermanentOnly : Bool := false)
  | copyStackObject (objs : ObjectExpr) (copies : ValueExpr := .const 1)
      (mayChooseNewTargets : Bool := true)
      (copier? : Option PlayerExpr := none)
      (chooseOne : Bool := false)
      (nonlegendary : Bool := false)
      (enterMods? : Option EnterMods := none)
      -- When set, copies the spell once for each other legal target matching this filter, each copy targeting a different one (Mirrorwing Dragon).
      (forEachOtherLegalTarget? : Option ObjectFilter := none)
      -- True when this may copy an activated/triggered ability on the stack in addition to spells (Unbound Flourishing).
      (allowAbility : Bool := false)
      -- Keywords granted to both the original spell and its copy when copied (e.g. Spinerock Tyrant granting wither).
      (grantKeywordsToBoth : Array KeywordAbility := #[])
      -- When set, forces every target of the copy to be this object instead of letting the copier choose new targets (e.g. Frontline Heroism).
      (fixedTarget? : Option ObjectExpr := none)
      -- When true (Glimmervoid Basin / Radiate), copies the single-target spell for each other spell,
      -- permanent, card not on the battlefield, and/or player the spell could legally target.
      (radiateAllTargets : Bool := false)
      -- Extra card types added to the spell copy (CR 707.10f / 707.9b, e.g. Tawnos, the Toymaker: artifact in addition to other types).
      (addTypes : Array CardType := #[])
  | chooseNewTargets (objs : ObjectExpr) (optional : Bool := true)
      (fixedTarget? : Option ObjectExpr := none)
  | mayCastOrPlay (objs : ObjectExpr) (perm : GrantPlayPermSpec)
  /-- Modify the value of `X` on matching stack objects to `value` (Glava). -/
  | setChosenX (objs : ObjectExpr) (value : ValueExpr)
  /-- CR 702.144a: Demonstrate copy — caster may copy the spell; if they do,
  choose an opponent who also copies the spell (opponent's copy goes on top). -/
  | demonstrateCopy (objs : ObjectExpr)
  /-- CR 707.13: Choose an unchosen card name from `options` (or at random when `atRandom`),
  create a copy of that card outside the game, and let controller cast (or require casting when
  `mustCast`, without paying its mana cost when `freeCast`) the copy. -/
  | createNamedCopyAndMayCast (options : Array NamedCopyCard)
      (atRandom : Bool := false) (freeCast : Bool := false) (mustCast : Bool := false)
  /-- MB2 The Many Deeds of Belzenlok: copy the chapter `chapter` ability of Saga card `sagaObj`. -/
  | copySagaChapter (sagaObj : ObjectExpr) (chapter : Nat)
  /-- Ulalek, Fused Atrocity: copy all spells you control, then copy all other activated and
  triggered abilities you control (never copying this resolving trigger or mana abilities);
  you may choose new targets for the copies (CR 707.10). -/
  | copyAllSpellsThenOtherAbilities
  /-- Tempt with Mayhem: each opponent in turn order (starting with next opponent or active player
  if an opponent) may copy `targetSpell` and may choose new targets; then controller copies it once
  plus once for each opponent who copied it this way and may choose new targets (CR 707.10). -/
  | temptingOfferCopySpell (targetSpell : ObjectExpr)
  /-- Controller may choose any number of other permanents matching `targetPred` that `spell`
  could legally target and pay `costPerTarget` for each of them; if they do, creates one copy of
  `spell` for each chosen permanent with all targets of that copy redirected to that permanent
  (CR 707.10, e.g. Feather, Radiant Arbiter). -/
  | copyForEachChosenTarget (spell : ObjectExpr) (targetPred : ObjectPred) (costPerTarget : CostSpec)
deriving Inhabited, BEq, HasTextChange

/-- Iteration domain for `Instruction.forEach` (5 constructors). -/
inductive ForEachSpec where
  | eachPlayer (filter : PlayerFilter) (simultaneous : Bool := false)
  | eachObject (objs : ObjectExpr)
  /-- `chooser` chooses `count` object(s) from `objs` (non-targeted resolution choice),
  then iterates `body` once per chosen object (e.g. Sylvan Library, Expropriate). -/
  | chosenObjects (chooser : PlayerExpr) (objs : ObjectExpr) (count : ExprCountRange)
  | eachTargetSlot
  | repeatTimes (count : ValueExpr)
deriving Inhabited, BEq, HasTextChange


end Mtg.Engine
