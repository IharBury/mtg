import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander

/-! ## Consolidated from `Reinforce.lean` -/

section
/-!
# Reinforce (CR 702.77)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.77 (`702.77a–b`):
- Parser, AST, `ParamKeywordTag.reinforce`, `ActivationMechanicTag.reinforce`,
  `KeywordAbility.reinforce`, `KeywordAbility.reinforceAbilities`, `KeywordAbility.hasReinforce`,
  `Keyword.reinforce`, `Keyword.reinforceX`, `KeywordAbility.isCumulative`,
  `KeywordAbility.matchesTag`, `KeywordAbility.displayOrder`, `KeywordAbility.expand`,
  `ActivatedAbility.reinforceAbility`, `ActivatedAbility.isReinforce`,
  `ActivatedAbility.isFromHand`, `!isSorcerySpeed`, `!isCycling`, `!isManaAbility` (CR 605.1a),
  `HasTextChange` (mana-symbol immunity vs. color-word and creature-type transformation inside
  non-mana costs, CR 612.2), negative invalid parse guards (missing dash, word counts, negative
  counts, missing cost), and `renderFullOracle` structural `BEq CardDef` round-trips across
  official Gatherer Reinforce cards (*Mosquito Guard*, *Burrenton Bombardier*, *Earthbrawn*,
  *Swell of Courage* `Reinforce X—{X}{W}{W}`, *Hunting Triad*, *Rustic Clachan*, *Fowl Strike*)
  plus `Reinforce 0—{W}`, `Reinforce 1—{0}`, hybrid/Phyrexian/non-mana costs (`Pay 2 life`,
  `Discard a card`, `{1}, Discard a card`, `Discard a white card`, `Sacrifice a Goblin`,
  `Tap an untapped creature you control`, `Mill two cards`), dual distinct Reinforce abilities,
  coexistence with explicit printed abilities, hand & battlefield static grants, quoted non-mana
  grants, Equipment/Aura/temporary/token/mechanic-label (`Max speed —`, `Solved —`, `∞ —`)/Backup
  grants, `loseKeywords`, `cantHaveKeywords`, and `"with"`/`"without reinforce"` predicates
- CR 702.77a core gameplay: hand-zone-only instant-speed activation (precombat/postcombat main,
  upkeep, Declare Blockers combat trick, end step, opponent's turn, and responding on the stack);
  discarding the Reinforce card as a cost before priority passes (card already in graveyard while
  ability sits on the stack); normal discard triggers (CR 701.9) without triggering cycling
  watchers (CR 702.29); not casting a spell (no cast/Prowess triggers; works under
  `cantCastSpellsThisTurn`); works across Creature, Instant, Kindred Sorcery, and Land cards
  (without consuming a land play, while preserving normal casting/playing); `Reinforce X—{X}{W}{W}`
  (*Swell of Courage* for `X = 3` and `X = 0`) and `Reinforce 0—{W}` (requires legal target,
  discards card, places 0 counters without triggering CR 122.6 or *Hardened Scales*); `Reinforce 1—{0}`
  zero-mana activation; creature targeting (own and opponent's creatures incl. CR 700.13 crime and
  CR 702.21a Ward, rejecting no-creature boards, noncreature permanents, Shroud CR 702.18a,
  opponent's Hexproof CR 702.11b, and CR 702.16b Protection from the Reinforce card's color/type
  while colorless Land *Rustic Clachan* bypasses protection from white); zone exclusivity rejecting
  battlefield, graveyard, exile, library, stack, and opponent's hand
- CR 702.77b multi-zone existence: Reinforce continues to exist in `activatedAbilitiesOf` while on
  the battlefield, in the graveyard, in exile, in the library, and on the stack; *Necrotic Ooze*
  (`copyActivatedFrom` graveyard creature cards) copies Reinforce onto the battlefield (exists in
  `activatedAbilitiesOf` per 702.77b, cannot be activated from the battlefield per 702.77a);
  *Pithing Needle* naming the card blocks activating Reinforce from hand (CR 602.5); Split Second
  blocks Reinforce from hand (CR 702.61a); *Training Grounds* (`creatures you control`) does NOT
  reduce Reinforce in hand (CR 109.2), while hand-scoped `"Activated abilities of cards in your
  hand cost {1} less to activate."` reduces both `Reinforce N` and `Reinforce X` without altering
  chosen `X` (CR 601.2f)
- Non-mana Reinforce costs, CR 118.3 fail-closed guards, discard replacements & proposal reversal:
  pay life, discard another card (cannot self-discard twice), `{1}, Discard a card`, sacrifice a
  Goblin, tap an untapped creature, and mill two cards (CR 701.17b); insufficient-resource
  rejection; CR 602.2 / 734.1 proposal reversal leaving card in hand and resources unspent; CR 118.3
  rejection of duplicate self-discard (`Reinforce 1—Discard this card.`), conflicting discard +
  exile from hand (`Reinforce 1—Exile this card from your hand.`), battlefield-only `{T}`, and
  unmodeled `{Q}`; *Rest in Peace* exile replacement still completing discard cost and resolving
  Reinforce; *Library of Leng* unable to replace a cost discard; multiple distinct Reinforce
  instances on the same card & explicit printed coexistence
- Mid-stack edge cases, counter replacements & SBAs: *Stifle* countering Reinforce (cost stays
  paid, card stays in graveyard, 0 counters); CR 608.2b target fizzle on destroy, bounce, exile,
  blink (CR 400.7), phase-out (CR 702.26b), becoming noncreature, gaining Shroud, gaining opponent
  Hexproof, or gaining Protection from the discarded card's color (CR 702.16b LKI source);
  CR 113.7a independence when the discarded card is exiled from graveyard mid-stack; CR 616.1
  counter replacements (*Hardened Scales*, *Doubling Season*, pause-safe non-commuting interactive
  ordering), CR 101.2 *Solemnity* (`cantHaveCountersPutOn`), CR 122.6 counter triggers, and
  CR 704.5q `+1/+1` / `-1 / -1` annihilation
- CR 613 Layers 1a/3/6 & face-down Morph masking (CR 708.2a / 708.8): *Clone* & token copies on
  battlefield (CR 707.2 / 702.77b); Layer 3 text changes (CR 612.2 mana-symbol immunity vs.
  color-word & creature-type non-mana cost transformation); Layer 6 static & emblem hand grants
  (`"Creature cards in your hand have reinforce 2—{2}{G}."`), battlefield static/Equipment/Aura/
  temporary/`Solved —`/`∞ —`/Backup grants, `Max speed — Reinforce 1—{1}{W}` (CR 702.178b: inactive
  at speed 3, active & activatable from hand at speed 4, active on battlefield at speed 4, NOT
  granted in graveyard/exile/library/stack at speed 4); Layer 6 removals (`loseAllAbilities`,
  selective `loseKeywords`), CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8
  dependencies, `"with"`/`"without reinforce"` predicates across battlefield, hand, and graveyard,
  and face-down Morph masking (no Reinforce while face down, restored when turned face up)
- 3-player FFA multiplayer (incl. CR 800.4a controller departure), Two-Headed Giant per-head hand
  ownership isolation & teammate Hexproof targeting (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Reinforce
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def rfMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def rfEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def rfRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from `g` to a target `Step` during `p`'s turn with `p` holding priority. -/
private def rfAdvanceToStep (g : Game) (p : PlayerId) (targetStep : Step) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == targetStep && g.activePlayer == p && g.priority == p && g.pending == .none then g
      else go (applyIdle g) n
  go g 100

/-- Advance from `g` to `p`'s next precombat main phase. -/
private def rfNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      let g' := applyIdle g
      if g'.step == .precombatMain && g'.activePlayer == p && g'.priority == p && g'.pending == .none then
        g'
      else go g' n
  go g 100

/-- Advance from `g` to a target `Step` where `g.pending != .none` (e.g., `.declareAttackers` or `.declareBlockers`). -/
private def rfWaitForPending (g : Game) (targetStep : Step) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == targetStep && g.pending != .none then g
      else go (applyIdle g) n
  go g 60

/-- Settle stack & pending choices by declining every `.resolutionChoice` / `.payWard` (e.g., declining Ward). -/
private def rfResolveDeclining (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.stack.isEmpty && g.pending == .none then g
      else match g.pending with
        | .resolutionChoice p _ => go (mustApply g p .decline) n
        | .payWard p .. => go (mustApply g p .decline) n
        | _ => go (applyIdle g) n
  go g 40

/-- Settle stack & pending choices by accepting `.resolutionChoice` and paying `.activateManaAbilities` / `.payWard`. -/
private def rfResolveAccepting (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.stack.isEmpty && g.pending == .none then g
      else match g.pending with
        | .resolutionChoice p _ => go (mustApply g p .accept) n
        | .payWard p .. => go (mustApply g p .payGeneric) n
        | .activateManaAbilities p => go (mustApply g p .pay) n
        | _ => go (applyIdle g) n
  go g 40

/-- Find the first Reinforce activated-ability index on `o` in `g`. -/
private def rfReinforceIdx? (g : Game) (o : GameObject) : Option Nat :=
  (g.activatedAbilitiesOf o).findIdx? (·.isReinforce)

/-- Activate mana-only Reinforce ability `abIdx` of hand card `cardId` for player `p` targeting
permanent `targetId`, pay its mana cost, and return the game state with Reinforce on the stack. -/
private def rfActivateToStack (g : Game) (p : PlayerId) (cardId : ObjectId) (abIdx : Nat)
    (targetId : ObjectId) : Game :=
  let g1 := mustApply g p (.activate cardId abIdx)
  let g2 := mustApply g1 p (.target (.permanent targetId))
  match g2.pending with
  | .activateManaAbilities _ => mustApply g2 p .pay
  | _ => g2

/-- Activate `Reinforce X—[cost]` ability `abIdx` of hand card `cardId` for player `p` choosing `x`
and targeting `targetId`, pay its mana cost, and return the state with Reinforce on the stack. -/
private def rfActivateXToStack (g : Game) (p : PlayerId) (cardId : ObjectId) (abIdx : Nat)
    (x : Nat) (targetId : ObjectId) : Game :=
  let g1 := mustApply g p (.activate cardId abIdx)
  let g2 := mustApply g1 p (.chooseX x)
  let g3 := mustApply g2 p (.target (.permanent targetId))
  match g3.pending with
  | .activateManaAbilities _ => mustApply g3 p .pay
  | _ => g3

/-- Place a permanent on the battlefield with configurable summoning sickness. -/
private def rfAddPerm (g : Game) (c : CardDef) (ctrl : PlayerId) (sick : Bool := false) : Game × ObjectId :=
  let g1 := insertObject g c ctrl .battlefield (some ctrl) { summoningSick := sick }
  (g1, g1.battlefield.back!.id)

/-! ### Test Card Fixtures -/

private def rfMosquitoGuard : CardDef :=
  fromOracle [
    "Mosquito Guard Reinforce Test", "{W}", "Creature — Kithkin Soldier", "1/1",
    "First strike",
    "Reinforce 1—{1}{W} ({1}{W}, Discard this card: Put a +1/+1 counter on target creature.)"
  ]

private def rfBurrentonBombardier : CardDef :=
  fromOracle [
    "Burrenton Bombardier Reinforce Test", "{2}{W}", "Creature — Kithkin Soldier", "2/2",
    "Flying",
    "Reinforce 2—{2}{W} ({2}{W}, Discard this card: Put two +1/+1 counters on target creature.)"
  ]

private def rfEarthbrawn : CardDef :=
  fromOracle [
    "Earthbrawn Reinforce Test", "{1}{G}", "Instant",
    "Target creature gets +3/+3 until end of turn.",
    "Reinforce 1—{1}{G} ({1}{G}, Discard this card: Put a +1/+1 counter on target creature.)"
  ]

private def rfSwellOfCourage : CardDef :=
  fromOracle [
    "Swell of Courage Reinforce Test", "{3}{W}{W}", "Instant",
    "Creatures you control get +2/+2 until end of turn.",
    "Reinforce X—{X}{W}{W} ({X}{W}{W}, Discard this card: Put X +1/+1 counters on target creature.)"
  ]

private def rfHuntingTriad : CardDef :=
  fromOracle [
    "Hunting Triad Reinforce Test", "{3}{G}", "Kindred Sorcery — Elf",
    "Create three 1/1 green Elf Warrior creature tokens.",
    "Reinforce 3—{3}{G} ({3}{G}, Discard this card: Put three +1/+1 counters on target creature.)"
  ]

private def rfRusticClachan : CardDef :=
  fromOracle [
    "Rustic Clachan Reinforce Test", "", "Land",
    "As Rustic Clachan Reinforce Test enters, you may reveal a Kithkin card from your hand. If you don't, it enters tapped.",
    "{T}: Add {W}.",
    "Reinforce 1—{1}{W} ({1}{W}, Discard this card: Put a +1/+1 counter on target creature.)"
  ]

private def rfFowlStrike : CardDef :=
  fromOracle [
    "Fowl Strike Reinforce Test", "{1}{G}", "Instant",
    "Destroy target creature with flying.",
    "Reinforce 2—{2}{G} ({2}{G}, Discard this card: Put two +1/+1 counters on target creature.)"
  ]

private def rfZeroCount : CardDef :=
  fromOracle [
    "Zero Reinforce Test", "{W}", "Creature — Human Soldier", "1/1",
    "Reinforce 0—{W}"
  ]

private def rfFreeCost : CardDef :=
  fromOracle [
    "Free Reinforce Test", "{W}", "Creature — Human Soldier", "1/1",
    "Reinforce 1—{0}"
  ]

private def rfHybridCost : CardDef :=
  fromOracle [
    "Hybrid Reinforce Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Reinforce 1—{W/G}"
  ]

private def rfPhyrexianCost : CardDef :=
  fromOracle [
    "Phyrexian Reinforce Test", "{1}{W}", "Creature — Phyrexian Soldier", "2/2",
    "Reinforce 1—{W/P}"
  ]

private def rfPayLife : CardDef :=
  fromOracle [
    "Blood Reinforce Test", "{1}{B}", "Creature — Vampire Soldier", "2/2",
    "Reinforce 1—Pay 2 life."
  ]

private def rfDiscardOther : CardDef :=
  fromOracle [
    "Mind Reinforce Test", "{1}{B}", "Creature — Human Wizard", "2/2",
    "Reinforce 1—Discard a card."
  ]

private def rfManaDiscard : CardDef :=
  fromOracle [
    "Mana Discard Reinforce Test", "{1}{U}", "Creature — Human Wizard", "2/2",
    "Reinforce 1—{1}, Discard a card."
  ]

private def rfDiscardWhite : CardDef :=
  fromOracle [
    "White Discard Reinforce Test", "{1}{W}", "Creature — Human Cleric", "2/2",
    "Reinforce 1—Discard a white card."
  ]

private def rfSacGoblin : CardDef :=
  fromOracle [
    "Goblin Reinforce Test", "{1}{R}", "Creature — Goblin Warrior", "2/2",
    "Reinforce 1—Sacrifice a Goblin."
  ]

private def rfTapCreature : CardDef :=
  fromOracle [
    "Convoy Reinforce Test", "{2}{G}", "Creature — Human Scout", "2/2",
    "Reinforce 1—Tap an untapped creature you control."
  ]

private def rfMillTwo : CardDef :=
  fromOracle [
    "Mill Reinforce Test", "{1}{U}", "Creature — Merfolk Wizard", "2/2",
    "Reinforce 1—Mill two cards."
  ]

private def rfDoubleDiscard : CardDef :=
  fromOracle [
    "Double Discard Reinforce Test", "{1}{B}", "Creature — Human Rogue", "1/1",
    "Reinforce 1—Discard this card."
  ]

private def rfExileSelfHand : CardDef :=
  fromOracle [
    "Exile Self Hand Reinforce Test", "{1}{W}", "Creature — Human Rogue", "1/1",
    "Reinforce 1—Exile this card from your hand."
  ]

private def rfTapSelfCost : CardDef :=
  fromOracle [
    "Tap Cost Reinforce Test", "{1}{W}", "Creature — Human Soldier", "1/1",
    "Reinforce 1—{T}."
  ]

private def rfUntapSelfCost : CardDef :=
  fromOracle [
    "Untap Cost Reinforce Test", "{1}{W}", "Creature — Human Soldier", "1/1",
    "Reinforce 1—{Q}."
  ]

private def rfDualDistinct : CardDef :=
  fromOracle [
    "Dual Reinforce Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Reinforce 1—{W}",
    "Reinforce 2—{2}{G}"
  ]

private def rfCoexistExplicit : CardDef :=
  fromOracle [
    "Coexist Reinforce Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Reinforce 1—{1}{W}",
    "{1}{W}, Discard this card: Put a +1/+1 counter on target creature."
  ]

private def rfVanillaBear : CardDef :=
  fromOracle [
    "Vanilla Bear Reinforce Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def rfVanillaGoblin : CardDef :=
  fromOracle [
    "Goblin Grunt Reinforce Test", "{R}", "Creature — Goblin", "1/1"
  ]

private def rfVanillaElf : CardDef :=
  fromOracle [
    "Elf Scout Reinforce Test", "{G}", "Creature — Elf", "1/1"
  ]

private def rfWhiteDummy : CardDef :=
  fromOracle [
    "White Squire Reinforce Test", "{W}", "Creature — Human", "1/1"
  ]

private def rfBlueDummy : CardDef :=
  fromOracle [
    "Blue Squire Reinforce Test", "{U}", "Creature — Human", "1/1"
  ]

private def rfShroudBear : CardDef :=
  fromOracle [
    "Shroud Bear Reinforce Test", "{1}{G}", "Creature — Bear", "2/2",
    "Shroud"
  ]

private def rfHexproofBear : CardDef :=
  fromOracle [
    "Hexproof Bear Reinforce Test", "{1}{G}", "Creature — Bear", "2/2",
    "Hexproof"
  ]

private def rfProWhiteKnight : CardDef :=
  fromOracle [
    "Pro-White Knight Reinforce Test", "{B}{B}", "Creature — Human Knight", "2/2",
    "Protection from white"
  ]

private def rfProCreatureKnight : CardDef :=
  fromOracle [
    "Pro-Creature Knight Reinforce Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Protection from creatures"
  ]

private def rfWardBear : CardDef :=
  fromOracle [
    "Ward Bear Reinforce Test", "{1}{G}", "Creature — Bear", "2/2",
    "Ward {2}"
  ]

private def rfNoncreatureArtifact : CardDef :=
  fromOracle [
    "Relic Reinforce Test", "{2}", "Artifact"
  ]

private def rfVehicle : CardDef :=
  fromOracle [
    "Chariot Reinforce Test", "{2}", "Artifact — Vehicle", "3/3",
    "Crew 1"
  ]

private def rfProwessMonk : CardDef :=
  fromOracle [
    "Prowess Monk Reinforce Test", "{R}", "Creature — Human Monk", "1/2",
    "Prowess"
  ]

private def rfDiscardWatcher : CardDef :=
  fromOracle [
    "Discard Scribe Reinforce Test", "{1}{B}", "Enchantment",
    "Whenever you discard a card, you gain 1 life."
  ]

private def rfCycleWatcher : CardDef := {
  name := "Cycle Scribe Reinforce Test"
  manaCost := ManaCost.ofGenericAndColor 1 .blue
  types := #[.enchantment]
  triggeredAbilities := #[{
    pattern := .discard .you .anyObject (mustBeCycle := true)
    effect := { body := .life (.gain .you (.const 1)) }
  }]
}

private def rfCrimeWatcher : CardDef :=
  fromOracle [
    "Crime Scribe Reinforce Test", "{1}{B}", "Enchantment",
    "Whenever you commit a crime, you gain 1 life."
  ]

private def rfCounterWatcher : CardDef :=
  fromOracle [
    "Counter Scribe Reinforce Test", "{1}{W}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 1 life."
  ]

private def rfPithingNeedle : CardDef :=
  fromOracle [
    "Pithing Needle Reinforce Test", "{1}", "Artifact",
    "As Pithing Needle Reinforce Test enters, choose a nonland card name.",
    "Activated abilities of sources with the chosen name can't be activated unless they're mana abilities."
  ]

private def rfSplitSecondSpell : CardDef :=
  fromOracle [
    "Sudden Pause Reinforce Test", "{W}", "Instant",
    "Split second",
    "You gain 1 life."
  ]

private def rfSilenceLock : CardDef :=
  fromOracle [
    "Silence Lock Reinforce Test", "{W}", "Instant",
    "Your opponents can't cast spells this turn."
  ]

private def rfRestInPeace : CardDef :=
  fromOracle [
    "Rest in Peace Reinforce Test", "{1}{W}", "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def rfLibraryOfLeng : CardDef :=
  fromOracle [
    "Library of Leng Reinforce Test", "{1}", "Artifact",
    "You have no maximum hand size.",
    "If an effect causes you to discard a card, discard it, but you may put it on top of your library instead of into your graveyard."
  ]

private def rfNecroticOoze : CardDef :=
  fromOracle [
    "Ooze Reinforce Test", "{2}{B}{B}", "Creature — Ooze", "4/3",
    "This creature has all activated abilities of all creature cards in your graveyard."
  ]

private def rfTrainingGrounds : CardDef :=
  fromOracle [
    "Training Grounds Reinforce Test", "{U}", "Enchantment",
    "Activated abilities of creatures you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

private def rfHandCostReducer : CardDef :=
  fromOracle [
    "Hand Cost Reducer Reinforce Test", "{2}{U}", "Enchantment",
    "Activated abilities of cards in your hand cost {1} less to activate."
  ]

private def rfStaticHandGrant : CardDef :=
  fromOracle [
    "Hand Banner Reinforce Test", "{2}{G}", "Enchantment",
    "Creature cards in your hand have reinforce 2—{2}{G}."
  ]

private def rfStaticBfGrant : CardDef :=
  fromOracle [
    "Field Banner Reinforce Test", "{2}{W}", "Enchantment",
    "Creatures you control have reinforce 1—{W}."
  ]

private def rfStaticNonManaGrant : CardDef :=
  fromOracle [
    "Blood Banner Reinforce Test", "{2}{B}", "Enchantment",
    "Creatures you control have \"Reinforce 1—Pay 2 life.\""
  ]

private def rfStaticMultiItemGrant : CardDef :=
  fromOracle [
    "Mind Banner Reinforce Test", "{2}{U}", "Enchantment",
    "Creatures you control have \"Reinforce 1—{1}, Discard a card.\""
  ]

private def rfEquipGrant : CardDef :=
  fromOracle [
    "Reinforce Spear Test", "{2}", "Artifact — Equipment",
    "Equipped creature has reinforce 1—{1}{W}.",
    "Equip {1}"
  ]

private def rfAuraGrant : CardDef :=
  fromOracle [
    "Reinforce Blessing Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has reinforce 1—{W}."
  ]

private def rfTempGrantSpell : CardDef :=
  fromOracle [
    "Temp Reinforce Spell Test", "{W}", "Instant",
    "Target creature gains reinforce 1—{W} until end of turn."
  ]

private def rfTempNonManaGrantSpell : CardDef :=
  fromOracle [
    "Temp Discard Reinforce Test", "{U}", "Instant",
    "Target creature gains \"Reinforce 1—{1}, Discard a card.\" until end of turn."
  ]

private def rfTokenCreator : CardDef :=
  fromOracle [
    "Reinforce Summoner Test", "{2}{W}", "Sorcery",
    "Create a 2/2 white Soldier creature token with reinforce 1—{W}."
  ]

private def rfMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Reinforce Test", "{1}{W}", "Creature — Human Pilot", "2/2",
    "Max speed — Reinforce 1—{1}{W}"
  ]

private def rfSolvedCase : CardDef :=
  fromOracle [
    "Case of the Vanguard Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Creatures you control have reinforce 1—{W}."
  ]

private def rfInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Reinforce Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "∞ — Reinforce 1—{W}"
  ]

private def rfBackupCard : CardDef :=
  fromOracle [
    "Backup Reinforce Test", "{2}{W}", "Creature — Human Soldier", "1/1",
    "Backup 1",
    "Reinforce 1—{W}"
  ]

private def rfMorphReinforce : CardDef :=
  fromOracle [
    "Masked Reinforce Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Reinforce 1—{1}{W}",
    "Morph {1}"
  ]

private def rfClone : CardDef :=
  fromOracle [
    "Clone Reinforce Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def rfStaticLoseRfW : CardDef :=
  fromOracle [
    "Dampen Reinforce Test", "{1}{U}", "Enchantment",
    "Creatures lose reinforce 1—{W}."
  ]

private def rfLoseRfWSpell : CardDef :=
  fromOracle [
    "Strip Reinforce Test", "{U}", "Instant",
    "Target creature loses reinforce 1—{W} until end of turn."
  ]

private def rfStaticLoseAll : CardDef :=
  fromOracle [
    "Humility Field Reinforce Test", "{3}{W}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def rfCantHaveRfW : CardDef :=
  fromOracle [
    "Forbid Reinforce Test", "{1}{W}", "Enchantment",
    "Creatures your opponents control can't have reinforce 1—{W}."
  ]

private def rfPredDepVigilance : CardDef :=
  fromOracle [
    "Reinforce Vigilance Test", "{2}{W}", "Enchantment",
    "Creatures you control with reinforce have vigilance."
  ]

private def rfPredBuff : CardDef :=
  fromOracle [
    "Reinforce Anthem Test", "{2}{W}", "Enchantment",
    "Creatures with reinforce get +1/+1."
  ]

private def rfWithoutCantBlock : CardDef :=
  fromOracle [
    "Vanguard Gate Reinforce Test", "{2}{W}", "Enchantment",
    "Creatures without reinforce can't block."
  ]

private def rfHardenedScales : CardDef :=
  fromOracle [
    "Hardened Scales Reinforce Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def rfDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Reinforce Test", "{4}{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on it instead."
  ]

private def rfNoCountersAura : CardDef :=
  fromOracle [
    "Solemn Seal Reinforce Test", "{1}{U}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't become untapped and can't have counters put on it."
  ]

private def rfStifle : CardDef :=
  fromOracle [
    "Stifle Reinforce Test", "{U}", "Instant",
    "Counter target activated or triggered ability."
  ]

private def rfDestroyInstant : CardDef :=
  fromOracle [
    "Murder Reinforce Test", "{1}{B}{B}", "Instant",
    "Destroy target creature."
  ]

private def rfBounceInstant : CardDef :=
  fromOracle [
    "Unsummon Reinforce Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def rfBlinkInstant : CardDef :=
  fromOracle [
    "Ephemerate Reinforce Test", "{W}", "Instant",
    "Exile target creature, then return it to the battlefield under its owner's control."
  ]

private def rfPhaseOutInstant : CardDef :=
  fromOracle [
    "Slip Out Reinforce Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def rfGrantProWhiteInstant : CardDef :=
  fromOracle [
    "Shield of Faith Reinforce Test", "{W}", "Instant",
    "Target creature gains protection from white until end of turn."
  ]

private def rfGrantShroudInstant : CardDef :=
  fromOracle [
    "Veil Reinforce Test", "{U}", "Instant",
    "Target creature gains shroud until end of turn."
  ]

private def rfGrantHexproofInstant : CardDef :=
  fromOracle [
    "Hex Shield Reinforce Test", "{G}", "Instant",
    "Target creature gains hexproof until end of turn."
  ]

private def rfExileGyCardInstant : CardDef :=
  fromOracle [
    "Cremate Reinforce Test", "{B}", "Instant",
    "Exile target card from a graveyard."
  ]

/-! ### 1. Parser, AST, `KeywordAbility`, `ActivatedAbility`, `HasTextChange`, & `ToOracle` Round-Trips -/

#guard
  let wCost := CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .white)
  let gCost := CostSpec.ofMana (ManaCost.ofGenericAndColor 2 .green)
  let xCost := CostSpec.ofMana { symbols := #[.x, .colored .white, .colored .white] }
  let kw1 := Keyword.reinforce 1 wCost
  let kw2 := Keyword.reinforce 2 gCost
  let kwX := Keyword.reinforceX xCost
  let tag := KeywordTag.param .reinforce
  -- ParamKeywordTag & KeywordTag round-trips
  ParamKeywordTag.reinforce.oracleName == "reinforce" &&
  ParamKeywordTag.ofOracle? "reinforce" == some .reinforce &&
  ParamKeywordTag.ofOracle? "REINFORCE" == some .reinforce &&
  KeywordTag.ofOracle? "reinforce" == some tag &&
  -- KeywordAbility metadata & helpers
  !kw1.isCumulative &&
  !kwX.isCumulative &&
  kw1.matchesTag tag &&
  kwX.matchesTag tag &&
  !Keyword.flying.matchesTag tag &&
  kw1.displayOrder == 157 &&
  kwX.displayOrder == 157 &&
  KeywordAbility.hasReinforce #[Keyword.flying, kw1] &&
  KeywordAbility.hasReinforce #[kwX] &&
  !KeywordAbility.hasReinforce #[Keyword.flying, KeywordAbility.outlast wCost] &&
  KeywordAbility.reinforceAbilities #[Keyword.flying, kw1, kw2, kwX] ==
    #[(some 1, wCost), (some 2, gCost), (none, xCost)] &&
  -- Non-cumulative merge deduplicates identical entries while keeping distinct entries
  KeywordAbility.merge #[kw1] #[kw1] == #[kw1] &&
  KeywordAbility.merge #[kw1] #[kw2] == #[kw1, kw2] &&
  KeywordAbility.merge #[kw1] #[kwX] == #[kw1, kwX] &&
  -- KeywordAbility.expand & ActivatedAbility.reinforceAbility properties
  (let exp1 := KeywordAbility.expand kw1
   let ab1 := ActivatedAbility.reinforceAbility (some 1) wCost
   let expX := KeywordAbility.expand kwX
   let abX := ActivatedAbility.reinforceAbility none xCost
   exp1.activatedAbilities == #[ab1] &&
   exp1.triggeredAbilities.isEmpty &&
   exp1.staticAbilities.isEmpty &&
   exp1.specialActions.isEmpty &&
   exp1.additionalCosts.isEmpty &&
   exp1.alternativeCosts.isEmpty &&
   exp1.spellInstructions.isEmpty &&
   ab1.isReinforce &&
   ab1.isFromHand &&
   !ab1.isSorcerySpeed &&
   !ab1.isCycling &&
   !ab1.isManaAbility &&
   ab1.activeZones == #[.hand] &&
   ab1.cost.discardSource &&
   ab1.effect.targets == TargetSpec.creature &&
   expX.activatedAbilities == #[abX] &&
   abX.isReinforce &&
   abX.isFromHand &&
   !abX.isManaAbility &&
   abX.effect.body == .permanent (.modifyCounters (.put .plusOnePlusOne .chosenX) (.target 0))) &&
  -- HasTextChange: mana-cost immune; non-mana color words & creature types transform (CR 612.2)
  (let whiteToBlue : Array TextChange := #[.replaceColorWord .white .blue]
   let gobToElf : Array TextChange := #[.replaceCreatureType .goblin .elf]
   let discWhiteKw := rfDiscardWhite.keywords[0]!
   let sacGobKw := rfSacGoblin.keywords[0]!
   HasTextChange.applyTextChanges whiteToBlue kw1 == kw1 &&
   HasTextChange.applyTextChanges whiteToBlue kwX == kwX &&
   HasTextChange.applyTextChanges whiteToBlue discWhiteKw != discWhiteKw &&
   (ToOracle.toOracle { capitalize := true } (HasTextChange.applyTextChanges whiteToBlue discWhiteKw) ==
      "Reinforce 1—Discard a blue card.") &&
   HasTextChange.applyTextChanges gobToElf sacGobKw != sacGobKw &&
   (ToOracle.toOracle { capitalize := true } (HasTextChange.applyTextChanges gobToElf sacGobKw) ==
      "Reinforce 1—Sacrifice an Elf.")) &&
  -- Negative parse guards
  Parser.parseKeywordAbility "Reinforce" == none &&
  Parser.parseKeywordAbility "Reinforce 1" == none &&
  Parser.parseKeywordAbility "Reinforce —{W}" == none &&
  Parser.parseKeywordAbility "Reinforce 1—" == none &&
  Parser.parseKeywordAbility "Reinforce two—{W}" == none &&
  Parser.parseKeywordAbility "Reinforce -1—{W}" == none &&
  Parser.parseKeywordAbility "Reinforce 1 {W}" == none &&
  Parser.parseKeywordAbility "Reinforce 1—notacost" == none &&
  -- Canonical ToOracle round-trip across all fixtures
  [rfMosquitoGuard, rfBurrentonBombardier, rfEarthbrawn, rfSwellOfCourage, rfHuntingTriad,
   rfRusticClachan, rfFowlStrike, rfZeroCount, rfFreeCost, rfHybridCost, rfPhyrexianCost,
   rfPayLife, rfDiscardOther, rfManaDiscard, rfDiscardWhite, rfSacGoblin, rfTapCreature,
   rfMillTwo, rfDoubleDiscard, rfExileSelfHand, rfTapSelfCost, rfUntapSelfCost, rfDualDistinct,
   rfCoexistExplicit, rfStaticHandGrant, rfStaticBfGrant, rfStaticNonManaGrant,
   rfStaticMultiItemGrant, rfEquipGrant, rfAuraGrant, rfTempGrantSpell, rfTempNonManaGrantSpell,
   rfTokenCreator, rfMaxSpeedCard, rfSolvedCase, rfInfinityCard, rfBackupCard, rfMorphReinforce,
   rfStaticLoseRfW, rfLoseRfWSpell, rfCantHaveRfW, rfPredDepVigilance, rfPredBuff,
   rfWithoutCantBlock, rfHandCostReducer].all rfRoundtripOk &&
  rfMosquitoGuard.renderFullOracle.contains "Reinforce 1—{1}{W}" &&
  rfBurrentonBombardier.renderFullOracle.contains "Reinforce 2—{2}{W}" &&
  rfEarthbrawn.renderFullOracle.contains "Reinforce 1—{1}{G}" &&
  rfSwellOfCourage.renderFullOracle.contains "Reinforce X—{X}{W}{W}" &&
  rfHuntingTriad.renderFullOracle.contains "Reinforce 3—{3}{G}" &&
  rfRusticClachan.renderFullOracle.contains "Reinforce 1—{1}{W}" &&
  rfFowlStrike.renderFullOracle.contains "Reinforce 2—{2}{G}" &&
  rfZeroCount.renderFullOracle.contains "Reinforce 0—{W}" &&
  rfFreeCost.renderFullOracle.contains "Reinforce 1—{0}" &&
  rfPayLife.renderFullOracle.contains "Reinforce 1—Pay 2 life." &&
  rfManaDiscard.renderFullOracle.contains "Reinforce 1—{1}, Discard a card." &&
  rfStaticHandGrant.renderFullOracle.contains "Creature cards in your hand have reinforce 2—{2}{G}." &&
  rfStaticBfGrant.renderFullOracle.contains "Creatures you control have reinforce 1—{W}." &&
  rfStaticNonManaGrant.renderFullOracle.contains "Creatures you control have \"Reinforce 1—Pay 2 life.\"" &&
  rfTempGrantSpell.renderFullOracle.contains "Target creature gains reinforce 1—{W} until end of turn." &&
  rfTempNonManaGrantSpell.renderFullOracle.contains "Target creature gains \"Reinforce 1—{1}, Discard a card.\" until end of turn." &&
  rfLoseRfWSpell.renderFullOracle.contains "Target creature loses reinforce 1—{W} until end of turn." &&
  rfCantHaveRfW.renderFullOracle.contains "Creatures your opponents control can't have reinforce 1—{W}."

/-! ### 2. Core CR 702.77a Gameplay: Hand-Zone Instant Speed, Cost Discard, `Reinforce X`/`0`, Card Types & Targeting -/

-- 2a. Basic activation, immediate cost discard before priority, discard vs. cycling triggers,
-- non-spell nature (no Prowess / works under Silence), and instant-speed combat & opponent-turn timing.
#guard
  -- (i) Activate Mosquito Guard (`Reinforce 1—{1}{W}`) from hand targeting own Bear:
  --     card is ALREADY in graveyard while Reinforce sits on the stack; triggers discard watcher,
  --     does NOT trigger cycling watcher or Prowess; resolves putting 1 +1/+1 counter on Bear.
  let (g0, bearId) := rfAddPerm
    (addPermanent (addPermanent (addPermanent (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfMosquitoGuard ⟨0⟩)
      rfProwessMonk ⟨0⟩ ⟨0⟩) rfDiscardWatcher ⟨0⟩ ⟨0⟩) rfCycleWatcher ⟨0⟩ ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let mgObj := handCardNamed g0 ⟨0⟩ "Mosquito Guard Reinforce Test"
  let rfIdx := (rfReinforceIdx? g0 mgObj).get!
  let lifeBefore := (g0.player ⟨0⟩).life
  let gStack := rfActivateToStack g0 ⟨0⟩ mgObj.id rfIdx bearId
  -- While Reinforce is on the stack (before resolution): Mosquito Guard is already discarded to graveyard!
  let onStackOk :=
    (gStack.handObjects ⟨0⟩).isEmpty &&
    (gStack.player ⟨0⟩).graveyard.any (fun id => (gStack.object! id).name == "Mosquito Guard Reinforce Test") &&
    (gStack.object! bearId).status.plusOnePlusOne == 0 &&
    -- Discard trigger fired (on stack alongside Reinforce), cycling trigger did NOT, Prowess did NOT!
    gStack.stack.size == 2 &&
    gStack.power (namedPermanent gStack "Prowess Monk Reinforce Test") == 1
  let gDone := Idle.settle gStack 30
  let resolvedOk :=
    (gDone.object! bearId).status.plusOnePlusOne == 1 &&
    gDone.power (gDone.object! bearId) == 3 &&
    gDone.toughness (gDone.object! bearId) == 3 &&
    -- Exactly +1 life from Discard Scribe (0 from Cycle Scribe)
    (gDone.player ⟨0⟩).life == lifeBefore + 1 &&
    gDone.power (namedPermanent gDone "Prowess Monk Reinforce Test") == 1
  -- (ii) Works under `cantCastSpellsThisTurn` (Silence) because Reinforce is an activated ability, not a spell!
  let (gSil0, silBearId) := rfAddPerm
    (addToHand (addToHand (rfEveryColor rfMain ⟨1⟩ 6) rfSilenceLock ⟨0⟩) rfMosquitoGuard ⟨1⟩)
    rfVanillaBear ⟨1⟩
  let gSil0 := rfEveryColor gSil0 ⟨0⟩ 4
  let silId := (handCardNamed gSil0 ⟨0⟩ "Silence Lock Reinforce Test").id
  let gSilLocked := Idle.settle (mustApply (mustApply gSil0 ⟨0⟩ (.cast silId)) ⟨0⟩ .pay) 20
  let gSilP1Prio := mustApply gSilLocked ⟨0⟩ .pass
  let mgP1 := handCardNamed gSilP1Prio ⟨1⟩ "Mosquito Guard Reinforce Test"
  let mgP1Idx := (rfReinforceIdx? gSilP1Prio mgP1).get!
  -- P1 cannot cast Mosquito Guard, CAN activate Reinforce on P0's turn!
  let gSilRfDone := Idle.settle (rfActivateToStack gSilP1Prio ⟨1⟩ mgP1.id mgP1Idx silBearId) 20
  let silenceAndOppTurnOk :=
    !(gSilP1Prio.castSpell ⟨1⟩ mgP1.id).isOk &&
    (gSilRfDone.object! silBearId).status.plusOnePlusOne == 1
  -- (iii) Instant-speed combat trick during Declare Blockers (pumps blocker 2/2 -> 4/4 via Bombardier to win combat!)
  let (gCb0, atkId) := rfAddPerm rfMain rfVanillaBear ⟨0⟩ (sick := false)
  let (gCb1, blkId) := rfAddPerm (addToHand gCb0 rfBurrentonBombardier ⟨1⟩)
    rfVanillaBear ⟨1⟩ (sick := false)
  let gCbAtk := rfWaitForPending gCb1 .declareAttackers
  let gCbDecl := mustApply gCbAtk ⟨0⟩ (.declareAttackers #[atkId] (some ⟨1⟩) #[] #[] #[])
  let gCbBlkStep := rfWaitForPending gCbDecl .declareBlockers
  let gCbBlocked := mustApply gCbBlkStep ⟨1⟩ (.declareBlockers #[(blkId, atkId)])
  let gCbP1Prio := rfEveryColor (mustApply gCbBlocked ⟨0⟩ .pass) ⟨1⟩ 6
  let bbObj := handCardNamed gCbP1Prio ⟨1⟩ "Burrenton Bombardier Reinforce Test"
  let bbIdx := (rfReinforceIdx? gCbP1Prio bbObj).get!
  let gCbReinforced := Idle.settle (rfActivateToStack gCbP1Prio ⟨1⟩ bbObj.id bbIdx blkId) 20
  let gCbAfter := rfAdvanceToStep gCbReinforced ⟨0⟩ .postcombatMain
  let combatTrickOk :=
    (gCbReinforced.object! blkId).status.plusOnePlusOne == 2 &&
    onBattlefield gCbAfter "Vanilla Bear Reinforce Test" &&
    gCbAfter.battlefield.size == 1 &&
    gCbAfter.controlledBy (gCbAfter.battlefield[0]!) ⟨1⟩
  -- (iv) Instant-speed timing during upkeep, end step, and while another spell is on the stack!
  let (gTim0, timBearId) := rfAddPerm (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfMosquitoGuard ⟨0⟩) rfVanillaBear ⟨0⟩
  let gUpkeep := rfEveryColor (rfAdvanceToStep gTim0 ⟨0⟩ .upkeep) ⟨0⟩ 6
  let mgUp := handCardNamed gUpkeep ⟨0⟩ "Mosquito Guard Reinforce Test"
  let gUpDone := Idle.settle (rfActivateToStack gUpkeep ⟨0⟩ mgUp.id (rfReinforceIdx? gUpkeep mgUp).get! timBearId) 20
  let gEndStep := rfEveryColor (rfAdvanceToStep gTim0 ⟨0⟩ .end) ⟨0⟩ 6
  let mgEnd := handCardNamed gEndStep ⟨0⟩ "Mosquito Guard Reinforce Test"
  let gEndDone := Idle.settle (rfActivateToStack gEndStep ⟨0⟩ mgEnd.id (rfReinforceIdx? gEndStep mgEnd).get! timBearId) 20
  let gResp0 := addToHand gTim0 rfEarthbrawn ⟨0⟩
  let ebRespId := (handCardNamed gResp0 ⟨0⟩ "Earthbrawn Reinforce Test").id
  let gRespSpellOnStack := mustApply (proposeTargeted gResp0 ⟨0⟩ ebRespId (.permanent timBearId)) ⟨0⟩ .pay
  let mgResp := handCardNamed gRespSpellOnStack ⟨0⟩ "Mosquito Guard Reinforce Test"
  let gRespDone := Idle.settle
    (rfActivateToStack gRespSpellOnStack ⟨0⟩ mgResp.id (rfReinforceIdx? gRespSpellOnStack mgResp).get! timBearId) 30
  let timingOk :=
    (gUpDone.object! timBearId).status.plusOnePlusOne == 1 &&
    (gEndDone.object! timBearId).status.plusOnePlusOne == 1 &&
    (gRespDone.object! timBearId).status.plusOnePlusOne == 1 &&
    gRespDone.power (gRespDone.object! timBearId) == 6 -- 2 base + 1 counter + 3 Earthbrawn!
  onStackOk && resolvedOk && silenceAndOppTurnOk && combatTrickOk && timingOk

-- 2b. All card types (Instant *Earthbrawn*/*Fowl Strike*, Kindred Sorcery *Hunting Triad*,
-- Land *Rustic Clachan* after land drop), `Reinforce X—{X}{W}{W}` (*Swell of Courage* X=3 & X=0),
-- `Reinforce 0—{W}`, and `Reinforce 1—{0}`.
#guard
  -- (i) Instant (*Earthbrawn*): can Reinforce from hand OR cast normally as an Instant!
  let (gEb0, ebBearId) := rfAddPerm (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfEarthbrawn ⟨0⟩) rfVanillaBear ⟨0⟩
  let ebObj := handCardNamed gEb0 ⟨0⟩ "Earthbrawn Reinforce Test"
  let gEbRf := Idle.settle (rfActivateToStack gEb0 ⟨0⟩ ebObj.id (rfReinforceIdx? gEb0 ebObj).get! ebBearId) 20
  let gEbCast := Idle.settle (mustApply (proposeTargeted gEb0 ⟨0⟩ ebObj.id (.permanent ebBearId)) ⟨0⟩ .pay) 20
  let instantOk :=
    (gEbRf.object! ebBearId).status.plusOnePlusOne == 1 &&
    gEbRf.power (gEbRf.object! ebBearId) == 3 &&
    (gEbCast.object! ebBearId).status.plusOnePlusOne == 0 &&
    gEbCast.power (gEbCast.object! ebBearId) == 5
  -- (ii) Kindred Sorcery (*Hunting Triad* `Reinforce 3—{3}{G}`) works at instant speed (end step)!
  let (gHt0, htBearId) := rfAddPerm (addToHand (rfEveryColor rfMain ⟨0⟩ 8) rfHuntingTriad ⟨0⟩) rfVanillaBear ⟨0⟩
  let gHtEnd := rfEveryColor (rfAdvanceToStep gHt0 ⟨0⟩ .end) ⟨0⟩ 8
  let htObj := handCardNamed gHtEnd ⟨0⟩ "Hunting Triad Reinforce Test"
  let gHtDone := Idle.settle (rfActivateToStack gHtEnd ⟨0⟩ htObj.id (rfReinforceIdx? gHtEnd htObj).get! htBearId) 20
  let kindredSorceryOk := (gHtDone.object! htBearId).status.plusOnePlusOne == 3
  -- (iii) Land (*Rustic Clachan* `Reinforce 1—{1}{W}`): works even after land play used,
  --       and reinforcing does NOT consume your land play for the turn!
  let (gRc0, rcBearId) := rfAddPerm
    (addToHand (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfRusticClachan ⟨0⟩) plains ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let rcObj := handCardNamed gRc0 ⟨0⟩ "Rustic Clachan Reinforce Test"
  let gRcAfterRf := Idle.settle (rfActivateToStack gRc0 ⟨0⟩ rcObj.id (rfReinforceIdx? gRc0 rcObj).get! rcBearId) 20
  let plId := (handCardNamed gRcAfterRf ⟨0⟩ "Plains").id
  let gRcPlayedLand := mustApply gRcAfterRf ⟨0⟩ (.playLand plId)
  let gRcUsedLand := gRc0.recordLandPlayed ⟨0⟩
  let gRcRfAfterLand := Idle.settle
    (rfActivateToStack gRcUsedLand ⟨0⟩ rcObj.id (rfReinforceIdx? gRcUsedLand rcObj).get! rcBearId) 20
  let landOk :=
    (gRcAfterRf.object! rcBearId).status.plusOnePlusOne == 1 &&
    onBattlefield gRcPlayedLand "Plains" &&
    (gRcRfAfterLand.object! rcBearId).status.plusOnePlusOne == 1
  -- (iv) *Swell of Courage* (`Reinforce X—{X}{W}{W}`): X=3 puts 3 counters and spends 5 mana;
  --      X=0 spends {W}{W}, discards card, puts 0 counters without triggering Counter Scribe or Hardened Scales;
  --      casting normally gives team +2/+2!
  let (gSw0, swBearId) := rfAddPerm
    (addPermanent (addPermanent (addToHand (rfEveryColor rfMain ⟨0⟩ 8) rfSwellOfCourage ⟨0⟩)
      rfCounterWatcher ⟨0⟩ ⟨0⟩) rfHardenedScales ⟨0⟩ ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let swObj := handCardNamed gSw0 ⟨0⟩ "Swell of Courage Reinforce Test"
  let swIdx := (rfReinforceIdx? gSw0 swObj).get!
  let swLife0 := (gSw0.player ⟨0⟩).life
  let gSw3 := Idle.settle (rfActivateXToStack gSw0 ⟨0⟩ swObj.id swIdx 3 swBearId) 30
  let gSw0X := Idle.settle (rfActivateXToStack gSw0 ⟨0⟩ swObj.id swIdx 0 swBearId) 30
  let gSwCast := Idle.settle (mustApply (mustApply gSw0 ⟨0⟩ (.cast swObj.id)) ⟨0⟩ .pay) 20
  let swellOk :=
    -- X=3 + Hardened Scales = 4 counters, Counter Scribe triggers (+1 life)
    (gSw3.object! swBearId).status.plusOnePlusOne == 4 &&
    (gSw3.player ⟨0⟩).life == swLife0 + 1 &&
    -- X=0 puts 0 counters even with Hardened Scales & Counter Scribe (CR 122.6: no "one or more")
    (gSw0X.object! swBearId).status.plusOnePlusOne == 0 &&
    (gSw0X.player ⟨0⟩).life == swLife0 &&
    (gSw0X.handObjects ⟨0⟩).isEmpty &&
    -- Normal cast pumps Bear to 4/4 with 0 counters
    (gSwCast.object! swBearId).status.plusOnePlusOne == 0 &&
    gSwCast.power (gSwCast.object! swBearId) == 4
  -- (v) `Reinforce 0—{W}` (requires legal target, discards card, puts 0 counters even with Hardened Scales / Counter Scribe)
  --     and `Reinforce 1—{0}` (0 mana cost, still discards card and puts 1 counter)!
  let (gZ0, zBearId) := rfAddPerm
    (addPermanent (addPermanent (addToHand (rfEveryColor rfMain ⟨0⟩ 4) rfZeroCount ⟨0⟩)
      rfCounterWatcher ⟨0⟩ ⟨0⟩) rfHardenedScales ⟨0⟩ ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let zObj := handCardNamed gZ0 ⟨0⟩ "Zero Reinforce Test"
  let zLife0 := (gZ0.player ⟨0⟩).life
  let gZDone := Idle.settle (rfActivateToStack gZ0 ⟨0⟩ zObj.id (rfReinforceIdx? gZ0 zObj).get! zBearId) 20
  let (gF0, fBearId) := rfAddPerm (addToHand rfMain rfFreeCost ⟨0⟩) rfVanillaBear ⟨0⟩
  let fObj := handCardNamed gF0 ⟨0⟩ "Free Reinforce Test"
  let gFDone := Idle.settle (rfActivateToStack gF0 ⟨0⟩ fObj.id (rfReinforceIdx? gF0 fObj).get! fBearId) 20
  let zeroAndFreeOk :=
    (gZDone.object! zBearId).status.plusOnePlusOne == 0 &&
    (gZDone.player ⟨0⟩).life == zLife0 &&
    (gZDone.handObjects ⟨0⟩).isEmpty &&
    (gFDone.object! fBearId).status.plusOnePlusOne == 1 &&
    (gFDone.handObjects ⟨0⟩).isEmpty
  instantOk && kindredSorceryOk && landOk && swellOk && zeroAndFreeOk

-- 2c. Targeting (own vs. opponent's creature, crime CR 700.13, Ward CR 702.21a, no-creature &
-- noncreature rejection, Shroud CR 702.18a, opponent's Hexproof CR 702.11b, Protection CR 702.16b
-- from source card color/type vs. colorless Land) & CR 702.77a zone exclusivity!
#guard
  -- (i) Opponent's creature is a legal target: commits a crime (CR 700.13) & triggers Ward (CR 702.21a)!
  let (gOpp0, oppWardId) := rfAddPerm
    (addPermanent (addToHand (rfEveryColor rfMain ⟨0⟩ 8) rfMosquitoGuard ⟨0⟩) rfCrimeWatcher ⟨0⟩ ⟨0⟩)
    rfWardBear ⟨1⟩
  let oppMg := handCardNamed gOpp0 ⟨0⟩ "Mosquito Guard Reinforce Test"
  let oppLife0 := (gOpp0.player ⟨0⟩).life
  let gOppStack := rfActivateToStack gOpp0 ⟨0⟩ oppMg.id (rfReinforceIdx? gOpp0 oppMg).get! oppWardId
  -- Decline Ward {2} -> Reinforce countered by Ward; crime still committed (+1 life)!
  let gOppDecline := rfResolveDeclining gOppStack
  -- Pay Ward {2} -> Reinforce resolves putting +1/+1 counter on opponent's Ward Bear!
  let gOppPay := rfResolveAccepting gOppStack
  let oppTargetOk :=
    (gOppDecline.object! oppWardId).status.plusOnePlusOne == 0 &&
    (gOppDecline.player ⟨0⟩).life == oppLife0 + 1 &&
    (gOppPay.object! oppWardId).status.plusOnePlusOne == 1 &&
    (gOppPay.player ⟨0⟩).life == oppLife0 + 1
  -- (ii) Empty board & noncreature permanents (Artifact, uncrewed Vehicle): cannot activate Reinforce!
  let gEmpty := addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfMosquitoGuard ⟨0⟩
  let eMg := handCardNamed gEmpty ⟨0⟩ "Mosquito Guard Reinforce Test"
  let eIdx := (rfReinforceIdx? gEmpty eMg).get!
  let (gNonCr, _) := rfAddPerm (addPermanent gEmpty rfNoncreatureArtifact ⟨0⟩ ⟨0⟩) rfVehicle ⟨0⟩
  let noTargetOk :=
    !(gEmpty.activateAbility ⟨0⟩ eMg.id eIdx).isOk &&
    !(gNonCr.activateAbility ⟨0⟩ eMg.id eIdx).isOk
  -- (iii) Shroud (blocks all), Opponent's Hexproof (blocks opponent, allows controller),
  --       Protection from white (blocks white Mosquito Guard, allows colorless Land Rustic Clachan!),
  --       Protection from creatures (blocks creature Mosquito Guard, allows Instant Earthbrawn!)
  let (gShr, _) := rfAddPerm gEmpty rfShroudBear ⟨0⟩
  let (gHexOpp, _) := rfAddPerm gEmpty rfHexproofBear ⟨1⟩
  let (gHexOwn, hexOwnId) := rfAddPerm gEmpty rfHexproofBear ⟨0⟩
  let gHexOwnDone := Idle.settle (rfActivateToStack gHexOwn ⟨0⟩ eMg.id eIdx hexOwnId) 20
  let (gProW, proWId) := rfAddPerm (addToHand gEmpty rfRusticClachan ⟨0⟩) rfProWhiteKnight ⟨0⟩
  let rcProW := handCardNamed gProW ⟨0⟩ "Rustic Clachan Reinforce Test"
  let gProWRcDone := Idle.settle
    (rfActivateToStack gProW ⟨0⟩ rcProW.id (rfReinforceIdx? gProW rcProW).get! proWId) 20
  let (gProCr, proCrId) := rfAddPerm (addToHand gEmpty rfEarthbrawn ⟨0⟩) rfProCreatureKnight ⟨0⟩
  let ebProCr := handCardNamed gProCr ⟨0⟩ "Earthbrawn Reinforce Test"
  let gProCrEbDone := Idle.settle
    (rfActivateToStack gProCr ⟨0⟩ ebProCr.id (rfReinforceIdx? gProCr ebProCr).get! proCrId) 20
  let protectionShroudHexOk :=
    !(gShr.activateAbility ⟨0⟩ eMg.id eIdx).isOk &&
    !(gHexOpp.activateAbility ⟨0⟩ eMg.id eIdx).isOk &&
    (gHexOwnDone.object! hexOwnId).status.plusOnePlusOne == 1 &&
    !(gProW.activateAbility ⟨0⟩ eMg.id eIdx).isOk &&
    (gProWRcDone.object! proWId).status.plusOnePlusOne == 1 &&
    !(gProCr.activateAbility ⟨0⟩ eMg.id eIdx).isOk &&
    (gProCrEbDone.object! proCrId).status.plusOnePlusOne == 1
  -- (iv) CR 702.77a zone exclusivity: cannot activate Reinforce from battlefield, graveyard, exile,
  --      library, stack, or opponent's hand!
  let (gZBase, _) := rfAddPerm (rfEveryColor rfMain ⟨0⟩ 6) rfVanillaBear ⟨0⟩
  let (gZBf, bfMgId) := rfAddPerm gZBase rfMosquitoGuard ⟨0⟩
  let gZGy := addToGraveyard gZBase rfMosquitoGuard ⟨0⟩
  let gyMgId := (gZGy.player ⟨0⟩).graveyard[0]!
  let gZEx := insertObject gZBase rfMosquitoGuard ⟨0⟩ .exile
  let exMgId := (gZEx.objects.find? (fun o => o.zone == .exile && o.name == "Mosquito Guard Reinforce Test")).get!.id
  let gZLib := addToLibraryTop gZBase rfMosquitoGuard ⟨0⟩
  let libMgId := (gZLib.player ⟨0⟩).library.back!
  let gZStack0 := addToHand gZBase rfMosquitoGuard ⟨0⟩
  let stCardId := (handCardNamed gZStack0 ⟨0⟩ "Mosquito Guard Reinforce Test").id
  let gZStack := mustApply (mustApply gZStack0 ⟨0⟩ (.cast stCardId)) ⟨0⟩ .pay
  let stackMgId := gZStack.stack[0]!.objectId
  let gZOppHand := addToHand gZBase rfMosquitoGuard ⟨1⟩
  let oppHandMgId := (handCardNamed gZOppHand ⟨1⟩ "Mosquito Guard Reinforce Test").id
  let zoneExclusivityOk :=
    !(gZBf.activateAbility ⟨0⟩ bfMgId (rfReinforceIdx? gZBf (gZBf.object! bfMgId)).get!).isOk &&
    !(gZGy.activateAbility ⟨0⟩ gyMgId (rfReinforceIdx? gZGy (gZGy.object! gyMgId)).get!).isOk &&
    !(gZEx.activateAbility ⟨0⟩ exMgId (rfReinforceIdx? gZEx (gZEx.object! exMgId)).get!).isOk &&
    !(gZLib.activateAbility ⟨0⟩ libMgId (rfReinforceIdx? gZLib (gZLib.object! libMgId)).get!).isOk &&
    !(gZStack.activateAbility ⟨0⟩ stackMgId (rfReinforceIdx? gZStack (gZStack.object! stackMgId)).get!).isOk &&
    !(gZOppHand.activateAbility ⟨0⟩ oppHandMgId (rfReinforceIdx? gZOppHand (gZOppHand.object! oppHandMgId)).get!).isOk
  oppTargetOk && noTargetOk && protectionShroudHexOk && zoneExclusivityOk

/-! ### 3. CR 702.77b Multi-Zone Existence, *Necrotic Ooze*, *Pithing Needle*, Split Second, & Cost Reductions -/

#guard
  -- (i) CR 702.77b: Reinforce continues to exist as an activated ability across ALL zones
  --     (hand, battlefield, graveyard, exile, library, stack)!
  let (g0, bearId) := rfAddPerm (rfEveryColor rfMain ⟨0⟩ 6) rfVanillaBear ⟨0⟩
  let gHand := addToHand g0 rfMosquitoGuard ⟨0⟩
  let (gBf, bfId) := rfAddPerm g0 rfMosquitoGuard ⟨0⟩
  let gGy := addToGraveyard g0 rfMosquitoGuard ⟨0⟩
  let gEx := insertObject g0 rfMosquitoGuard ⟨0⟩ .exile
  let gLib := addToLibraryTop g0 rfMosquitoGuard ⟨0⟩
  let hObj := handCardNamed gHand ⟨0⟩ "Mosquito Guard Reinforce Test"
  let gSt := mustApply (mustApply gHand ⟨0⟩ (.cast hObj.id)) ⟨0⟩ .pay
  let allZonesExistOk :=
    (rfReinforceIdx? gHand hObj).isSome &&
    (rfReinforceIdx? gBf (gBf.object! bfId)).isSome &&
    (rfReinforceIdx? gGy (gGy.object! (gGy.player ⟨0⟩).graveyard[0]!)).isSome &&
    (rfReinforceIdx? gEx (gEx.objects.find? (fun o => o.zone == .exile && o.name == "Mosquito Guard Reinforce Test")).get!).isSome &&
    (rfReinforceIdx? gLib (gLib.object! (gLib.player ⟨0⟩).library.back!)).isSome &&
    (rfReinforceIdx? gSt (gSt.object! gSt.stack[0]!.objectId)).isSome &&
    gBf.hasReinforce (gBf.object! bfId) &&
    gGy.hasReinforce (gGy.object! (gGy.player ⟨0⟩).graveyard[0]!)
  -- (ii) CR 702.77b *Necrotic Ooze* (`copyActivatedFrom`): copies Reinforce from a creature card
  --      in your graveyard onto the battlefield (exists in `activatedAbilitiesOf` per 702.77b,
  --      cannot be activated from the battlefield per 702.77a)!
  let (gOoze, oozeId) := rfAddPerm gGy rfNecroticOoze ⟨0⟩
  let oozeObj := gOoze.object! oozeId
  let oozeOk :=
    match rfReinforceIdx? gOoze oozeObj with
    | some oIdx =>
      (gOoze.activatedAbilitiesOf oozeObj)[oIdx]!.isReinforce &&
      !(gOoze.activateAbility ⟨0⟩ oozeId oIdx).isOk
    | none => false
  -- (iii) *Pithing Needle* naming Mosquito Guard blocks Reinforce from hand (CR 602.5 / 702.77b),
  --       while naming a different card does NOT block it!
  let (gPn0, pnId) := rfAddPerm gHand rfPithingNeedle ⟨1⟩
  let gPnBlocked := gPn0.change (.object pnId (.chosenName (some "Mosquito Guard Reinforce Test")))
  let gPnOther := gPn0.change (.object pnId (.chosenName (some "Vanilla Bear Reinforce Test")))
  let hIdx := (rfReinforceIdx? gHand hObj).get!
  let gPnOtherDone := Idle.settle (rfActivateToStack gPnOther ⟨0⟩ hObj.id hIdx bearId) 20
  let needleOk :=
    !(gPnBlocked.activateAbility ⟨0⟩ hObj.id hIdx).isOk &&
    (gPnOtherDone.object! bearId).status.plusOnePlusOne == 1
  -- (iv) Split Second (CR 702.61a) blocks activating Reinforce from hand!
  let gSs0 := addToHand gHand rfSplitSecondSpell ⟨0⟩
  let ssId := (handCardNamed gSs0 ⟨0⟩ "Sudden Pause Reinforce Test").id
  let gSsOnStack := mustApply (mustApply gSs0 ⟨0⟩ (.cast ssId)) ⟨0⟩ .pay
  let splitSecondOk := !(gSsOnStack.activateAbility ⟨0⟩ hObj.id hIdx).isOk
  -- (v) *Training Grounds* (`creatures you control`) does NOT reduce Reinforce in hand (CR 109.2),
  --     while `"Activated abilities of cards in your hand cost {1} less to activate."` reduces
  --     both `Reinforce 2—{2}{W}` (-> `{1}{W}`) and `Reinforce X—{X}{W}{W}` with X=2 (`{2}{W}{W}` -> `{1}{W}{W}`,
  --     still placing 2 +1/+1 counters per CR 601.2f)!
  let (gTg0, tgBearId) := rfAddPerm
    (addPermanent (addToHand (withMana rfMain ⟨0⟩ .white 2) rfBurrentonBombardier ⟨0⟩)
      rfTrainingGrounds ⟨0⟩ ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let tgBb := handCardNamed gTg0 ⟨0⟩ "Burrenton Bombardier Reinforce Test"
  let tgBbIdx := (rfReinforceIdx? gTg0 tgBb).get!
  -- Only {W}{W} available; Bombardier costs {2}{W} and Training Grounds does NOT reduce hand cards -> pay reverses!
  let gTgTarget := mustApply (mustApply gTg0 ⟨0⟩ (.activate tgBb.id tgBbIdx)) ⟨0⟩ (.target (.permanent tgBearId))
  let gTgAfterPay := mustApply gTgTarget ⟨0⟩ .pay
  let (gHr0, hrBearId) := rfAddPerm
    (addPermanent (addToHand (withMana rfMain ⟨0⟩ .white 2) rfBurrentonBombardier ⟨0⟩)
      rfHandCostReducer ⟨0⟩ ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let hrBb := handCardNamed gHr0 ⟨0⟩ "Burrenton Bombardier Reinforce Test"
  let gHrDone := Idle.settle (rfActivateToStack gHr0 ⟨0⟩ hrBb.id (rfReinforceIdx? gHr0 hrBb).get! hrBearId) 20
  let (gHrX0, hrXBearId) := rfAddPerm
    (addPermanent (addToHand (withMana rfMain ⟨0⟩ .white 3) rfSwellOfCourage ⟨0⟩)
      rfHandCostReducer ⟨0⟩ ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let hrSw := handCardNamed gHrX0 ⟨0⟩ "Swell of Courage Reinforce Test"
  -- Only {W}{W}{W} (3 mana), Swell X=2 normally costs {2}{W}{W} (4 mana), reduced by {1} -> {1}{W}{W} (3 mana), still puts 2 counters!
  let gHrXDone := Idle.settle (rfActivateXToStack gHrX0 ⟨0⟩ hrSw.id (rfReinforceIdx? gHrX0 hrSw).get! 2 hrXBearId) 20
  let costReductionOk :=
    gTgAfterPay.stack.isEmpty &&
    gTgAfterPay.pending == .none &&
    (gTgAfterPay.handObjects ⟨0⟩).any (·.id == tgBb.id) &&
    (gHrDone.object! hrBearId).status.plusOnePlusOne == 2 &&
    (gHrXDone.object! hrXBearId).status.plusOnePlusOne == 2
  allZonesExistOk && oozeOk && needleOk && splitSecondOk && costReductionOk

/-! ### 4. Non-Mana Costs, CR 118.3 Fail-Closed Guards, Discard Replacements, Proposal Reversal & Multi-Instance -/

#guard
  -- (i) Pay 2 life (`Reinforce 1—Pay 2 life.`) & insufficient life rejection
  let (gLife0, lBearId) := rfAddPerm (addToHand rfMain rfPayLife ⟨0⟩) rfVanillaBear ⟨0⟩
  let plObj := handCardNamed gLife0 ⟨0⟩ "Blood Reinforce Test"
  let plIdx := (rfReinforceIdx? gLife0 plObj).get!
  let life0 := (gLife0.player ⟨0⟩).life
  let gLifeDone := Idle.settle (rfActivateToStack gLife0 ⟨0⟩ plObj.id plIdx lBearId) 20
  let gLowLife := gLife0.applyAbilityEffect ⟨0⟩ { body := .life (.set .you (.const 1)) } #[] none
  let payLifeOk :=
    (gLifeDone.object! lBearId).status.plusOnePlusOne == 1 &&
    (gLifeDone.player ⟨0⟩).life == life0 - 2 &&
    (gLifeDone.handObjects ⟨0⟩).isEmpty &&
    !(gLowLife.activateAbility ⟨0⟩ plObj.id plIdx).isOk
  -- (ii) Discard another card (`Reinforce 1—Discard a card.`): CANNOT discard itself twice (fails with 1 card in hand);
  --      succeeds with 2 cards in hand, discarding BOTH the Reinforce card and the other card!
  let (gD1, dBearId) := rfAddPerm (addToHand rfMain rfDiscardOther ⟨0⟩) rfVanillaBear ⟨0⟩
  let dObj := handCardNamed gD1 ⟨0⟩ "Mind Reinforce Test"
  let dIdx := (rfReinforceIdx? gD1 dObj).get!
  let gD2 := addToHand gD1 rfWhiteDummy ⟨0⟩
  let otherId := (handCardNamed gD2 ⟨0⟩ "White Squire Reinforce Test").id
  let gD2Step1 := mustApply (mustApply gD2 ⟨0⟩ (.activate dObj.id dIdx)) ⟨0⟩ (.target (.permanent dBearId))
  let gD2Done := Idle.settle (mustApply gD2Step1 ⟨0⟩ (.choosePermanents #[otherId])) 20
  let discardOtherOk :=
    !(gD1.activateAbility ⟨0⟩ dObj.id dIdx).isOk &&
    (gD2Done.object! dBearId).status.plusOnePlusOne == 1 &&
    (gD2Done.handObjects ⟨0⟩).isEmpty &&
    (gD2Done.player ⟨0⟩).graveyard.size == 2
  -- (iii) `{1}, Discard a card` + Sacrifice a Goblin + Tap an untapped creature + Mill two cards (CR 701.17b)
  let (gMd0, mdBearId) := rfAddPerm
    (addToHand (addToHand (rfEveryColor rfMain ⟨0⟩ 4) rfManaDiscard ⟨0⟩) rfWhiteDummy ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let mdObj := handCardNamed gMd0 ⟨0⟩ "Mana Discard Reinforce Test"
  let mdOtherId := (handCardNamed gMd0 ⟨0⟩ "White Squire Reinforce Test").id
  let gMdTgt := mustApply (mustApply gMd0 ⟨0⟩ (.activate mdObj.id (rfReinforceIdx? gMd0 mdObj).get!)) ⟨0⟩ (.target (.permanent mdBearId))
  let gMdPaid := mustApply gMdTgt ⟨0⟩ .pay
  let gMdDone := Idle.settle (mustApply gMdPaid ⟨0⟩ (.choosePermanents #[mdOtherId])) 20
  let (gSac0, sacBearId) := rfAddPerm (addToHand rfMain rfSacGoblin ⟨0⟩) rfVanillaBear ⟨0⟩
  let sacObj := handCardNamed gSac0 ⟨0⟩ "Goblin Reinforce Test"
  let sacIdx := (rfReinforceIdx? gSac0 sacObj).get!
  let (gSac1, gobId) := rfAddPerm gSac0 rfVanillaGoblin ⟨0⟩
  let gSacTgt := mustApply (mustApply gSac1 ⟨0⟩ (.activate sacObj.id sacIdx)) ⟨0⟩ (.target (.permanent sacBearId))
  let gSacDone := Idle.settle (mustApply gSacTgt ⟨0⟩ (.choosePermanents #[gobId])) 20
  let (gTap0, tapBearId) := rfAddPerm (addToHand rfMain rfTapCreature ⟨0⟩) rfVanillaBear ⟨0⟩
  let tapObj := handCardNamed gTap0 ⟨0⟩ "Convoy Reinforce Test"
  let tapIdx := (rfReinforceIdx? gTap0 tapObj).get!
  let gTapTgt := mustApply (mustApply gTap0 ⟨0⟩ (.activate tapObj.id tapIdx)) ⟨0⟩ (.target (.permanent tapBearId))
  let gTapDone := Idle.settle (mustApply gTapTgt ⟨0⟩ (.choosePermanents #[tapBearId])) 20
  let (gMill0, millBearId) := rfAddPerm (addToHand rfMain rfMillTwo ⟨0⟩) rfVanillaBear ⟨0⟩
  let millObj := handCardNamed gMill0 ⟨0⟩ "Mill Reinforce Test"
  let millIdx := (rfReinforceIdx? gMill0 millObj).get!
  let gMillEmpty := emptyLibrary gMill0 ⟨0⟩
  let libBefore := (gMill0.player ⟨0⟩).library.size
  let gMillDone := Idle.settle (rfActivateToStack gMill0 ⟨0⟩ millObj.id millIdx millBearId) 20
  let nonManaOtherOk :=
    (gMdDone.object! mdBearId).status.plusOnePlusOne == 1 &&
    !(gSac0.activateAbility ⟨0⟩ sacObj.id sacIdx).isOk &&
    (gSacDone.object! sacBearId).status.plusOnePlusOne == 1 &&
    !onBattlefield gSacDone "Goblin Grunt Reinforce Test" &&
    (gTapDone.object! tapBearId).status.plusOnePlusOne == 1 &&
    (gTapDone.object! tapBearId).status.tapped &&
    !(gMillEmpty.activateAbility ⟨0⟩ millObj.id millIdx).isOk &&
    (gMillDone.object! millBearId).status.plusOnePlusOne == 1 &&
    (gMillDone.player ⟨0⟩).library.size == libBefore - 2
  -- (iv) Hybrid `{W/G}` and Phyrexian `{W/P}` mana costs!
  let (gHyb0, hybBearId) := rfAddPerm (addToHand (withMana rfMain ⟨0⟩ .green 1) rfHybridCost ⟨0⟩) rfVanillaBear ⟨0⟩
  let hybObj := handCardNamed gHyb0 ⟨0⟩ "Hybrid Reinforce Test"
  let gHybDone := Idle.settle (rfActivateToStack gHyb0 ⟨0⟩ hybObj.id (rfReinforceIdx? gHyb0 hybObj).get! hybBearId) 20
  let (gPhy0, phyBearId) := rfAddPerm (addToHand rfMain rfPhyrexianCost ⟨0⟩) rfVanillaBear ⟨0⟩
  let phyObj := handCardNamed gPhy0 ⟨0⟩ "Phyrexian Reinforce Test"
  let phyLife0 := (gPhy0.player ⟨0⟩).life
  let gPhyTgt := mustApply (mustApply gPhy0 ⟨0⟩ (.activate phyObj.id (rfReinforceIdx? gPhy0 phyObj).get!)) ⟨0⟩ (.target (.permanent phyBearId))
  let gPhyPaid :=
    let gStep1 :=
      match gPhyTgt.pending with
      | .resolutionChoice p (.chooseBool ..) => mustApply gPhyTgt p .accept
      | _ => gPhyTgt
    let gStep2 :=
      match gStep1.pending with
      | .activateManaAbilities p => mustApply gStep1 p .pay
      | _ => gStep1
    Idle.settle gStep2 20
  let hybridPhyrexianOk :=
    (gHybDone.object! hybBearId).status.plusOnePlusOne == 1 &&
    (gPhyPaid.object! phyBearId).status.plusOnePlusOne == 1 &&
    (gPhyPaid.player ⟨0⟩).life == phyLife0 - 2
  -- (v) CR 118.3 fail-closed guards: double self-discard, discard+exile-self, `{T}` from hand, `{Q}`!
  let (gFcBase, _) := rfAddPerm (rfEveryColor rfMain ⟨0⟩ 4) rfVanillaBear ⟨0⟩
  let gFcDd := addToHand gFcBase rfDoubleDiscard ⟨0⟩
  let ddObj := handCardNamed gFcDd ⟨0⟩ "Double Discard Reinforce Test"
  let gFcEx := addToHand gFcBase rfExileSelfHand ⟨0⟩
  let exObj := handCardNamed gFcEx ⟨0⟩ "Exile Self Hand Reinforce Test"
  let gFcTap := addToHand gFcBase rfTapSelfCost ⟨0⟩
  let tpObj := handCardNamed gFcTap ⟨0⟩ "Tap Cost Reinforce Test"
  let gFcUntap := addToHand gFcBase rfUntapSelfCost ⟨0⟩
  let utObj := handCardNamed gFcUntap ⟨0⟩ "Untap Cost Reinforce Test"
  let failClosedOk :=
    !(gFcDd.activateAbility ⟨0⟩ ddObj.id (rfReinforceIdx? gFcDd ddObj).get!).isOk &&
    !(gFcEx.activateAbility ⟨0⟩ exObj.id (rfReinforceIdx? gFcEx exObj).get!).isOk &&
    !(gFcTap.activateAbility ⟨0⟩ tpObj.id (rfReinforceIdx? gFcTap tpObj).get!).isOk &&
    !(gFcUntap.activateAbility ⟨0⟩ utObj.id (rfReinforceIdx? gFcUntap utObj).get!).isOk
  -- (vi) CR 602.2 / 734.1 proposal reversal: trying to pay with insufficient mana reverses cleanly,
  --      restoring the card in hand and leaving stack empty and graveyard empty!
  let (gRev0, revBearId) := rfAddPerm (addToHand rfMain rfMosquitoGuard ⟨0⟩) rfVanillaBear ⟨0⟩
  let revMg := handCardNamed gRev0 ⟨0⟩ "Mosquito Guard Reinforce Test"
  let gRevTgt := mustApply (mustApply gRev0 ⟨0⟩ (.activate revMg.id (rfReinforceIdx? gRev0 revMg).get!)) ⟨0⟩ (.target (.permanent revBearId))
  let gRevUndone := mustApply gRevTgt ⟨0⟩ .pay
  let reversalOk :=
    gRevUndone.stack.isEmpty &&
    gRevUndone.pending == .none &&
    (gRevUndone.handObjects ⟨0⟩).any (·.id == revMg.id) &&
    (gRevUndone.player ⟨0⟩).graveyard.isEmpty
  -- (vii) *Rest in Peace* replaces discard destination with exile (still completes Reinforce & fires discard trigger!),
  --       and *Library of Leng* CANNOT replace a cost discard!
  let (gRip0, ripBearId) := rfAddPerm
    (addPermanent (addPermanent (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfMosquitoGuard ⟨0⟩)
      rfRestInPeace ⟨1⟩ ⟨1⟩) rfDiscardWatcher ⟨0⟩ ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let ripMg := handCardNamed gRip0 ⟨0⟩ "Mosquito Guard Reinforce Test"
  let ripLife0 := (gRip0.player ⟨0⟩).life
  let gRipDone := Idle.settle (rfActivateToStack gRip0 ⟨0⟩ ripMg.id (rfReinforceIdx? gRip0 ripMg).get! ripBearId) 30
  let (gLeng0, lengBearId) := rfAddPerm
    (addPermanent (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfMosquitoGuard ⟨0⟩) rfLibraryOfLeng ⟨0⟩ ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let lengMg := handCardNamed gLeng0 ⟨0⟩ "Mosquito Guard Reinforce Test"
  let gLengStack := rfActivateToStack gLeng0 ⟨0⟩ lengMg.id (rfReinforceIdx? gLeng0 lengMg).get! lengBearId
  let gLengDone := Idle.settle gLengStack 20
  let discardReplOk :=
    (gRipDone.object! ripBearId).status.plusOnePlusOne == 1 &&
    (gRipDone.player ⟨0⟩).graveyard.isEmpty &&
    gRipDone.objects.any (fun o => o.zone == .exile && o.name == "Mosquito Guard Reinforce Test") &&
    (gRipDone.player ⟨0⟩).life == ripLife0 + 1 &&
    gLengStack.pending == .none &&
    (gLengDone.object! lengBearId).status.plusOnePlusOne == 1 &&
    (gLengDone.player ⟨0⟩).graveyard.any (fun id => (gLengDone.object! id).name == "Mosquito Guard Reinforce Test")
  -- (viii) Dual distinct Reinforce instances & coexistence with explicit printed ability
  let (gDual0, dualBearId) := rfAddPerm (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfDualDistinct ⟨0⟩) rfVanillaBear ⟨0⟩
  let dualObj := handCardNamed gDual0 ⟨0⟩ "Dual Reinforce Test"
  let dualAbs := gDual0.activatedAbilitiesOf dualObj
  let gDualA := Idle.settle (rfActivateToStack gDual0 ⟨0⟩ dualObj.id 0 dualBearId) 20
  let gDualB := Idle.settle (rfActivateToStack gDual0 ⟨0⟩ dualObj.id 1 dualBearId) 20
  let gCoex0 := addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfCoexistExplicit ⟨0⟩
  let coexObj := handCardNamed gCoex0 ⟨0⟩ "Coexist Reinforce Test"
  let coexAbs := gCoex0.activatedAbilitiesOf coexObj
  let multiAndCoexOk :=
    dualAbs.size == 2 &&
    dualAbs.all (·.isReinforce) &&
    (gDualA.object! dualBearId).status.plusOnePlusOne == 1 &&
    (gDualB.object! dualBearId).status.plusOnePlusOne == 2 &&
    coexAbs.size == 2 &&
    coexAbs.any (·.isReinforce) &&
    coexAbs.any (!·.isReinforce)
  payLifeOk && discardOtherOk && nonManaOtherOk && hybridPhyrexianOk &&
    failClosedOk && reversalOk && discardReplOk && multiAndCoexOk

/-! ### 5. Mid-Stack Edge Cases (*Stifle*, CR 608.2b Fizzle, CR 113.7a Source Exile) & Counter Replacements / SBAs -/

#guard
  -- (i) *Stifle* counters Reinforce on stack: mana & discarded card remain spent, 0 counters placed!
  let (g0, bearId) := rfAddPerm
    (addToHand (addToHand (rfEveryColor (rfEveryColor rfMain ⟨0⟩ 6) ⟨1⟩ 6) rfMosquitoGuard ⟨0⟩) rfStifle ⟨1⟩)
    rfVanillaBear ⟨0⟩
  let mgObj := handCardNamed g0 ⟨0⟩ "Mosquito Guard Reinforce Test"
  let gStack := rfActivateToStack g0 ⟨0⟩ mgObj.id (rfReinforceIdx? g0 mgObj).get! bearId
  let gP1Prio := mustApply gStack ⟨0⟩ .pass
  let stifleId := (handCardNamed gP1Prio ⟨1⟩ "Stifle Reinforce Test").id
  let abStackId := gP1Prio.stack.back!.objectId
  let gStifled := Idle.settle (mustApply (proposeTargeted gP1Prio ⟨1⟩ stifleId (.card abStackId)) ⟨1⟩ .pay) 20
  let stifleOk :=
    (gStifled.object! bearId).status.plusOnePlusOne == 0 &&
    (gStifled.handObjects ⟨0⟩).isEmpty &&
    (gStifled.player ⟨0⟩).graveyard.any (fun id => (gStifled.object! id).name == "Mosquito Guard Reinforce Test")
  -- (ii) CR 608.2b fizzle: destroy, bounce, blink (CR 400.7), phase out (CR 702.26b), gain Shroud,
  --      gain opponent Hexproof, or gain Protection from white (LKI of discarded Mosquito Guard, CR 702.16b)!
  let respondAndSettle (respCard : CardDef) (targetOwner : PlayerId) : Game × ObjectId :=
    let (gb0, tid) := rfAddPerm
      (addToHand (addToHand (rfEveryColor (rfEveryColor rfMain ⟨0⟩ 6) ⟨1⟩ 6) rfMosquitoGuard ⟨0⟩) respCard ⟨1⟩)
      rfVanillaBear targetOwner
    let mg := handCardNamed gb0 ⟨0⟩ "Mosquito Guard Reinforce Test"
    let gs := rfActivateToStack gb0 ⟨0⟩ mg.id (rfReinforceIdx? gb0 mg).get! tid
    let gp := mustApply gs ⟨0⟩ .pass
    let rcId := (handCardNamed gp ⟨1⟩ respCard.name).id
    let gRes := Idle.settle (mustApply (proposeTargeted gp ⟨1⟩ rcId (.permanent tid)) ⟨1⟩ .pay) 30
    (gRes, tid)
  let (gDest, destId) := respondAndSettle rfDestroyInstant ⟨0⟩
  let (gBnc, bncId) := respondAndSettle rfBounceInstant ⟨0⟩
  let (gBlk, _) := respondAndSettle rfBlinkInstant ⟨0⟩
  let (gPhs, phsId) := respondAndSettle rfPhaseOutInstant ⟨0⟩
  let (gShr, shrId) := respondAndSettle rfGrantShroudInstant ⟨0⟩
  let (gHex, hexId) := respondAndSettle rfGrantHexproofInstant ⟨1⟩
  let (gProW, proWId) := respondAndSettle rfGrantProWhiteInstant ⟨0⟩
  let fizzleOk :=
    gDest.battlefield.isEmpty &&
    (gDest.findObject? destId).isNone &&
    gBnc.battlefield.isEmpty &&
    (gBnc.findObject? bncId).isNone &&
    (gBnc.handObjects ⟨0⟩).any (·.name == "Vanilla Bear Reinforce Test") &&
    (gBlk.battlefield.all fun o => o.status.plusOnePlusOne == 0) &&
    (gPhs.object! phsId).status.phasedOut &&
    (gPhs.object! phsId).status.plusOnePlusOne == 0 &&
    (gShr.object! shrId).status.plusOnePlusOne == 0 &&
    (gHex.object! hexId).status.plusOnePlusOne == 0 &&
    (gProW.object! proWId).status.plusOnePlusOne == 0
  -- (iii) CR 113.7a: exiling the discarded Reinforce card from graveyard while Reinforce is on the stack
  --       does NOT stop the ability from resolving and putting counters on the target!
  let (gEx0, exBearId) := rfAddPerm
    (addToHand (addToHand (rfEveryColor (rfEveryColor rfMain ⟨0⟩ 6) ⟨1⟩ 6) rfBurrentonBombardier ⟨0⟩)
      rfExileGyCardInstant ⟨1⟩)
    rfVanillaBear ⟨0⟩
  let bbEx := handCardNamed gEx0 ⟨0⟩ "Burrenton Bombardier Reinforce Test"
  let gExStack := rfActivateToStack gEx0 ⟨0⟩ bbEx.id (rfReinforceIdx? gEx0 bbEx).get! exBearId
  let gExP1 := mustApply gExStack ⟨0⟩ .pass
  let gyBbId := (gExP1.player ⟨0⟩).graveyard[0]!
  let cremId := (handCardNamed gExP1 ⟨1⟩ "Cremate Reinforce Test").id
  let gExDone := Idle.settle (mustApply (proposeTargeted gExP1 ⟨1⟩ cremId (.card gyBbId)) ⟨1⟩ .pay) 30
  let sourceExileIndependentOk :=
    (gExDone.object! exBearId).status.plusOnePlusOne == 2 &&
    (gExDone.player ⟨0⟩).graveyard.isEmpty &&
    gExDone.objects.any (fun o => o.zone == .exile && o.name == "Burrenton Bombardier Reinforce Test")
  -- (iv) CR 616.1 counter replacements (non-commuting *Hardened Scales* + *Doubling Season* on Bombardier 2:
  --      Scales first -> (2+1)*2 = 6; Doubling first -> (2*2)+1 = 5), CR 101.2 *Solemnity*, CR 704.5q annihilation!
  let (gRep0, repBearId) := rfAddPerm
    (addPermanent (addPermanent (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfBurrentonBombardier ⟨0⟩)
      rfHardenedScales ⟨0⟩ ⟨0⟩) rfDoublingSeason ⟨0⟩ ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let repBb := handCardNamed gRep0 ⟨0⟩ "Burrenton Bombardier Reinforce Test"
  let gRepStack := rfActivateToStack gRep0 ⟨0⟩ repBb.id (rfReinforceIdx? gRep0 repBb).get! repBearId
  let gRepPaused := mustApply (mustApply gRepStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let repOrderOk :=
    match gRepPaused.pending with
    | .chooseReplacement p choices =>
      match choices.find? (·.kind == .extraPlusOneCounter), choices.find? (·.kind == .multiplyCountersPut) with
      | some scId, some dsId =>
        let gScFirst := Idle.settle (mustApply gRepPaused p (.chooseReplacement scId)) 20
        let gDsFirst := Idle.settle (mustApply gRepPaused p (.chooseReplacement dsId)) 20
        (gScFirst.object! repBearId).status.plusOnePlusOne == 6 &&
        (gDsFirst.object! repBearId).status.plusOnePlusOne == 5
      | _, _ => false
    | _ => false
  let (gSol0, solBearId) := rfAddPerm (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfMosquitoGuard ⟨0⟩) rfVanillaBear ⟨0⟩
  let gSol1 := addAttachedAura gSol0 rfNoCountersAura (gSol0.object! solBearId) ⟨1⟩ ⟨1⟩
  let solMg := handCardNamed gSol1 ⟨0⟩ "Mosquito Guard Reinforce Test"
  let gSolDone := Idle.settle (rfActivateToStack gSol1 ⟨0⟩ solMg.id (rfReinforceIdx? gSol1 solMg).get! solBearId) 20
  let (gAnn0, annBearId) := rfAddPerm (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfBurrentonBombardier ⟨0⟩) rfVanillaBear ⟨0⟩
  let gAnn1 := gAnn0.recordPutCounters annBearId .minusOneMinusOne 1 (byPlayer := some ⟨1⟩)
  let annBb := handCardNamed gAnn1 ⟨0⟩ "Burrenton Bombardier Reinforce Test"
  let gAnnDone := Idle.settle (rfActivateToStack gAnn1 ⟨0⟩ annBb.id (rfReinforceIdx? gAnn1 annBb).get! annBearId) 20
  let countersAndSbaOk :=
    repOrderOk &&
    (gSolDone.object! solBearId).status.plusOnePlusOne == 0 &&
    (gSolDone.handObjects ⟨0⟩).isEmpty &&
    (gAnnDone.object! annBearId).status.plusOnePlusOne == 1 &&
    (gAnnDone.object! annBearId).status.minusOneMinusOne == 0
  stifleOk && fizzleOk && sourceExileIndependentOk && countersAndSbaOk

/-! ### 6. CR 613 Layers 1a/3/6, Face-Down Morph Masking, Multiplayer (3P FFA & 2HG), & `replayEvents` -/

#guard
  -- (i) Layer 1a *Clone* copies Reinforce on the battlefield (CR 707.2 / 702.77b)
  let (gCl0, mgBfId) := rfAddPerm (addToHand (rfEveryColor rfMain ⟨0⟩ 8) rfClone ⟨0⟩) rfMosquitoGuard ⟨0⟩
  let clCardId := (handCardNamed gCl0 ⟨0⟩ "Clone Reinforce Test").id
  let gClCast := mustApply (mustApply gCl0 ⟨0⟩ (.cast clCardId)) ⟨0⟩ .pay
  let gClPaused := mustApply (mustApply gClCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gClDone :=
    match gClPaused.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy && c.grantor == some mgBfId) with
      | some cId => Idle.settle (mustApply gClPaused p (.chooseReplacement cId)) 20
      | none => Idle.settle gClPaused 20
    | _ => Idle.settle gClPaused 20
  let cloneObj? := gClDone.battlefield.find? (fun o : GameObject => o.id != mgBfId && gClDone.name o == "Mosquito Guard Reinforce Test")
  let copyOk :=
    match cloneObj? with
    | some cl =>
      gClDone.hasReinforce cl &&
      (rfReinforceIdx? gClDone cl).isSome &&
      !(gClDone.activateAbility ⟨0⟩ cl.id (rfReinforceIdx? gClDone cl).get!).isOk
    | none => false
  -- (ii) Layer 3 text change (CR 612.2): color-word & creature-type text changes apply to Reinforce
  --      non-mana costs on objects affected by Layer 3!
  let (gTc0, tcBearId) := rfAddPerm
    (addToHand (addToHand rfMain rfDiscardWhite ⟨0⟩) rfBlueDummy ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let tcObj := handCardNamed gTc0 ⟨0⟩ "White Discard Reinforce Test"
  let tcBlueId := (handCardNamed gTc0 ⟨0⟩ "Blue Squire Reinforce Test").id
  let gTcChanged := gTc0.createEffect
    (.layered (.objects #[tcObj.id]) (.text (.replaceColorWord .white .blue)) .indefinite)
  let gTcStep1 := mustApply (mustApply gTcChanged ⟨0⟩ (.activate tcObj.id (rfReinforceIdx? gTcChanged tcObj).get!))
    ⟨0⟩ (.target (.permanent tcBearId))
  let gTcDone := Idle.settle (mustApply gTcStep1 ⟨0⟩ (.choosePermanents #[tcBlueId])) 20
  let textChangeOk :=
    !(gTc0.activateAbility ⟨0⟩ tcObj.id (rfReinforceIdx? gTc0 tcObj).get!).isOk &&
    (gTcDone.object! tcBearId).status.plusOnePlusOne == 1
  -- (iii) Layer 6 grants: static hand grant (`Creature cards in your hand have reinforce 2—{2}{G}`),
  --       command-zone emblem hand grant, battlefield static/Equipment/Aura/temporary/`Solved —`/`∞ —`/Backup grants,
  --       and `Max speed — Reinforce 1—{1}{W}` (CR 702.178b: inactive at speed 3, active & activatable from hand
  --       at speed 4, active on battlefield at speed 4, NOT granted in graveyard/exile/library/stack at speed 4)!
  let (gHg0, hgBearId) := rfAddPerm
    (addPermanent (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfVanillaBear ⟨0⟩) rfStaticHandGrant ⟨0⟩ ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let handBear := handCardNamed gHg0 ⟨0⟩ "Vanilla Bear Reinforce Test"
  let gHgDone := Idle.settle
    (rfActivateToStack gHg0 ⟨0⟩ handBear.id (rfReinforceIdx? gHg0 handBear).get! hgBearId) 20
  let handEmblemDef : CardDef := {
    name := "Reinforce Hand Emblem"
    types := #[]
    staticAbilities := rfStaticHandGrant.staticAbilities
  }
  let (gEmb0, embBearId) := rfAddPerm
    (addToHand ((rfEveryColor rfMain ⟨0⟩ 6).createCommandObject ⟨0⟩ handEmblemDef) rfVanillaBear ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let embHandBear := handCardNamed gEmb0 ⟨0⟩ "Vanilla Bear Reinforce Test"
  let gEmbDone := Idle.settle
    (rfActivateToStack gEmb0 ⟨0⟩ embHandBear.id (rfReinforceIdx? gEmb0 embHandBear).get! embBearId) 20
  let (gBfGr0, bfGrBearId) := rfAddPerm (addPermanent rfMain rfStaticBfGrant ⟨0⟩ ⟨0⟩) rfVanillaBear ⟨0⟩
  let (gEq0, eqBearId) := rfAddPerm rfMain rfVanillaBear ⟨0⟩
  let (gEq1, _) := gEq0.allocObject rfEquipGrant ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some eqBearId)
  let (gAu0, auBearId) := rfAddPerm rfMain rfVanillaBear ⟨0⟩
  let gAu1 := addAttachedAura gAu0 rfAuraGrant (gAu0.object! auBearId) ⟨0⟩ ⟨0⟩
  let (gTmp0, tmpBearId) := rfAddPerm (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfTempGrantSpell ⟨0⟩) rfVanillaBear ⟨0⟩
  let tmpSpId := (handCardNamed gTmp0 ⟨0⟩ "Temp Reinforce Spell Test").id
  let gTmp1 := Idle.settle (mustApply (proposeTargeted gTmp0 ⟨0⟩ tmpSpId (.permanent tmpBearId)) ⟨0⟩ .pay) 20
  let gTmpNext := rfNextMainOf gTmp1 ⟨0⟩
  let gTok0 := addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfTokenCreator ⟨0⟩
  let tokSpId := (handCardNamed gTok0 ⟨0⟩ "Reinforce Summoner Test").id
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tokSpId)) ⟨0⟩ .pay) 20
  let tokObj? := gTok1.battlefield.find? (fun o => o.printed.isToken && gTok1.controlledBy o ⟨0⟩)
  let tokenGrantOk :=
    match tokObj? with
    | some tok =>
      gTok1.hasReinforce tok &&
      !gTok1.objectHasNoAbilities tok &&
      (rfReinforceIdx? gTok1 tok).isSome &&
      !(gTok1.activateAbility ⟨0⟩ tok.id (rfReinforceIdx? gTok1 tok).get!).isOk
    | none => false
  let (gBk0, bkBearId) := rfAddPerm (addToHand (rfEveryColor rfMain ⟨0⟩ 6) rfBackupCard ⟨0⟩) rfVanillaBear ⟨0⟩
  let bkSpId := (handCardNamed gBk0 ⟨0⟩ "Backup Reinforce Test").id
  let gBkCast := mustApply (mustApply (mustApply (mustApply gBk0 ⟨0⟩ (.cast bkSpId)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBk1 :=
    match gBkCast.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkCast p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkCast 20
  let gPrioEmpty := rfEveryColor (rfAdvanceToStep (addToHand rfMain rfMosquitoGuard ⟨0⟩) ⟨0⟩ .end) ⟨0⟩ 4
  let (gPrioWithCr, _) := rfAddPerm gPrioEmpty rfVanillaBear ⟨0⟩
  let (gSol0, solBearId) := rfAddPerm (addPermanent rfMain rfSolvedCase ⟨0⟩ ⟨0⟩) rfVanillaBear ⟨0⟩
  let solCaseId := (namedPermanent gSol0 "Case of the Vanguard Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let (gInf0, infId) := rfAddPerm rfMain rfInfinityCard ⟨0⟩
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let gSp3 := rfEveryColor (rfMain.record (GameEvent.speedSet rfMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))) ⟨0⟩ 6
  let gSp4 := rfEveryColor (rfMain.record (GameEvent.speedSet rfMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))) ⟨0⟩ 6
  let (gMs3, ms3BearId) := rfAddPerm (addToHand gSp3 rfMaxSpeedCard ⟨0⟩) rfVanillaBear ⟨0⟩
  let (gMs4, ms4BearId) := rfAddPerm (addToHand gSp4 rfMaxSpeedCard ⟨0⟩) rfVanillaBear ⟨0⟩
  let (gMs4Bf, ms4BfId) := rfAddPerm gSp4 rfMaxSpeedCard ⟨0⟩
  let gMs4Gy := addToGraveyard gSp4 rfMaxSpeedCard ⟨0⟩
  let gMs4Ex := insertObject gSp4 rfMaxSpeedCard ⟨0⟩ .exile
  let gMs4Lib := addToLibraryTop gSp4 rfMaxSpeedCard ⟨0⟩
  let ms3Card := handCardNamed gMs3 ⟨0⟩ "Speed Reinforce Test"
  let ms4Card := handCardNamed gMs4 ⟨0⟩ "Speed Reinforce Test"
  let gMs4Done := Idle.settle
    (rfActivateToStack gMs4 ⟨0⟩ ms4Card.id (rfReinforceIdx? gMs4 ms4Card).get! ms4BearId) 20
  let _ := ms3BearId
  let grantsOk :=
    (gHgDone.object! hgBearId).status.plusOnePlusOne == 2 &&
    (gEmbDone.object! embBearId).status.plusOnePlusOne == 2 &&
    gBfGr0.hasReinforce (gBfGr0.object! bfGrBearId) &&
    (rfReinforceIdx? gBfGr0 (gBfGr0.object! bfGrBearId)).isSome &&
    gEq1.hasReinforce (gEq1.object! eqBearId) &&
    gAu1.hasReinforce (gAu1.object! auBearId) &&
    gTmp1.hasReinforce (gTmp1.object! tmpBearId) &&
    !gTmpNext.hasReinforce (gTmpNext.object! tmpBearId) &&
    tokenGrantOk &&
    (gBk1.object! bkBearId).status.plusOnePlusOne == 1 &&
    gBk1.hasReinforce (gBk1.object! bkBearId) &&
    !gPrioEmpty.hasGameStatePriorityAction ⟨0⟩ &&
    gPrioWithCr.hasGameStatePriorityAction ⟨0⟩ &&
    !gSol0.hasReinforce (gSol0.object! solBearId) &&
    gSol1.hasReinforce (gSol1.object! solBearId) &&
    !gInf0.hasReinforce (gInf0.object! infId) &&
    gInf1.hasReinforce (gInf1.object! infId) &&
    -- Max speed CR 702.178b: hand + battlefield at speed 4, NOT speed 3, NOT gy/exile/library!
    (rfReinforceIdx? gMs3 ms3Card).isNone &&
    !gMs3.hasReinforce ms3Card &&
    (gMs4Done.object! ms4BearId).status.plusOnePlusOne == 1 &&
    gMs4Bf.hasReinforce (gMs4Bf.object! ms4BfId) &&
    !gMs4Gy.hasReinforce (gMs4Gy.object! (gMs4Gy.player ⟨0⟩).graveyard[0]!) &&
    !gMs4Ex.hasReinforce (gMs4Ex.objects.find? (fun o => o.zone == .exile && o.name == "Speed Reinforce Test")).get! &&
    !gMs4Lib.hasReinforce (gMs4Lib.object! (gMs4Lib.player ⟨0⟩).library.back!)
  -- (iv) Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps,
  --      CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies, `"with"`/`"without reinforce"` predicates,
  --      and face-down Morph masking (CR 708.2a / 708.8)!
  let (gAll0, allId) := rfAddPerm (addPermanent rfMain rfStaticLoseAll ⟨0⟩ ⟨0⟩) rfDualDistinct ⟨0⟩
  let (gSel0, selId) := rfAddPerm (addPermanent rfMain rfStaticLoseRfW ⟨0⟩ ⟨0⟩) rfDualDistinct ⟨0⟩
  let selAbs := gSel0.activatedAbilitiesOf (gSel0.object! selId)
  let (gTsA, tsAId) := rfAddPerm (addPermanent (addPermanent rfMain rfStaticLoseRfW ⟨0⟩ ⟨0⟩) rfStaticBfGrant ⟨0⟩ ⟨0⟩) rfVanillaBear ⟨0⟩
  let (gTsB, tsBId) := rfAddPerm (addPermanent (addPermanent rfMain rfStaticBfGrant ⟨0⟩ ⟨0⟩) rfStaticLoseRfW ⟨0⟩ ⟨0⟩) rfVanillaBear ⟨0⟩
  let (gCh0, chId) := rfAddPerm (addPermanent (addPermanent rfMain rfCantHaveRfW ⟨1⟩ ⟨1⟩) rfStaticBfGrant ⟨0⟩ ⟨0⟩) rfDualDistinct ⟨0⟩
  let chAbs := gCh0.activatedAbilitiesOf (gCh0.object! chId)
  let (gDepA, depAId) := rfAddPerm (addPermanent (addPermanent rfMain rfPredDepVigilance ⟨0⟩ ⟨0⟩) rfStaticBfGrant ⟨0⟩ ⟨0⟩) rfVanillaBear ⟨0⟩
  let (gDepB, depBId) := rfAddPerm (addPermanent (addPermanent rfMain rfStaticBfGrant ⟨0⟩ ⟨0⟩) rfPredDepVigilance ⟨0⟩ ⟨0⟩) rfVanillaBear ⟨0⟩
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent rfMain rfPredBuff ⟨0⟩ ⟨0⟩)
    rfWithoutCantBlock ⟨0⟩ ⟨0⟩) rfMosquitoGuard ⟨1⟩ ⟨1⟩) rfVanillaBear ⟨1⟩ ⟨1⟩
  let predMg := namedPermanent gPred0 "Mosquito Guard Reinforce Test"
  let predBear := namedPermanent gPred0 "Vanilla Bear Reinforce Test"
  let gM0 := addToHand (rfEveryColor rfMain ⟨0⟩ 8) rfMorphReinforce ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Masked Reinforce Test").id
  let gMRes := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let mPerm := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let morphOk :=
    match mPerm with
    | some mp =>
      !gMRes.hasReinforce mp &&
      (rfReinforceIdx? gMRes mp).isNone &&
      (let gMNext := rfEveryColor (rfNextMainOf gMRes ⟨0⟩) ⟨0⟩ 6
       let gTurnUp := Idle.settle (mustApply (mustApply gMNext ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
       let upObj := gTurnUp.object! mp.id
       !upObj.status.faceDown &&
       gTurnUp.hasReinforce upObj &&
       (rfReinforceIdx? gTurnUp upObj).isSome)
    | none => false
  let layer6RemAndPredOk :=
    (gAll0.activatedAbilitiesOf (gAll0.object! allId)).isEmpty &&
    selAbs.size == 1 &&
    selAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 2 .green &&
    gTsA.hasReinforce (gTsA.object! tsAId) &&
    !gTsB.hasReinforce (gTsB.object! tsBId) &&
    chAbs.size == 1 &&
    chAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 2 .green &&
    gDepA.hasVigilance (gDepA.object! depAId) &&
    gDepB.hasVigilance (gDepB.object! depBId) &&
    gPred0.power predMg == 2 &&
    gPred0.power predBear == 2 &&
    gPred0.mayDeclareAsBlocker predMg &&
    !gPred0.mayDeclareAsBlocker predBear &&
    morphOk
  -- (v) 3-player FFA (incl. CR 800.4a departed activator's Reinforce ability exiled from stack)
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opp3 := (g3p0.livingOpponents ap3)[0]!.id
  let (g3p1, cr3Id) := rfAddPerm (addToHand (rfEveryColor g3p0 ap3 6) rfMosquitoGuard ap3) rfVanillaBear opp3
  let mg3 := handCardNamed g3p1 ap3 "Mosquito Guard Reinforce Test"
  let g3pStack := rfActivateToStack g3p1 ap3 mg3.id (rfReinforceIdx? g3p1 mg3).get! cr3Id
  let g3pDone := Idle.settle g3pStack 20
  let g3pConcede := Idle.settle (mustApply g3pStack ap3 .concede) 20
  let threePlayerOk :=
    g3pStack.stack.size == 1 &&
    (g3pDone.object! cr3Id).status.plusOnePlusOne == 1 &&
    !g3pConcede.over &&
    !g3pConcede.stillInGame ap3 &&
    g3pConcede.stack.isEmpty &&
    (g3pConcede.object! cr3Id).status.plusOnePlusOne == 0
  -- (vi) Two-Headed Giant (CR 810.5): per-head hand ownership isolation (teammate cannot activate your
  --      hand's Reinforce), while you CAN reinforce your teammate's Hexproof creature!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let (g2h1, mateHexId) := rfAddPerm
    (addToHand (rfEveryColor (rfEveryColor g2h0 p0 6) mate 6) rfMosquitoGuard p0)
    rfHexproofBear mate
  let p0Mg := handCardNamed g2h1 p0 "Mosquito Guard Reinforce Test"
  let p0MgIdx := (rfReinforceIdx? g2h1 p0Mg).get!
  let g2hMatePrio := mustApply g2h1 p0 .pass
  let g2hDone := Idle.settle (rfActivateToStack g2h1 p0 p0Mg.id p0MgIdx mateHexId) 20
  let twoHgOk :=
    !(g2hMatePrio.activateAbility mate p0Mg.id p0MgIdx).isOk &&
    (g2hDone.object! mateHexId).status.plusOnePlusOne == 1
  -- (vii) `Game.replayEvents` determinism across Reinforce X + non-commuting CR 616.1 choice + resolution!
  let (gRep0, repId) := rfAddPerm
    (addPermanent (addPermanent (addToHand (rfEveryColor rfMain ⟨0⟩ 8) rfSwellOfCourage ⟨0⟩)
      rfHardenedScales ⟨0⟩ ⟨0⟩) rfDoublingSeason ⟨0⟩ ⟨0⟩)
    rfVanillaBear ⟨0⟩
  let swRep := handCardNamed gRep0 ⟨0⟩ "Swell of Courage Reinforce Test"
  let gRepStack := rfActivateXToStack gRep0 ⟨0⟩ swRep.id (rfReinforceIdx? gRep0 swRep).get! 2 repId
  let gRepPaused := mustApply (mustApply gRepStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let gRepEnd :=
    match gRepPaused.pending with
    | .chooseReplacement p choices =>
      match choices.find? (·.kind == .extraPlusOneCounter) with
      | some scId => Idle.settle (mustApply gRepPaused p (.chooseReplacement scId)) 20
      | none => Idle.settle gRepPaused 20
    | _ => Idle.settle gRepPaused 20
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    (replayed.object! repId).status.plusOnePlusOne == 6 &&
    (replayed.handObjects ⟨0⟩).isEmpty
  copyOk && textChangeOk && grantsOk && layer6RemAndPredOk && threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Reinforce
end

/-! ## Consolidated from `Monstrosity.lean` -/

section
/-!
# Monstrosity (CR 701.37)

End-to-end parser, `ToOracle` round-trip, and runtime gameplay tests covering
every subrule of CR 701.37 (`701.37a–c`) and official Gatherer rulings 2655–2657:
- CR 701.37a: `"Monstrosity N"` puts `N` `+1/+1` counters on the permanent and
  makes it monstrous if it isn't monstrous; idempotence when already monstrous
  (both sequentially and stacked twice in response); `N = 0` and counter
  prevention/reduction-to-zero still make the permanent monstrous and fire
  `"becomes monstrous"` triggers; counter amplification puts the modified
  counters while preserving the original `X`; pause-safe CR 616.1 interactive
  non-commuting counter replacement choices (`Hardened Scales` + `Doubling
  Season`); noncreature permanents can become monstrous
- CR 701.37b: `"monstrous"` is a non-copiable permanent designation — only live
  battlefield permanents can become monstrous (leaving or phasing out before
  resolution prevents becoming monstrous and triggering); persists across
  control changes, phasing out/in, Layer 6 `loseAllAbilities`, losing creature
  type, and DFC transformation; resets on leaving the battlefield (flicker/blink
  allows becoming monstrous again with a fresh `X`); not copied by Clone/copy
  effects; `"monstrous"` / `"non-monstrous"` predicates and `"Activate only if
  this creature is / isn't monstrous"` restrictions
- CR 701.37c: Linked `X` from `"monstrosity X"` across all other abilities of
  that permanent — `"When this creature becomes monstrous"` triggers (tokens,
  LKI after death, divided damage among any number of targets including `X = 0`
  and CR 603.3d no-legal-target removal, `"up to X target creatures"`,
  `"X target artifacts"`, `"toughness X or less"`, and stack trigger copying),
  other triggered abilities (attack trigger and look-back dies trigger), static
  abilities (`+X/+X` lord buff), non-`{X}` activated abilities (target legality
  and resolution), mana abilities (`Add X {G}`), shadowing by an activated
  ability's own `{X}` cost, negative scope isolation (other permanents, constant
  `Monstrosity N`, and spell-cast `{X}`), watcher triggers (self, controlled
  creature, batch `"one or more"`, and enchanted creature), and deterministic
  `Game.replayEvents` replay
-/

namespace Mtg.Engine.Tests.Monstrosity
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def monMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def everyColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  { g with players := g.players.map fun pl =>
      if pl.id == p then
        { pl with manaPool :=
            pl.manaPool
              |>.add (.colored .white) n
              |>.add (.colored .blue) n
              |>.add (.colored .black) n
              |>.add (.colored .red) n
              |>.add (.colored .green) n }
      else pl }

private def monNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => g
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def monRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Count `PermanentEvent.designation _ (.monstrous _) true` events recorded in `g.events`. -/
private def monstrousEventCount (g : Game) (oid? : Option ObjectId := none) : Nat :=
  g.events.foldl (fun acc e =>
    match e.change with
    | .rules (.permanent (.designation eo (.monstrous _) true)) =>
      if oid?.all (fun id => eo.id == some id) then acc + 1 else acc
    | _ => acc) 0

/-- Activate index-0 constant Monstrosity ability, pay, and settle. -/
private def activateConstMonstrosity (g : Game) (p : PlayerId) (oid : ObjectId)
    (idx : Nat := 0) : Game :=
  Idle.settle (mustApply (mustApply g p (.activate oid idx)) p .pay) 40

/-- Activate index-0 `{X}...: Monstrosity X.` ability with `x`, pay, and settle. -/
private def activateXMonstrosity (g : Game) (p : PlayerId) (oid : ObjectId) (x : Nat)
    (idx : Nat := 0) : Game :=
  Idle.settle (mustApply (mustApply (mustApply g p (.activate oid idx)) p (.chooseX x)) p .pay) 40

/-- Activate `{X}...: Monstrosity X.` with `x`, pay, and stop once Monstrosity resolves
(leaving any resulting triggers / target prompts ready to inspect). -/
private def resolveXMonstrosityToTrigger (g : Game) (p : PlayerId) (oid : ObjectId) (x : Nat)
    (idx : Nat := 0) : Game :=
  let g1 := mustApply (mustApply (mustApply g p (.activate oid idx)) p (.chooseX x)) p .pay
  mustApply (mustApply g1 p .pass) ⟨1 - p.idx⟩ .pass

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 701.37a–c) -/

private def monStormbreath : CardDef :=
  fromOracle [
    "Stormbreath Test", "{3}{R}{R}", "Creature — Dragon", "4/4",
    "Flying, haste",
    "{5}{R}{R}: Monstrosity 3. (If this creature isn't monstrous, put three +1/+1 counters on it and it becomes monstrous.)",
    "When Stormbreath Test becomes monstrous, it deals damage to each opponent equal to the number of cards in that player's hand."
  ]

private def monHydraBroodmaster : CardDef :=
  fromOracle [
    "Hydra Broodmaster Test", "{4}{G}{G}", "Creature — Hydra", "7/7",
    "{X}{X}{G}: Monstrosity X.",
    "When Hydra Broodmaster Test becomes monstrous, create X X/X green Hydra creature tokens."
  ]

private def monPolukranos : CardDef :=
  fromOracle [
    "Polukranos Test", "{2}{G}{G}", "Legendary Creature — Hydra", "5/5",
    "{X}{X}{G}: Monstrosity X.",
    "When Polukranos Test becomes monstrous, it deals X damage divided as you choose among any number of target creatures your opponents control."
  ]

private def monUpToXTapper : CardDef :=
  fromOracle [
    "Kraken Test", "{3}{U}", "Creature — Kraken", "4/4",
    "{X}{U}: Monstrosity X.",
    "When Kraken Test becomes monstrous, tap up to X target creatures."
  ]

private def monExactXArtifacts : CardDef :=
  fromOracle [
    "Shatter Giant Test", "{3}{R}", "Creature — Giant", "4/4",
    "{X}{R}: Monstrosity X.",
    "When Shatter Giant Test becomes monstrous, destroy X target artifacts."
  ]

private def monToughnessXFilter : CardDef :=
  fromOracle [
    "Gorgon X Test", "{3}{B}", "Creature — Gorgon", "3/3",
    "{X}{B}: Monstrosity X.",
    "When Gorgon X Test becomes monstrous, destroy target creature with toughness X or less."
  ]

private def monStaticLordX : CardDef :=
  fromOracle [
    "Titan Lord Test", "{2}{G}", "Creature — Giant", "2/2",
    "{X}{G}: Monstrosity X.",
    "As long as Titan Lord Test is monstrous, other creatures you control get +X/+X."
  ]

private def monAttackAndDiesX : CardDef :=
  fromOracle [
    "Colossus Echo Test", "{2}{G}", "Creature — Giant", "3/3",
    "Haste",
    "{X}{G}: Monstrosity X.",
    "Whenever Colossus Echo Test attacks, if it's monstrous, draw X cards.",
    "When Colossus Echo Test dies, if it's monstrous, each opponent loses X life."
  ]

private def monActivatedAndManaX : CardDef :=
  fromOracle [
    "Archon X Test", "{2}{G}", "Creature — Giant", "3/3",
    "{X}{G}: Monstrosity X.",
    "{1}: Draw X cards. Activate only if Archon X Test is monstrous.",
    "{1}: Destroy target creature with toughness X or less. Activate only if Archon X Test is monstrous.",
    "{X}{R}: Archon X Test deals X damage to target player.",
    "{T}: Add X {G}. Activate only if Archon X Test is monstrous."
  ]

private def monNotMonstrousGate : CardDef :=
  fromOracle [
    "Calm Beast Test", "{2}{G}", "Creature — Beast", "2/2",
    "{1}: Monstrosity 1.",
    "{1}: Draw a card. Activate only if Calm Beast Test isn't monstrous."
  ]

private def monZeroCard : CardDef :=
  fromOracle [
    "Zero Monster Test", "{1}{G}", "Creature — Beast", "2/2",
    "{1}: Monstrosity 0.",
    "When Zero Monster Test becomes monstrous, draw a card."
  ]

private def monNoncreatureArtifact : CardDef :=
  fromOracle [
    "Monstrous Idol Test", "{2}", "Artifact",
    "{1}: Monstrosity 2.",
    "When Monstrous Idol Test becomes monstrous, draw a card."
  ]

private def monConstWithUnrelatedX : CardDef :=
  fromOracle [
    "Const Monster Test", "{2}{G}", "Creature — Beast", "2/2",
    "{1}: Monstrosity 3.",
    "When Const Monster Test becomes monstrous, draw X cards."
  ]

private def monCastXAndMonX : CardDef :=
  fromOracle [
    "Dual X Hydra Test", "{X}{G}", "Creature — Hydra", "1/1",
    "{X}{G}: Monstrosity X.",
    "When Dual X Hydra Test becomes monstrous, draw X cards."
  ]

private def monDfcCard : CardDef :=
  fromOracle [
    "Shifting Monster Test", "{2}{G}", "Creature — Human", "2/2",
    "{1}: Monstrosity 2.",
    "{1}: Transform Shifting Monster Test.",
    "//",
    "Shifted Beast Test", "Creature — Beast", "4/4", "Color indicator: Green",
    "As long as Shifted Beast Test is monstrous, it has trample."
  ]

private def monTeamWatcher : CardDef :=
  fromOracle [
    "Theros Scholar Test", "{2}{U}", "Enchantment",
    "Whenever a creature you control becomes monstrous, draw a card."
  ]

private def monTeamWatcherUnrelatedX : CardDef :=
  fromOracle [
    "Foreign X Watcher Test", "{2}{U}", "Enchantment",
    "Whenever a creature you control becomes monstrous, draw X cards."
  ]

private def monBatchWatcher : CardDef :=
  fromOracle [
    "Batch Monument Test", "{2}{W}", "Enchantment",
    "Whenever one or more creatures you control become monstrous, you gain 2 life."
  ]

private def monAuraWatcher : CardDef :=
  fromOracle [
    "Monstrous Aura Test", "{1}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Whenever enchanted creature becomes monstrous, draw a card."
  ]

private def monAuraGrantX : CardDef :=
  fromOracle [
    "Bestow Monstrosity Test", "{1}{G}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has \"{X}{G}: Monstrosity X.\" and \"When this creature becomes monstrous, draw X cards.\""
  ]

private def monKillMonstrousSpell : CardDef :=
  fromOracle [
    "Slay Monstrous Test", "{B}", "Instant",
    "Destroy target monstrous creature."
  ]

private def monKillNonMonstrousSpell : CardDef :=
  fromOracle [
    "Slay Non-Monstrous Test", "{B}", "Instant",
    "Destroy target non-monstrous creature."
  ]

private def monHardenedScales : CardDef :=
  fromOracle [
    "Scales Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def monDoublingSeason : CardDef :=
  fromOracle [
    "Doubler Test", "{4}{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on it instead."
  ]

private def monArtifactBear : CardDef :=
  fromOracle [
    "Artifact Dummy", "{1}", "Artifact",
    ""
  ]

private def monCreature22 : CardDef :=
  fromOracle [
    "Bear Dummy", "{1}{G}", "Creature — Bear", "2/2",
    ""
  ]

private def monCreature33 : CardDef :=
  fromOracle [
    "Giant Dummy", "{2}{G}", "Creature — Giant", "3/3",
    ""
  ]

#guard
  let cards := #[
    fleecemaneLion, monStormbreath, monHydraBroodmaster, monPolukranos,
    monUpToXTapper, monExactXArtifacts, monToughnessXFilter, monStaticLordX,
    monAttackAndDiesX, monActivatedAndManaX, monNotMonstrousGate, monZeroCard,
    monNoncreatureArtifact, monConstWithUnrelatedX, monCastXAndMonX, monDfcCard,
    monTeamWatcher, monTeamWatcherUnrelatedX, monBatchWatcher, monAuraWatcher,
    monAuraGrantX, monKillMonstrousSpell, monKillNonMonstrousSpell
  ]
  cards.all monRoundtripOk &&
    (monStormbreath.triggeredAbilities[0]?.map (·.pattern) ==
      some (.becomesDesignation (.sameAs .this) .monstrous)) &&
    (monTeamWatcher.triggeredAbilities[0]?.map (·.pattern) ==
      some (.becomesDesignation (.all #[.hasType .creature, .controlledBy .you]) .monstrous)) &&
    (monBatchWatcher.triggeredAbilities[0]?.map (·.grouping) == some .oncePerBatch) &&
    (monAuraWatcher.triggeredAbilities[0]?.map (·.pattern) ==
      some (.becomesDesignation (.sameAs .attachedHost) .monstrous))

/-! ### 2. CR 701.37a: Basic Monstrosity, Idempotence, N = 0, Prevention, Amplification & Pause Safety -/

#guard
  let g0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 20) monStormbreath ⟨0⟩ ⟨0⟩)
    monTeamWatcher ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 monCreature22 ⟨1⟩) monCreature22 ⟨1⟩) monCreature22 ⟨1⟩
  let did := (namedPermanent g0 "Stormbreath Test").id
  let hand0 := (g0.handObjects ⟨0⟩).size
  let oppLife0 := (g0.player ⟨1⟩).life
  -- (a) First activation: +3/+3 counters, becomes monstrous, monstrosityX = none,
  -- Stormbreath deals 3 (opp hand size), watcher draws 1
  let g1 := activateConstMonstrosity g0 ⟨0⟩ did
  let firstOk := (g1.object! did).status.monstrous &&
    (g1.object! did).status.monstrosityX == none &&
    (g1.object! did).status.plusOnePlusOne == 3 &&
    g1.power (g1.object! did) == 7 && g1.toughness (g1.object! did) == 7 &&
    (g1.player ⟨1⟩).life == oppLife0 - 3 &&
    (g1.handObjects ⟨0⟩).size == hand0 + 1 &&
    monstrousEventCount g1 (some did) == 1
  -- (b) Second activation after resolving (Ruling 2655): complete no-op
  let g2 := activateConstMonstrosity g1 ⟨0⟩ did
  let secondNoOp := (g2.object! did).status.monstrous &&
    (g2.object! did).status.plusOnePlusOne == 3 &&
    (g2.player ⟨1⟩).life == oppLife0 - 3 &&
    (g2.handObjects ⟨0⟩).size == hand0 + 1 &&
    monstrousEventCount g2 (some did) == 1
  -- (c) Stacked twice in response to itself: first resolves and triggers once, second is a no-op!
  let gStk1 := mustApply (mustApply g0 ⟨0⟩ (.activate did 0)) ⟨0⟩ .pay
  let gStk2 := mustApply (mustApply gStk1 ⟨0⟩ (.activate did 0)) ⟨0⟩ .pay
  let gStkDone := Idle.settle gStk2 40
  let stackedTwiceOnce := gStk2.stack.size == 2 &&
    (gStkDone.object! did).status.monstrous &&
    (gStkDone.object! did).status.plusOnePlusOne == 3 &&
    (gStkDone.player ⟨1⟩).life == oppLife0 - 3 &&
    (gStkDone.handObjects ⟨0⟩).size == hand0 + 1 &&
    monstrousEventCount gStkDone (some did) == 1
  -- (d) Constant Monstrosity 0: puts 0 counters, STILL becomes monstrous and triggers!
  let gZ0 := addPermanent (everyColor monMain ⟨0⟩ 6) monZeroCard ⟨0⟩ ⟨0⟩
  let zid := (namedPermanent gZ0 "Zero Monster Test").id
  let zHand0 := (gZ0.handObjects ⟨0⟩).size
  let gZ1 := activateConstMonstrosity gZ0 ⟨0⟩ zid
  let zeroStillMonstrous := (gZ1.object! zid).status.monstrous &&
    (gZ1.object! zid).status.plusOnePlusOne == 0 &&
    (gZ1.handObjects ⟨0⟩).size == zHand0 + 1 &&
    monstrousEventCount gZ1 (some zid) == 1
  -- (e) Counter prevention replacement (0 counters placed): STILL becomes monstrous and triggers
  -- (CR 701.37a: "put N +1/+1 counters on it and it becomes monstrous" — NOT "if you do")!
  let gPrev0 := g0.createEffect
    (.replacement {
      id := { kind := .multiplyCountersPut, object := some did, counterKind := some .plusOnePlusOne }
      affectedPlayer := ⟨0⟩
      kind := .modifyCountersPut (some did) (some .plusOnePlusOne) 0 0
    } .untilEndOfTurn)
  let gPrev1 := activateConstMonstrosity gPrev0 ⟨0⟩ did
  let preventedStillMonstrous := (gPrev1.object! did).status.monstrous &&
    (gPrev1.object! did).status.plusOnePlusOne == 0 &&
    (gPrev1.player ⟨1⟩).life == oppLife0 - 3 &&
    (gPrev1.handObjects ⟨0⟩).size == hand0 + 1 &&
    monstrousEventCount gPrev1 (some did) == 1
  -- (f) Noncreature permanent with Monstrosity (CR 701.37a–b): becomes monstrous and gets +1/+1 counters!
  let gNc0 := addPermanent (everyColor monMain ⟨0⟩ 6) monNoncreatureArtifact ⟨0⟩ ⟨0⟩
  let ncid := (namedPermanent gNc0 "Monstrous Idol Test").id
  let ncHand0 := (gNc0.handObjects ⟨0⟩).size
  let gNc1 := activateConstMonstrosity gNc0 ⟨0⟩ ncid
  let noncreatureOk := !gNc1.isCreature (gNc1.object! ncid) &&
    (gNc1.object! ncid).status.monstrous &&
    (gNc1.object! ncid).status.plusOnePlusOne == 2 &&
    (gNc1.handObjects ⟨0⟩).size == ncHand0 + 1 &&
    monstrousEventCount gNc1 (some ncid) == 1
  firstOk && secondNoOp && stackedTwiceOnce && zeroStillMonstrous &&
    preventedStillMonstrous && noncreatureOk

/-! ### 3. CR 701.37a + CR 616.1: Counter Doubling & Pause-Safe Interactive Replacement Choice -/

#guard
  -- Hydra Broodmaster with Hardened Scales + Branching Evolution-style counter doubler:
  -- Activating Monstrosity X with X = 2 pauses on CR 616.1 replacement choice BEFORE
  -- becoming monstrous; choosing (+1 then ×2 -> 6 counters) or (×2 then +1 -> 5 counters)
  -- puts the modified counters, marks monstrous ONCE, and preserves X = 2 (CR 701.37c)
  -- so Hydra Broodmaster creates 2 (not 5 or 6!) 2/2 tokens!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor monMain ⟨0⟩ 12)
    monHydraBroodmaster ⟨0⟩ ⟨0⟩) monHardenedScales ⟨0⟩ ⟨0⟩) monDoublingSeason ⟨0⟩ ⟨0⟩
  let hid := (namedPermanent g0 "Hydra Broodmaster Test").id
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate hid 0)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gPaused := mustApply (mustApply gAct ⟨0⟩ .pass) ⟨1⟩ .pass
  let pausedBeforeMonstrous := !(gPaused.object! hid).status.monstrous &&
    (gPaused.object! hid).status.plusOnePlusOne == 0 &&
    monstrousEventCount gPaused (some hid) == 0
  let (pausedOk, order6Ok, order5Ok) :=
    match gPaused.pending with
    | .chooseReplacement p choices =>
      let scalesChoice? := choices.find? (·.kind == .extraPlusOneCounter)
      let doublerChoice? := choices.find? (·.kind == .multiplyCountersPut)
      match scalesChoice?, doublerChoice? with
      | some scId, some dbId =>
        let g6 := Idle.settle (mustApply gPaused p (.chooseReplacement scId)) 40
        let g5 := Idle.settle (mustApply gPaused p (.chooseReplacement dbId)) 40
        let hydras6 := (g6.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g6.hasSubtype o .hydra)
        let hydras5 := (g5.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g5.hasSubtype o .hydra)
        (true,
         (g6.object! hid).status.monstrous &&
           (g6.object! hid).status.monstrosityX == some 2 &&
           (g6.object! hid).status.plusOnePlusOne == 6 &&
           monstrousEventCount g6 (some hid) == 1 &&
           hydras6.size == 2 && hydras6.all (fun h => g6.power h == 2 && g6.toughness h == 2),
         (g5.object! hid).status.monstrous &&
           (g5.object! hid).status.monstrosityX == some 2 &&
           (g5.object! hid).status.plusOnePlusOne == 5 &&
           monstrousEventCount g5 (some hid) == 1 &&
           hydras5.size == 2 && hydras5.all (fun h => g5.power h == 2 && g5.toughness h == 2))
      | _, _ => (false, false, false)
    | _ => (false, false, false)
  pausedBeforeMonstrous && pausedOk && order6Ok && order5Ok

/-! ### 4. CR 701.37b: Permanent-Only Guard, Persistence, Reset on Leave & Non-Copiability -/

#guard
  let g0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 15) monStormbreath ⟨0⟩ ⟨0⟩)
    monTeamWatcher ⟨0⟩ ⟨0⟩
  let did := (namedPermanent g0 "Stormbreath Test").id
  let hand0 := (g0.handObjects ⟨0⟩).size
  -- (a) Leaving the battlefield before Monstrosity resolves (Ruling 2657): does NOT become monstrous or trigger!
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate did 0)) ⟨0⟩ .pay
  let (gLeft, _) := gAct.move did (.graveyard ⟨0⟩) none
  let gLeftDone := Idle.settle gLeft 30
  let leftNoTrigger := (gLeftDone.handObjects ⟨0⟩).size == hand0 &&
    monstrousEventCount gLeftDone == 0
  -- (b) Phasing out before Monstrosity resolves (CR 702.26b / 701.37b): does NOT become monstrous or trigger!
  let gPhOutBefore := gAct.phaseOut (gAct.object! did)
  let gPhOutDone := Idle.settle gPhOutBefore 30
  let phasedOutNoTrigger := !(gPhOutDone.object! did).status.monstrous &&
    (gPhOutDone.object! did).status.plusOnePlusOne == 0 &&
    (gPhOutDone.handObjects ⟨0⟩).size == hand0 &&
    monstrousEventCount gPhOutDone == 0
  -- (c) Persistence after becoming monstrous via Fleecemane Lion + Static Lord X:
  let gF0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 12) fleecemaneLion ⟨0⟩ ⟨0⟩)
    monStaticLordX ⟨0⟩ ⟨0⟩
  let fid := (namedPermanent gF0 "Fleecemane Lion").id
  let lid := (namedPermanent gF0 "Titan Lord Test").id
  let gF1 := activateConstMonstrosity gF0 ⟨0⟩ fid
  let gF1 := activateXMonstrosity gF1 ⟨0⟩ lid 3
  -- Control change: stays monstrous & keeps monstrosityX
  let gStolen := gF1.createEffect (.layered (.objects #[fid, lid]) (.control ⟨1⟩) .indefinite)
  let controlPersists := (gStolen.object! fid).status.monstrous &&
    (gStolen.object! lid).status.monstrous &&
    (gStolen.object! lid).status.monstrosityX == some 3 &&
    gStolen.hasKeyword (gStolen.object! fid) (· == Keyword.hexproof)
  -- Phasing out & back in: stays monstrous & keeps monstrosityX
  let gPhOut := gF1.phaseOut (gF1.object! lid)
  let gPhIn := monNextMainOf gPhOut ⟨0⟩
  let phasingPersists := (gPhOut.object! lid).status.monstrous &&
    (gPhOut.object! lid).status.monstrosityX == some 3 &&
    !(gPhIn.object! lid).status.phasedOut &&
    (gPhIn.object! lid).status.monstrous &&
    (gPhIn.object! lid).status.monstrosityX == some 3 &&
    gPhIn.power (gPhIn.object! fid) == 7
  -- Layer 6 loseAllAbilities (Ruling 2656): designation & monstrosityX survive ability loss!
  let gLoseAll := gF1.createEffect (.layered (.objects #[fid, lid]) (.abilities {} .all) .untilEndOfTurn)
  let loseAllPersists := (gLoseAll.object! fid).status.monstrous &&
    !gLoseAll.hasKeyword (gLoseAll.object! fid) (· == Keyword.hexproof) &&
    (gLoseAll.object! lid).status.monstrous &&
    (gLoseAll.object! lid).status.monstrosityX == some 3
  let gLoseAllEnd := monNextMainOf gLoseAll ⟨0⟩
  let loseAllResumes := (gLoseAllEnd.object! fid).status.monstrous &&
    gLoseAllEnd.hasKeyword (gLoseAllEnd.object! fid) (· == Keyword.hexproof) &&
    (gLoseAllEnd.object! lid).status.monstrosityX == some 3
  -- Stopping being a creature (Ruling 2656): stays monstrous!
  let gNotCreature := gF1.createEffect
    (.layered (.objects #[fid]) (.types .set #[.enchantment] #[] #[]) .untilEndOfTurn)
  let noncreaturePersists := !gNotCreature.isCreature (gNotCreature.object! fid) &&
    (gNotCreature.object! fid).status.monstrous &&
    gNotCreature.hasKeyword (gNotCreature.object! fid) (· == Keyword.hexproof)
  -- DFC transformation: stays monstrous on back face!
  let gDfc0 := addPermanent (everyColor monMain ⟨0⟩ 6) monDfcCard ⟨0⟩ ⟨0⟩
  let dfcId := (namedPermanent gDfc0 "Shifting Monster Test").id
  let gDfc1 := activateConstMonstrosity gDfc0 ⟨0⟩ dfcId 0
  let gDfc2 := activateConstMonstrosity gDfc1 ⟨0⟩ dfcId 1
  let dfcPersists := (gDfc2.object! dfcId).status.transformed &&
    (gDfc2.object! dfcId).status.monstrous &&
    gDfc2.hasKeyword (gDfc2.object! dfcId) (· == Keyword.trample)
  -- Leaving the battlefield (flicker/blink): resets monstrous AND monstrosityX so it can become monstrous again!
  let (gEx, exId) := gF1.move lid .exile none
  let (gRet, retId) := gEx.putOntoBattlefield exId ⟨0⟩
  let gRetAgain := activateXMonstrosity (everyColor gRet ⟨0⟩ 10) ⟨0⟩ retId 4
  let blinkResets := !(gRet.object! retId).status.monstrous &&
    (gRet.object! retId).status.monstrosityX == none &&
    (gRetAgain.object! retId).status.monstrous &&
    (gRetAgain.object! retId).status.monstrosityX == some 4 &&
    (gRetAgain.object! retId).status.plusOnePlusOne == 4
  -- Non-copiability (CR 701.37b): copying a monstrous permanent does NOT copy monstrous or monstrosityX!
  let gCp0 := addPermanent gF1 monCreature22 ⟨0⟩ ⟨0⟩
  let cpId := (namedPermanent gCp0 "Bear Dummy").id
  let gCp1 := gCp0.createEffect (.copy cpId monStaticLordX)
  let gCpTok := Idle.settle (gF1.createKindTokens ⟨0⟩ (.copyOf (.inZones .battlefield (.named (.literal "Titan Lord Test"))) #[]) 1) 10
  let tokCopies := (gCpTok.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gCpTok.name o == "Titan Lord Test")
  let copyNotMonstrous := !(gCp1.object! cpId).status.monstrous &&
    (gCp1.object! cpId).status.monstrosityX == none &&
    tokCopies.size == 1 &&
    tokCopies.all (fun t => !t.status.monstrous && t.status.monstrosityX == none)
  -- Already-monstrous permanent becoming a copy of a non-monstrous permanent STAYS monstrous (CR 701.37b)!
  let gMonBecomesCopy := gF1.createEffect (.copy lid monCreature22)
  let monSurvivesBecomingCopy := (gMonBecomesCopy.object! lid).status.monstrous &&
    (gMonBecomesCopy.object! lid).status.monstrosityX == some 3
  leftNoTrigger && phasedOutNoTrigger && controlPersists && phasingPersists &&
    loseAllPersists && loseAllResumes && noncreaturePersists && dfcPersists &&
    blinkResets && copyNotMonstrous && monSurvivesBecomingCopy

/-! ### 5. CR 701.37b: `"monstrous"` / `"non-monstrous"` Targeting & Activation Restrictions -/

#guard
  let g0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 10) monNotMonstrousGate ⟨0⟩ ⟨0⟩)
    monCreature22 ⟨1⟩ ⟨1⟩
  let cid := (namedPermanent g0 "Calm Beast Test").id
  let oid := (namedPermanent g0 "Bear Dummy").id
  let g0 := addToHand (addToHand g0 monKillMonstrousSpell ⟨0⟩) monKillNonMonstrousSpell ⟨0⟩
  let slayMonId := (handCardNamed g0 ⟨0⟩ "Slay Monstrous Test").id
  let slayNonMonId := (handCardNamed g0 ⟨0⟩ "Slay Non-Monstrous Test").id
  -- Before becoming monstrous: "Activate only if isn't monstrous" works; Slay Monstrous has no legal target
  let beforeGateOk := g0.canActivate ⟨0⟩ (g0.object! cid) ((g0.activatedAbilitiesOf (g0.object! cid))[1]!) &&
    (g0.legalTargets ⟨0⟩ (g0.object! slayMonId).printed.spellEffect.get! (some slayMonId)).isEmpty &&
    (g0.legalTargets ⟨0⟩ (g0.object! slayNonMonId).printed.spellEffect.get! (some slayNonMonId)).contains (.permanent cid)
  -- After becoming monstrous: "Activate only if isn't monstrous" is blocked; Slay Monstrous can target ONLY cid;
  -- Slay Non-Monstrous can target ONLY oid!
  let g1 := activateConstMonstrosity g0 ⟨0⟩ cid 0
  let slayMonTgts := g1.legalTargets ⟨0⟩ (g1.object! slayMonId).printed.spellEffect.get! (some slayMonId)
  let slayNonMonTgts := g1.legalTargets ⟨0⟩ (g1.object! slayNonMonId).printed.spellEffect.get! (some slayNonMonId)
  let afterGateOk := !g1.canActivate ⟨0⟩ (g1.object! cid) ((g1.activatedAbilitiesOf (g1.object! cid))[1]!) &&
    slayMonTgts == #[.permanent cid] &&
    slayNonMonTgts == #[.permanent oid]
  beforeGateOk && afterGateOk

/-! ### 6. CR 701.37c: Linked `X` in `Monstrosity X` Triggers, LKI, X = 0, & Trigger Copying -/

#guard
  let g0 := addPermanent (everyColor monMain ⟨0⟩ 15) monHydraBroodmaster ⟨0⟩ ⟨0⟩
  let hid := (namedPermanent g0 "Hydra Broodmaster Test").id
  -- (a) X = 3 pays {6}{G}, puts 3 +1/+1 counters, creates three 3/3 Hydra tokens!
  let mana0 := (g0.player ⟨0⟩).manaPool.total
  let gX3 := activateXMonstrosity g0 ⟨0⟩ hid 3
  let hydras3 := (gX3.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gX3.hasSubtype o .hydra)
  let hydra3Ok := (gX3.object! hid).status.monstrous &&
    (gX3.object! hid).status.monstrosityX == some 3 &&
    (gX3.object! hid).status.plusOnePlusOne == 3 &&
    (gX3.player ⟨0⟩).manaPool.total == mana0 - 7 &&
    hydras3.size == 3 &&
    hydras3.all (fun h => gX3.power h == 3 && gX3.toughness h == 3)
  -- (b) X = 0 pays {G}, puts 0 counters, STILL becomes monstrous, triggers and creates 0 tokens!
  let gX0 := activateXMonstrosity g0 ⟨0⟩ hid 0
  let hydras0 := (gX0.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gX0.hasSubtype o .hydra)
  let hydra0Ok := (gX0.object! hid).status.monstrous &&
    (gX0.object! hid).status.monstrosityX == some 0 &&
    (gX0.object! hid).status.plusOnePlusOne == 0 &&
    monstrousEventCount gX0 (some hid) == 1 &&
    hydras0.isEmpty
  -- (c) LKI (CR 608.2h / 701.37c): Hydra Broodmaster dies while its becomes-monstrous trigger is on stack ->
  -- trigger STILL creates three 3/3 Hydras!
  let gOnStack := resolveXMonstrosityToTrigger g0 ⟨0⟩ hid 3
  let (gDied, _) := gOnStack.move hid (.graveyard ⟨0⟩) none
  let gLkiDone := Idle.settle gDied 30
  let hydrasLki := (gLkiDone.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gLkiDone.hasSubtype o .hydra)
  let lkiOk := gOnStack.stack.size == 1 &&
    hydrasLki.size == 3 &&
    hydrasLki.all (fun h => gLkiDone.power h == 3 && gLkiDone.toughness h == 3)
  -- (d) Copying the becomes-monstrous trigger on the stack preserves X = 3 -> creates 6 Hydras total!
  let trigObjId := (gOnStack.stack.back?.map (·.objectId)).getD ⟨0⟩
  let (gCopied, _) := gOnStack.copyStackSpellWithId (gOnStack.object! trigObjId) ⟨0⟩
  let gCopyDone := Idle.settle gCopied 40
  let hydrasCopy := (gCopyDone.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gCopyDone.hasSubtype o .hydra)
  let copyTrigOk := hydrasCopy.size == 6 &&
    hydrasCopy.all (fun h => gCopyDone.power h == 3 && gCopyDone.toughness h == 3)
  -- Second Monstrosity X activation with a DIFFERENT X = 5 does NOT overwrite monstrosityX = some 3 (CR 701.37a,c)!
  let gX3Again := activateXMonstrosity (everyColor gX3 ⟨0⟩ 15) ⟨0⟩ hid 5
  let hydras3Again := (gX3Again.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gX3Again.hasSubtype o .hydra)
  let secondDiffXNoOp := (gX3Again.object! hid).status.monstrous &&
    (gX3Again.object! hid).status.monstrosityX == some 3 &&
    (gX3Again.object! hid).status.plusOnePlusOne == 3 &&
    hydras3Again.size == 3 &&
    monstrousEventCount gX3Again (some hid) == 1
  hydra3Ok && hydra0Ok && lkiOk && copyTrigOk && secondDiffXNoOp

/-! ### 7. CR 701.37c: Linked `X` in Divided Damage, Counted Targets & Target Predicates -/

#guard
  -- (a) Polukranos with X = 3 splits 2 + 1 damage across two opponent creatures!
  let gP0 := addPermanent (addPermanent (addPermanent (everyColor monMain ⟨0⟩ 12)
    monPolukranos ⟨0⟩ ⟨0⟩) monCreature22 ⟨1⟩ ⟨1⟩) monCreature33 ⟨1⟩ ⟨1⟩
  let pid := (namedPermanent gP0 "Polukranos Test").id
  let bearId := (namedPermanent gP0 "Bear Dummy").id
  let giantId := (namedPermanent gP0 "Giant Dummy").id
  let gPTrig := resolveXMonstrosityToTrigger gP0 ⟨0⟩ pid 3
  let polPrompted := gPTrig.pending == .chooseTargets ⟨0⟩ && gPTrig.announcingDividedDamage
  let gPDiv := Idle.settle
    (mustApply gPTrig ⟨0⟩ (.divideDamage #[(.permanent bearId, 2), (.permanent giantId, 1)])) 30
  let polDivOk := (gP0.findObject? bearId).isSome &&
    (gPDiv.findObject? bearId).isNone && -- 2 damage killed the 2/2
    (gPDiv.object! giantId).status.damage == 1
  -- (b) Polukranos with X = 3 and NO opponent creatures: trigger removed from stack (CR 603.3d / 601.2d)!
  let gPEmpty := addPermanent (everyColor monMain ⟨0⟩ 12) monPolukranos ⟨0⟩ ⟨0⟩
  let pidE := (namedPermanent gPEmpty "Polukranos Test").id
  let gPNoTgt := resolveXMonstrosityToTrigger gPEmpty ⟨0⟩ pidE 3
  let polNoTgtRemoved := (gPNoTgt.object! pidE).status.monstrous &&
    gPNoTgt.stack.isEmpty && gPNoTgt.pending == .none
  -- (c) Polukranos with X = 0 and NO opponent creatures: trigger goes on stack with 0 targets and resolves!
  let gPX0 := resolveXMonstrosityToTrigger gPEmpty ⟨0⟩ pidE 0
  let gPX0Done := Idle.settle gPX0 20
  let polZeroGoesOnStack := (gPX0.object! pidE).status.monstrous &&
    (gPX0.object! pidE).status.monstrosityX == some 0 &&
    gPX0.stack.size == 1 && gPX0.pending == .none && gPX0Done.stack.isEmpty
  -- (d) "up to X target creatures": X = 2 prompts & taps chosen targets; X = 0 skips target prompt cleanly!
  let gK0 := addPermanent (addPermanent (addPermanent (everyColor monMain ⟨0⟩ 10)
    monUpToXTapper ⟨0⟩ ⟨0⟩) monCreature22 ⟨1⟩ ⟨1⟩) monCreature33 ⟨1⟩ ⟨1⟩
  let kid := (namedPermanent gK0 "Kraken Test").id
  let kBear := (namedPermanent gK0 "Bear Dummy").id
  let kGiant := (namedPermanent gK0 "Giant Dummy").id
  let gK2Trig := resolveXMonstrosityToTrigger gK0 ⟨0⟩ kid 2
  let gK2Done := Idle.settle (mustApply gK2Trig ⟨0⟩ (.targets #[.permanent kBear, .permanent kGiant])) 20
  let upToX2Ok := gK2Trig.pending == .chooseTargets ⟨0⟩ &&
    (gK2Done.object! kBear).status.tapped && (gK2Done.object! kGiant).status.tapped
  let gK0Trig := resolveXMonstrosityToTrigger gK0 ⟨0⟩ kid 0
  let upToX0Ok := gK0Trig.stack.size == 1 && gK0Trig.pending == .none
  -- (e) "destroy X target artifacts": X = 2 with only 1 artifact -> removed (CR 603.3d); with 2 artifacts -> destroys both!
  let gA1 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 10)
    monExactXArtifacts ⟨0⟩ ⟨0⟩) monArtifactBear ⟨1⟩ ⟨1⟩
  let aid1 := (namedPermanent gA1 "Shatter Giant Test").id
  let gA1Res := resolveXMonstrosityToTrigger gA1 ⟨0⟩ aid1 2
  let exactXShortRemoved := (gA1Res.object! aid1).status.monstrous && gA1Res.stack.isEmpty
  let gA2 := addPermanent gA1 monArtifactBear ⟨1⟩ ⟨1⟩
  let arts := (gA2.permanentsOf ⟨1⟩).filter (fun o => gA2.name o == "Artifact Dummy")
  let gA2Trig := resolveXMonstrosityToTrigger gA2 ⟨0⟩ aid1 2
  let gA2Done := Idle.settle (mustApply gA2Trig ⟨0⟩ (.targets (arts.map (fun a => .permanent a.id)))) 20
  let exactX2Ok := gA2Trig.pending == .chooseTargets ⟨0⟩ &&
    ((gA2Done.permanentsOf ⟨1⟩).filter (fun o => gA2Done.name o == "Artifact Dummy")).isEmpty
  -- (f) "destroy target creature with toughness X or less": X = 2 allows 2/2, rejects 3/3!
  let gT0 := addPermanent (addPermanent (addPermanent (everyColor monMain ⟨0⟩ 10)
    monToughnessXFilter ⟨0⟩ ⟨0⟩) monCreature22 ⟨1⟩ ⟨1⟩) monCreature33 ⟨1⟩ ⟨1⟩
  let tid := (namedPermanent gT0 "Gorgon X Test").id
  let tBear := (namedPermanent gT0 "Bear Dummy").id
  let tGiant := (namedPermanent gT0 "Giant Dummy").id
  let gTTrig := resolveXMonstrosityToTrigger gT0 ⟨0⟩ tid 2
  let badGiantRejected := !(gTTrig.apply ⟨0⟩ (.target (.permanent tGiant))).isOk
  let gTDone := Idle.settle (mustApply gTTrig ⟨0⟩ (.target (.permanent tBear))) 20
  let predXOk := badGiantRejected && (gTDone.findObject? tBear).isNone && (gTDone.findObject? tGiant).isSome
  polPrompted && polDivOk && polNoTgtRemoved && polZeroGoesOnStack &&
    upToX2Ok && upToX0Ok && exactXShortRemoved && exactX2Ok && predXOk

/-! ### 8. CR 701.37c: Linked `X` in Static, Other Triggered, Activated & Mana Abilities + Scope Isolation -/

#guard
  -- (a) Static ability referencing X: other creatures get +0/+0 before monstrous, +3/+3 after Monstrosity X = 3!
  let gS0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 10) monStaticLordX ⟨0⟩ ⟨0⟩)
    monCreature22 ⟨0⟩ ⟨0⟩
  let sid := (namedPermanent gS0 "Titan Lord Test").id
  let sBear := (namedPermanent gS0 "Bear Dummy").id
  let staticBefore := gS0.power (gS0.object! sBear) == 2 && gS0.toughness (gS0.object! sBear) == 2
  let gS1 := activateXMonstrosity gS0 ⟨0⟩ sid 3
  let staticAfter := gS1.power (gS1.object! sBear) == 5 && gS1.toughness (gS1.object! sBear) == 5
  -- (b) Other triggered abilities on the same permanent (attack trigger + look-back dies trigger)!
  let gAD0 := addPermanent (everyColor monMain ⟨0⟩ 10) monAttackAndDiesX ⟨0⟩ ⟨0⟩
  let adId := (namedPermanent gAD0 "Colossus Echo Test").id
  let gAD1 := activateXMonstrosity gAD0 ⟨0⟩ adId 2
  let adHand0 := (gAD1.handObjects ⟨0⟩).size
  let adOppLife0 := (gAD1.player ⟨1⟩).life
  let gAtk := passBoth (skipTo gAD1 .beginningOfCombat 80)
  let gAtk := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[adId])) 30
  let attackTrigXOk := (gAtk.handObjects ⟨0⟩).size == adHand0 + 2
  -- Non-monstrous Colossus Echo Test dying does NOT trigger its intervening-if dies trigger!
  let (gNotMonDies, _) := gAD0.move adId (.graveyard ⟨0⟩) none
  let gNotMonDiesDone := Idle.settle gNotMonDies 30
  let notMonDiesNoTrig := (gNotMonDiesDone.player ⟨1⟩).life == adOppLife0
  let (gDies, _) := gAD1.move adId (.graveyard ⟨0⟩) none
  let gDiesDone := Idle.settle gDies 30
  let diesTrigXOk := notMonDiesNoTrig && (gDiesDone.player ⟨1⟩).life == adOppLife0 - 2
  -- (c) Non-{X} activated abilities, target check at fixed X, mana ability, and shadowing by own {X} cost!
  let gAct0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 12)
    monActivatedAndManaX ⟨0⟩ ⟨0⟩) monCreature33 ⟨1⟩ ⟨1⟩
  let archId := (namedPermanent gAct0 "Archon X Test").id
  let gAct1 := activateXMonstrosity gAct0 ⟨0⟩ archId 2
  let actHand0 := (gAct1.handObjects ⟨0⟩).size
  -- Index 1: "{1}: Draw X cards. Activate only if monstrous." -> draws 2!
  let gDrawX := Idle.settle (mustApply (mustApply gAct1 ⟨0⟩ (.activate archId 1)) ⟨0⟩ .pay) 20
  let nonXActOk := (gDrawX.handObjects ⟨0⟩).size == actHand0 + 2
  -- Index 2: "{1}: Destroy target creature with toughness X or less." -> X is fixed at 2, so 3/3 is NOT a legal target!
  let fixedXTargetBlocked := !gAct1.canActivate ⟨0⟩ (gAct1.object! archId)
    ((gAct1.activatedAbilitiesOf (gAct1.object! archId))[2]!)
  -- Index 3: "{X}{R}: Deal X damage to target player." -> own {X} = 4 shadows monstrosityX = 2,
  -- AND own {X} = 0 ALSO shadows monstrosityX = 2 (deals 0, NOT 2)!
  let oppLifeAct0 := (gAct1.player ⟨1⟩).life
  let gOwnX := Idle.settle
    (mustApply (mustApply (mustApply (mustApply gAct1 ⟨0⟩ (.activate archId 3)) ⟨0⟩ (.chooseX 4))
      ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let gOwnX0 := Idle.settle
    (mustApply (mustApply (mustApply (mustApply gAct1 ⟨0⟩ (.activate archId 3)) ⟨0⟩ (.chooseX 0))
      ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 30
  let ownXShadowsOk := (gOwnX.player ⟨1⟩).life == oppLifeAct0 - 4 &&
    (gOwnX0.player ⟨1⟩).life == oppLifeAct0
  -- Mana ability "{T}: Add X {G}. Activate only if monstrous." -> adds 2 {G}!
  let gMana0 := { gAct1 with players := gAct1.players.map fun pl =>
    if pl.id == ⟨0⟩ then { pl with manaPool := ManaPool.empty } else pl }
  let gMana1 := mustApply gMana0 ⟨0⟩ (.activateManaAbility archId 0 #[.colored .green, .colored .green])
  let manaXOk := (gMana1.player ⟨0⟩).manaPool.green == 2
  -- (d) Negative scope checks (CR 701.37c):
  --   1. Different permanent watching "becomes monstrous" does NOT inherit X (draws 0, not 3)!
  let gOther0 := addPermanent (addPermanent (everyColor monMain ⟨0⟩ 12)
    monStaticLordX ⟨0⟩ ⟨0⟩) monTeamWatcherUnrelatedX ⟨0⟩ ⟨0⟩
  let otherHand0 := (gOther0.handObjects ⟨0⟩).size
  let gOther1 := activateXMonstrosity gOther0 ⟨0⟩ (namedPermanent gOther0 "Titan Lord Test").id 3
  let foreignXZero := (gOther1.handObjects ⟨0⟩).size == otherHand0
  --   2. Constant "Monstrosity 3" does NOT set monstrosityX (unrelated X = 0, not 3)!
  let gConst0 := addPermanent (everyColor monMain ⟨0⟩ 10) monConstWithUnrelatedX ⟨0⟩ ⟨0⟩
  let constHand0 := (gConst0.handObjects ⟨0⟩).size
  let gConst1 := activateConstMonstrosity gConst0 ⟨0⟩ (namedPermanent gConst0 "Const Monster Test").id
  let constXZero := (gConst1.object! (namedPermanent gConst1 "Const Monster Test").id).status.monstrosityX == none &&
    (gConst1.handObjects ⟨0⟩).size == constHand0
  --   3. Creature cast with spell {X} = 5 that becomes monstrous with Monstrosity X = 2 uses 2 (NOT 5)!
  let gCastX0 := addToHand (everyColor monMain ⟨0⟩ 15) monCastXAndMonX ⟨0⟩
  let castCardId := (handCardNamed gCastX0 ⟨0⟩ "Dual X Hydra Test").id
  let gCastX1 := Idle.settle (mustApply (mustApply (mustApply gCastX0 ⟨0⟩ (.cast castCardId))
    ⟨0⟩ (.chooseX 5)) ⟨0⟩ .pay) 30
  let dualId := (namedPermanent gCastX1 "Dual X Hydra Test").id
  let dualHand0 := (gCastX1.handObjects ⟨0⟩).size
  let gCastX2 := activateXMonstrosity gCastX1 ⟨0⟩ dualId 2
  let monXOverridesCastX := (gCastX2.object! dualId).status.monstrosityX == some 2 &&
    (gCastX2.handObjects ⟨0⟩).size == dualHand0 + 2
  staticBefore && staticAfter && attackTrigXOk && diesTrigXOk && nonXActOk &&
    fixedXTargetBlocked && ownXShadowsOk && manaXOk && foreignXZero &&
    constXZero && monXOverridesCastX

/-! ### 9. Watchers (Batch & Aura Host) and Replay Determinism -/

#guard
  -- (a) Aura watching "Whenever enchanted creature becomes monstrous, draw a card."
  let gA0 := addPermanent (everyColor monMain ⟨0⟩ 10) monNotMonstrousGate ⟨0⟩ ⟨0⟩
  let hostId := (namedPermanent gA0 "Calm Beast Test").id
  let gA0 := addToHand gA0 monAuraWatcher ⟨0⟩
  let auraCardId := (handCardNamed gA0 ⟨0⟩ "Monstrous Aura Test").id
  let gA1 := Idle.settle (mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast auraCardId))
    ⟨0⟩ (.target (.permanent hostId))) ⟨0⟩ .pay) 30
  let auraHand0 := (gA1.handObjects ⟨0⟩).size
  let gA2 := activateConstMonstrosity gA1 ⟨0⟩ hostId 0
  let auraWatcherOk := (gA2.handObjects ⟨0⟩).size == auraHand0 + 1
  -- (b) Batch watcher "Whenever one or more creatures you control become monstrous":
  -- two creatures becoming monstrous in one batch trigger once (+2 life, not +4)!
  let gB0 := addPermanent (addPermanent (addPermanent monMain monCreature22 ⟨0⟩ ⟨0⟩)
    monCreature33 ⟨0⟩ ⟨0⟩) monBatchWatcher ⟨0⟩ ⟨0⟩
  let life0 := (gB0.player ⟨0⟩).life
  let gB1 := Idle.settle
    (gB0.applyAbilityEffect ⟨0⟩
      { body := .permanent (.monstrosity (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you])) (.const 1)) }
      #[] none) 30
  let batchWatcherOk := (gB1.player ⟨0⟩).life == life0 + 2 &&
    monstrousEventCount gB1 == 2
  -- (c) Quoted/granted Monstrosity X + granted becomes-monstrous trigger via Aura:
  -- Bear Dummy gets both abilities from an Aura, becomes monstrous with X = 2 (draws 2),
  -- and retains both `monstrous` and `monstrosityX = some 2` even after the Aura leaves!
  let gG0 := addPermanent (everyColor monMain ⟨0⟩ 10) monCreature22 ⟨0⟩ ⟨0⟩
  let gBearId := (namedPermanent gG0 "Bear Dummy").id
  let gG0 := addToHand gG0 monAuraGrantX ⟨0⟩
  let grantAuraCardId := (handCardNamed gG0 ⟨0⟩ "Bestow Monstrosity Test").id
  let gG1 := Idle.settle (mustApply (mustApply (mustApply gG0 ⟨0⟩ (.cast grantAuraCardId))
    ⟨0⟩ (.target (.permanent gBearId))) ⟨0⟩ .pay) 30
  let grantAuraId := (namedPermanent gG1 "Bestow Monstrosity Test").id
  let gHand0 := (gG1.handObjects ⟨0⟩).size
  let gG2 := activateXMonstrosity gG1 ⟨0⟩ gBearId 2 0
  let (gG3, _) := gG2.move grantAuraId (.graveyard ⟨0⟩) none
  let grantedOk := (gG2.object! gBearId).status.monstrous &&
    (gG2.object! gBearId).status.monstrosityX == some 2 &&
    (gG2.object! gBearId).status.plusOnePlusOne == 2 &&
    (gG2.handObjects ⟨0⟩).size == gHand0 + 2 &&
    (gG3.object! gBearId).status.monstrous &&
    (gG3.object! gBearId).status.monstrosityX == some 2
  -- (d) Replay determinism: `Game.replayEvents` reconstructs both `monstrous` and `monstrosityX`!
  let gR0 := addPermanent (everyColor monMain ⟨0⟩ 10) monStaticLordX ⟨0⟩ ⟨0⟩
  let rid := (namedPermanent gR0 "Titan Lord Test").id
  let gR1 := activateXMonstrosity gR0 ⟨0⟩ rid 3
  let replayed := gR0.replayEvents (gR1.events.extract gR0.events.size gR1.events.size)
  let replayOk := (replayed.object! rid).status.monstrous == true &&
    (replayed.object! rid).status.monstrosityX == some 3 &&
    (replayed.object! rid).status.plusOnePlusOne == 3
  auraWatcherOk && batchWatcherOk && grantedOk && replayOk

end Mtg.Engine.Tests.Monstrosity
end

/-! ## Consolidated from `ForMirrodin.lean` -/

section
/-!
# For Mirrodin! (CR 702.163)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.163 (`702.163a`):
- Parser, AST, `MechanicKeyword.forMirrodin`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.hasForMirrodin`, `KeywordAbility.expand`, `KeywordAbility.displayOrder`,
  `TokenSpec.forMirrodinRebel`, `HasTextChange` identity (both color word and creature type),
  strict `!` and non-parameterized negative parse guards, proper `Mirrodin` capitalization, and
  `renderFullOracle` structural `BEq CardDef` round-trips across standalone, reminder text,
  inline, duplicate, static/tribal/temporary/mass grant, Equipment/Aura, token, copy modification,
  Emblem, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup, keyword-predicate
  (`with` / `without for Mirrodin!`), `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.163a core ETB trigger semantics: casting and direct-to-battlefield entry trigger
  onto the stack with a priority window before token creation, creating an exact `2/2` red
  Rebel creature token (`isToken = true`, `name = "Rebel"`, `types = #[.creature]`,
  `subtypes = #[.rebel]`, `colors = ColorSet.singleton .red`, `manaValue = 0`, untapped,
  summoning sick) and immediately attaching the Equipment to it; Equipment static buffs,
  turn-conditional abilities (*Hexgold Halberd*), `-1` toughness (*Barbed Batterfist*), and
  haste (*Dragonwing Glider*) apply immediately; re-equipping leaves the `2/2` red Rebel alive;
  mid-resolution CR 704.3 SBA safety under static `-2 / -2` when the Equipment grants toughness
  vs. CR 704.5f death when it does not; CR 115.10a non-targeting bypasses Shroud/Hexproof;
  CR 702.16d / 701.3b protection (including red-creature protection from artifacts and Rebel
  protection from red against a red Equipment) blocks attachment while still creating the Rebel;
  non-battlefield cast-countered/discard/mill events do NOT trigger For Mirrodin!
- Mid-stack resolution & CR 113.7a / 301.5c–d / 400.7 / 609.3 / 700.7 / 701.3b / 702.26b edge
  cases: Equipment destroyed/bounced/exiled before resolution still creates the Rebel token;
  blinked Equipment creates a new object (CR 400.7) so the old trigger creates a Rebel without
  attaching while the new trigger attaches to its own Rebel; phased-out Equipment (CR 702.26b);
  ability loss mid-stack (CR 113.7a); opponent stealing Equipment mid-stack (CR 301.5d / 701.3a:
  original controller creates the Rebel and the opponent-controlled Equipment still attaches);
  animated creature-Equipment (CR 301.5c) and non-Equipment permanents (CR 700.7) still create
  the Rebel without attaching; losing Equipment subtype mid-stack; re-attaching from an existing
  creature when a second trigger resolves
- CR 113.2c cumulative multiple instances: printed duplicate `For Mirrodin!`, printed + static
  grant, dual static grants, *Stifle* countering one trigger while the other resolves, and
  Rebel ETB watcher counts
- CR 616.1 token-creation replacements & CR 301.5c / 701.3a–b legal-host attachment pool
  filtering: token doubler (*Anointed Procession*) creates two Rebels and prompts interactive
  `Pending.chooseObjects` selection (and under mid-stack steal, prompts the Equipment's
  controller per CR 301.5c); extra noncreature Food token replacement filters out the illegal
  Food and attaches directly to the Rebel with zero spurious prompt; token doubler with an
  animated creature-Equipment or protection-from-artifacts Rebels produces zero spurious prompt;
  token-type replacement (*Divine Visitation*-style) attaches to the replaced creature token;
  noncreature Treasure replacement stays unattached; non-commuting CR 616.1 doubler + extra-Food
  replacement pauses for ordering and offers ONLY the legal Rebel creatures for attachment
- CR 613 Layers 1a, 3, and 6 & face-down masking (CR 708.2a / 708.8): clones/copies (CR 707.2),
  Layer 3 text-change immunity (CR 612.2 for BOTH color word `red → blue` and creature type
  `Rebel → Elf`), Layer 6 grants (static Equipment grant, Aura, Emblem, `Max speed —` incl.
  CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup), Layer 6 removals
  (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps, CR 101.2
  `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, `"with"`/`"without for Mirrodin!"`
  predicates (battlefield & graveyard), and Morph face-down masking
- CR 603.2d trigger doubling (artifact/permanent ETB doubler doubles For Mirrodin!;
  attack-trigger-only doubler does not; artifact-and-creature ETB suppressor suppresses it),
  3-player FFA multiplayer (incl. CR 800.4a controller departure), Two-Headed Giant per-head
  control isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.ForMirrodin
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def fmMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def fmEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def fmRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def fmStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Cast a non-targeted spell from `caster`'s hand, pay its cost, and resolve the spell onto the
battlefield, stopping with any resulting ETB triggers sitting on the stack. -/
private def fmCastToEtbStack (g : Game) (caster : PlayerId) (cardId : ObjectId) : Game :=
  let g1 := mustApply (mustApply g caster (.cast cardId)) caster .pay
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass
  fmStackWaitingTriggers g2

/-- Put `c` directly onto the battlefield under `ctrl` via a resolution move (without casting),
stopping with any ETB triggers sitting on the stack. -/
private def fmPutToBattlefieldEtbStack (g : Game) (c : CardDef) (ctrl : PlayerId) : Game × ObjectId :=
  let g0 := addToHand g c ctrl
  let cid := (handCardNamed g0 ctrl c.name).id
  let g1 := g0.applyAbilityEffect ctrl
    { body := .moveZone (.inZones .yourHand (.sameAs .this)) (.battlefield .controller) .put {} }
    #[] (some cid)
  let g2 := fmStackWaitingTriggers (g1.receivePriority g1.activePlayer)
  let pid := (g2.battlefield.filter (fun o => g2.name o == c.name && g2.controlledBy o ctrl)).back?.map (·.id)
    |>.getD cid
  (g2, pid)

/-- All live Rebel creature tokens on the battlefield controlled by `p`. -/
private def fmRebelTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .rebel

/-- All live Food tokens on the battlefield controlled by `p`. -/
private def fmFoodTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .food

/-- All live Treasure tokens on the battlefield controlled by `p`. -/
private def fmTreasureTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .treasure

/-- All live Angel tokens on the battlefield controlled by `p`. -/
private def fmAngelTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .angel

private def fmIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def fmIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.163a) -/

private def fmHexgoldHalberd : CardDef :=
  fromOracle [
    "Hexgold Halberd Test", "{1}{R}", "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "During your turn, equipped creature has first strike and trample.",
    "Equip {2}{R}"
  ]

private def fmDragonwingGlider : CardDef :=
  fromOracle [
    "Dragonwing Glider Test", "{3}{R}{R}", "Artifact — Equipment",
    "For Mirrodin!",
    "Equipped creature gets +2/+2 and has flying and haste.",
    "Equip {3}{R}{R}"
  ]

private def fmBarbedBatterfist : CardDef :=
  fromOracle [
    "Barbed Batterfist Test", "{1}{R}", "Artifact — Equipment",
    "For Mirrodin!",
    "Equipped creature gets +1/-1.",
    "Equip {1}"
  ]

private def fmPlainMirrodinEquipment : CardDef :=
  fromOracle [
    "Mirran Blade Test", "{2}", "Artifact — Equipment",
    "For Mirrodin!",
    "Equipped creature gets +2/+2.",
    "Equip {2}"
  ]

private def fmPowerOnlyEquipment : CardDef :=
  fromOracle [
    "Mirran Pike Test", "{1}", "Artifact — Equipment",
    "For Mirrodin!",
    "Equipped creature gets +1/+0.",
    "Equip {1}"
  ]

private def fmInlineFlash : CardDef :=
  fromOracle [
    "Ambush Halberd Test", "{2}", "Artifact — Equipment",
    "Flash, for Mirrodin!",
    "Equipped creature gets +1/+0.",
    "Equip {2}"
  ]

private def fmDoublePrinted : CardDef :=
  fromOracle [
    "Twin Mirran Gear Test", "{3}", "Artifact — Equipment",
    "For Mirrodin!",
    "For Mirrodin!",
    "Equipped creature gets +1/+1.",
    "Equip {2}"
  ]

private def fmDoubleInline : CardDef :=
  fromOracle [
    "Twin Inline Mirran Gear Test", "{3}", "Artifact — Equipment",
    "For Mirrodin!, for Mirrodin!",
    "Equip {2}"
  ]

private def fmNonEquipmentArtifact : CardDef :=
  fromOracle [
    "Relic of Mirrodin Test", "{2}", "Artifact",
    "For Mirrodin!"
  ]

private def fmNonEquipmentCreature : CardDef :=
  fromOracle [
    "Mirran Automaton Test", "{2}", "Artifact Creature — Construct", "2/2",
    "For Mirrodin!"
  ]

private def fmPlainEquipment : CardDef :=
  fromOracle [
    "Plain Mirran Sword Test", "{1}", "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def fmVanillaBear : CardDef :=
  fromOracle [
    "Mirran Bear Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def fmStaticEquipmentGrant : CardDef :=
  fromOracle [
    "Mirran Armory Test", "{2}{W}", "Enchantment",
    "Equipment you control have for Mirrodin!."
  ]

private def fmStaticArtifactGrant : CardDef :=
  fromOracle [
    "Mirran Forge Test", "{3}{W}", "Enchantment",
    "Artifacts you control have for Mirrodin!."
  ]

private def fmTempGrantSpell : CardDef :=
  fromOracle [
    "Rally Mirrodin Test", "{R}", "Instant",
    "Target artifact gains for Mirrodin! until end of turn."
  ]

private def fmEquipGrant : CardDef :=
  fromOracle [
    "Rebel's Mantle Test", "{2}", "Artifact — Equipment",
    "Equipped creature has for Mirrodin!.",
    "Equip {1}"
  ]

private def fmAuraGrant : CardDef :=
  fromOracle [
    "Mirran Blessing Test", "{1}{W}", "Enchantment — Aura",
    "Enchant permanent",
    "Enchanted permanent has for Mirrodin!."
  ]

private def fmTokenWithForMirrodin : CardDef :=
  fromOracle [
    "Forge Rebel Blade Test", "{2}{R}", "Sorcery",
    "Create a colorless Equipment artifact token with for Mirrodin!."
  ]

private def fmCopyModWithForMirrodin : CardDef :=
  fromOracle [
    "Mirror Mirran Blade Test", "{3}{U}", "Sorcery",
    "Create a token that's a copy of target artifact you control, except it has for Mirrodin!."
  ]

private def fmEmblemSpell : CardDef :=
  fromOracle [
    "Mirran Banner Emblem Test", "{3}{W}", "Sorcery",
    "You get an emblem with \"Equipment you control have for Mirrodin!.\""
  ]

private def fmMaxSpeedEquip : CardDef :=
  fromOracle [
    "Speed Halberd Test", "{2}", "Artifact — Equipment",
    "Max speed — For Mirrodin!",
    "Equipped creature gets +2/+1.",
    "Equip {2}"
  ]

private def fmSolvedCase : CardDef :=
  fromOracle [
    "Case of the Mirran Resistance Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more artifacts.",
    "Solved — Equipment you control have for Mirrodin!."
  ]

private def fmInfinityEquip : CardDef :=
  fromOracle [
    "Harnessed Halberd Test", "{2}", "Artifact — Equipment",
    "{1}: Harness Harnessed Halberd Test.",
    "∞ — For Mirrodin!",
    "Equip {1}"
  ]

private def fmBackupCreature : CardDef :=
  fromOracle [
    "Mirran Trainer Test", "{3}{W}", "Creature — Human Rebel", "2/2",
    "Backup 1",
    "For Mirrodin!"
  ]

private def fmPredBuff : CardDef :=
  fromOracle [
    "Mirran Foundry Test", "{2}{W}", "Enchantment",
    "Creatures with for Mirrodin! get +1/+1."
  ]

private def fmPredDepIndestructible : CardDef :=
  fromOracle [
    "Mirran Aegis Test", "{2}{W}", "Enchantment",
    "Artifacts with for Mirrodin! have indestructible."
  ]

private def fmWithoutCantBlock : CardDef :=
  fromOracle [
    "Mirran Barrier Test", "{2}{W}", "Enchantment",
    "Creatures without for Mirrodin! can't block."
  ]

private def fmLoseForMirrodinSpell : CardDef :=
  fromOracle [
    "Strip Mirrodin Test", "{U}", "Instant",
    "Target permanent loses for Mirrodin! until end of turn."
  ]

private def fmStaticLoseAllArtifacts : CardDef :=
  fromOracle [
    "Nullify Mirran Artifacts Test", "{2}{U}", "Enchantment",
    "Artifacts lose all abilities."
  ]

private def fmStaticLoseForMirrodin : CardDef :=
  fromOracle [
    "Suppress Resistance Test", "{2}{W}", "Enchantment",
    "Equipment lose for Mirrodin!."
  ]

private def fmCantHaveForMirrodin : CardDef :=
  fromOracle [
    "Phyrexian Embargo Test", "{2}{W}", "Enchantment",
    "Artifacts your opponents control can't have for Mirrodin!."
  ]

private def fmMinusTwoMiasma : CardDef :=
  fromOracle [
    "Phyrexian Miasma Test", "{2}{B}{B}", "Enchantment",
    "All creatures get -2/-2."
  ]

private def fmShroudEnchantment : CardDef :=
  fromOracle [
    "Veil of Rebels Test", "{2}{U}", "Enchantment",
    "Creatures you control have shroud."
  ]

private def fmHexproofEnchantment : CardDef :=
  fromOracle [
    "Aegis of Rebels Test", "{2}{G}", "Enchantment",
    "Creatures you control have hexproof."
  ]

private def fmRedProtArtifacts : CardDef :=
  fromOracle [
    "Red Artifact Ward Test", "{2}{W}", "Enchantment",
    "Red creatures have protection from artifacts."
  ]

private def fmRebelProtRed : CardDef :=
  fromOracle [
    "Rebel Crimson Ward Test", "{2}{W}", "Enchantment",
    "Rebel creatures have protection from red."
  ]

private def fmAnimateArtifact : CardDef :=
  fromOracle [
    "Animate Mirran Gear Test", "{1}{U}", "Instant",
    "Target artifact becomes a 4/4 artifact creature until end of turn."
  ]

private def fmShatter : CardDef :=
  fromOracle [
    "Shatter Mirran Test", "{1}{R}", "Instant",
    "Destroy target artifact."
  ]

private def fmUnsummonArtifact : CardDef :=
  fromOracle [
    "Bounce Mirran Gear Test", "{U}", "Instant",
    "Return target artifact to its owner's hand."
  ]

private def fmBlinkArtifact : CardDef :=
  fromOracle [
    "Blink Mirran Gear Test", "{W}", "Instant",
    "Exile target artifact you control, then return it to the battlefield under its owner's control."
  ]

private def fmPhaseOutArtifact : CardDef :=
  fromOracle [
    "Phase Mirran Gear Test", "{U}", "Instant",
    "Target artifact phases out."
  ]

private def fmStealArtifact : CardDef :=
  fromOracle [
    "Steal Mirran Gear Test", "{2}{U}", "Instant",
    "Gain control of target artifact."
  ]

private def fmStifle : CardDef :=
  fromOracle [
    "Stifle Mirran Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def fmCounterspell : CardDef :=
  fromOracle [
    "Counterspell Mirran Test", "{U}{U}", "Instant",
    "Counter target spell."
  ]

private def fmMorphMirrodinEquipment : CardDef :=
  fromOracle [
    "Hidden Halberd Test", "{2}", "Artifact — Equipment",
    "For Mirrodin!",
    "Equipped creature gets +2/+2.",
    "Equip {2}",
    "Morph {1}"
  ]

private def fmSculptingSteel : CardDef :=
  fromOracle [
    "Mirran Sculpting Steel Test", "{3}", "Artifact",
    "You may have Mirran Sculpting Steel Test enter as a copy of any artifact on the battlefield."
  ]

private def fmTokenDoubler : CardDef :=
  fromOracle [
    "Mirran Procession Test", "{3}{W}", "Enchantment",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead."
  ]

private def fmExtraFoodRepl : CardDef :=
  fromOracle [
    "Mirran Extra Food Test", "{2}{G}", "Enchantment",
    "If you would create one or more tokens, instead create those tokens plus an additional Food token."
  ]

private def fmAngelRepl : CardDef :=
  fromOracle [
    "Mirran Divine Mirror Test", "{3}{W}{W}", "Enchantment",
    "If one or more tokens would be created under your control, that many 4/4 white Angel creature tokens with flying and vigilance are created instead."
  ]

private def fmAllToTreasureRepl : CardDef :=
  fromOracle [
    "Mirran Gilded Mirror Test", "{3}{R}", "Enchantment",
    "If one or more tokens would be created under your control, that many Treasure tokens are created instead."
  ]

private def fmRebelWatcher : CardDef :=
  fromOracle [
    "Rebel Welcome Test", "{1}{W}", "Enchantment",
    "Whenever a Rebel you control enters, you gain 1 life."
  ]

private def fmPanharmonicon : CardDef :=
  fromOracle [
    "Mirran Panharmonicon Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def fmAttackDoubler : CardDef :=
  fromOracle [
    "Mirran Attack Doubler Test", "{3}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def fmEtbSuppressor : CardDef :=
  fromOracle [
    "Mirran Hush Orb Test", "{2}", "Artifact",
    "Artifacts and creatures entering the battlefield don't cause abilities to trigger."
  ]

-- 1a. AST identity, parsing, tag round-trip, capitalization, cumulative (CR 113.2c / 702.163a),
-- displayOrder, TokenSpec.forMirrodinRebel, KeywordAbility.expand, HasTextChange, and strict negative guards
#guard
  let tag := KeywordTag.simple (.mechanic .forMirrodin)
  MechanicKeyword.ofName? "for mirrodin!" == some .forMirrodin &&
  MechanicKeyword.ofName? "for Mirrodin!" == some .forMirrodin &&
  MechanicKeyword.forMirrodin.oracleName == "for Mirrodin!" &&
  KeywordAbility.toOracleStr { capitalize := true } Keyword.forMirrodin == "For Mirrodin!" &&
  KeywordAbility.toOracleStr { capitalize := false } Keyword.forMirrodin == "for Mirrodin!" &&
  MechanicKeyword.forMirrodin.isCumulative &&
  MechanicKeyword.forMirrodin.displayOffset == 27 &&
  SimpleKeyword.ofName? "For Mirrodin!" == some (.mechanic .forMirrodin) &&
  SimpleKeyword.ofName? "for Mirrodin!" == some (.mechanic .forMirrodin) &&
  SimpleKeyword.ofName? "FOR MIRRODIN!" == some (.mechanic .forMirrodin) &&
  KeywordAbility.ofSimpleName? "For Mirrodin!" == some Keyword.forMirrodin &&
  KeywordTag.ofOracle? "for Mirrodin!" == some tag &&
  KeywordTag.ofOracle? "For Mirrodin!" == some tag &&
  Keyword.forMirrodin.isCumulative &&
  KeywordAbility.hasForMirrodin #[Keyword.forMirrodin] &&
  !KeywordAbility.hasForMirrodin #[Keyword.flying] &&
  Keyword.forMirrodin.matchesTag tag &&
  !Keyword.forMirrodin.matchesTag (.simple .flying) &&
  Keyword.forMirrodin.displayOrder == 62 &&
  Keyword.forMirrodin.displayOrder < (KeywordAbility.ward (CostSpec.ofGeneric 1)).displayOrder &&
  -- HasTextChange identity (CR 612.2: both color words and creature types leave keyword unchanged)
  HasTextChange.applyTextChanges #[.replaceColorWord .red .blue] Keyword.forMirrodin == Keyword.forMirrodin &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .rebel .elf] Keyword.forMirrodin == Keyword.forMirrodin &&
  -- Pure CR 702.163a expansion check
  (let exp := KeywordAbility.expand Keyword.forMirrodin
   exp.triggeredAbilities.size == 1 &&
   exp.staticAbilities.isEmpty &&
   exp.activatedAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.additionalCosts.isEmpty &&
   exp.alternativeCosts.isEmpty &&
   exp.spellInstructions.isEmpty) &&
  -- Exact TokenSpec.forMirrodinRebel characteristics (2/2 red Rebel creature token)
  (match TokenSpec.forMirrodinRebel with
   | .custom s =>
     s.name?.isNone &&
     s.supertypes.isEmpty &&
     s.types == #[.creature] &&
     s.subtypes == #[.rebel] &&
     s.colors == ColorSet.singleton .red &&
     s.power? == some (.const 2) &&
     s.toughness? == some (.const 2) &&
     s.keywords.isEmpty &&
     s.abilities.isEmpty
   | _ => false) &&
  -- Strict negative parse guards: missing `!`, parameterized, or malformed strings must NOT parse
  SimpleKeyword.ofName? "For Mirrodin" == none &&
  Parser.parseKeywordAbility "For Mirrodin" == none &&
  Parser.parseKeywordAbility "for mirrodin" == none &&
  Parser.parseKeywordAbility "for Mirrodin! 1" == none &&
  Parser.parseKeywordAbility "for Mirrodin! {1}" == none &&
  Parser.parseKeywordAbility "mirrodin!" == none &&
  fmIsErr (parseOracleCard "Bad Missing Bang Test\n{2}\nArtifact — Equipment\nFor Mirrodin") &&
  fmIsErr (parseOracleCard "Bad Param Mirrodin Test\n{2}\nArtifact — Equipment\nFor Mirrodin! 2") &&
  -- Static grant without trailing period after `!` parses identically to canonical `!.` form
  (match parseOracleCard "Mirran Armory Test\n{2}{W}\nEnchantment\nEquipment you control have for Mirrodin!" with
   | .ok c => c == fmStaticEquipmentGrant
   | .error _ => false)

-- 1b. Canonical `ToOracle` structural `BEq CardDef` round-trips across all Oracle forms
#guard
  fmHexgoldHalberd.hasSimpleKeyword (.mechanic .forMirrodin) &&
  fmDragonwingGlider.hasSimpleKeyword (.mechanic .forMirrodin) &&
  fmBarbedBatterfist.hasSimpleKeyword (.mechanic .forMirrodin) &&
  fmInlineFlash.hasSimpleKeyword .flash &&
  fmInlineFlash.hasSimpleKeyword (.mechanic .forMirrodin) &&
  KeywordAbility.countSimple fmDoublePrinted.keywords (.mechanic .forMirrodin) == 2 &&
  KeywordAbility.countSimple fmDoubleInline.keywords (.mechanic .forMirrodin) == 2 &&
  fmRoundtripOk fmHexgoldHalberd &&
  fmRoundtripOk fmDragonwingGlider &&
  fmRoundtripOk fmBarbedBatterfist &&
  fmRoundtripOk fmPlainMirrodinEquipment &&
  fmRoundtripOk fmPowerOnlyEquipment &&
  fmRoundtripOk fmInlineFlash &&
  fmRoundtripOk fmDoublePrinted &&
  fmRoundtripOk fmDoubleInline &&
  fmRoundtripOk fmNonEquipmentArtifact &&
  fmRoundtripOk fmNonEquipmentCreature &&
  fmRoundtripOk fmStaticEquipmentGrant &&
  fmRoundtripOk fmStaticArtifactGrant &&
  fmRoundtripOk fmTempGrantSpell &&
  fmRoundtripOk fmEquipGrant &&
  fmRoundtripOk fmAuraGrant &&
  fmRoundtripOk fmTokenWithForMirrodin &&
  fmRoundtripOk fmCopyModWithForMirrodin &&
  fmRoundtripOk fmEmblemSpell &&
  fmRoundtripOk fmMaxSpeedEquip &&
  fmRoundtripOk fmSolvedCase &&
  fmRoundtripOk fmInfinityEquip &&
  fmRoundtripOk fmBackupCreature &&
  fmRoundtripOk fmPredBuff &&
  fmRoundtripOk fmPredDepIndestructible &&
  fmRoundtripOk fmWithoutCantBlock &&
  fmRoundtripOk fmLoseForMirrodinSpell &&
  fmRoundtripOk fmStaticLoseForMirrodin &&
  fmRoundtripOk fmCantHaveForMirrodin &&
  fmIsOk (parseOracleCard fmHexgoldHalberd.renderFullOracle)

/-! ### 2. CR 702.163a Core ETB Semantics, Token Characteristics, Re-Equip & SBA/Protection -/

-- 2a. Casting Hexgold Halberd: enters unattached with For Mirrodin! on the stack (priority window),
-- resolves to create a 2/2 red Rebel creature token and immediately attach Hexgold Halberd
-- (granting first strike & trample during your turn); re-equipping later leaves the 2/2 red Rebel alive!
#guard
  let g0 := addToHand (addPermanent (fmEveryColor fmMain ⟨0⟩ 10) fmVanillaBear ⟨0⟩ ⟨0⟩) fmHexgoldHalberd ⟨0⟩
  let halbCardId := (handCardNamed g0 ⟨0⟩ "Hexgold Halberd Test").id
  let bearId := (namedPermanent g0 "Mirran Bear Test").id
  let gStack := fmCastToEtbStack g0 ⟨0⟩ halbCardId
  let halbPerm := namedPermanent gStack "Hexgold Halberd Test"
  let beforeResOk :=
    gStack.stack.size == 1 &&
    (fmRebelTokensOf gStack ⟨0⟩).isEmpty &&
    halbPerm.attachedTo.isNone
  let gDone := Idle.settle gStack 20
  let rebels := fmRebelTokensOf gDone ⟨0⟩
  let halbAfter := namedPermanent gDone "Hexgold Halberd Test"
  let afterResOk :=
    match rebels[0]? with
    | some rebel =>
      rebels.size == 1 &&
      rebel.printed.isToken &&
      rebel.name == "Rebel" &&
      gDone.types rebel == #[.creature] &&
      gDone.hasSubtype rebel .rebel &&
      gDone.colors rebel == ColorSet.singleton .red &&
      gDone.objectManaValue rebel == 0 &&
      !rebel.status.tapped &&
      rebel.status.summoningSick &&
      gDone.power rebel == 2 &&
      gDone.toughness rebel == 2 &&
      gDone.hasFirstStrike rebel &&
      gDone.hasTrample rebel &&
      !gDone.canAttack rebel &&
      halbAfter.attachedTo == some rebel.id
    | none => false
  -- Re-equip Hexgold Halberd to Mirran Bear -> Rebel remains alive as a 2/2 red Rebel without first strike/trample!
  let gReEquip := Idle.settle
    (mustApply (mustApply (mustApply gDone ⟨0⟩ (.activate halbAfter.id 0)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 20
  let reEquipOk :=
    match (fmRebelTokensOf gReEquip ⟨0⟩)[0]? with
    | some rebel =>
      let halbMoved := namedPermanent gReEquip "Hexgold Halberd Test"
      let bear := namedPermanent gReEquip "Mirran Bear Test"
      halbMoved.attachedTo == some bearId &&
      gReEquip.hasFirstStrike bear &&
      gReEquip.hasTrample bear &&
      gReEquip.power rebel == 2 &&
      gReEquip.toughness rebel == 2 &&
      gReEquip.colors rebel == ColorSet.singleton .red &&
      !gReEquip.hasFirstStrike rebel &&
      !gReEquip.hasTrample rebel
    | none => false
  beforeResOk && afterResOk && reEquipOk

-- 2b. Dragonwing Glider (direct put-onto-battlefield entry without casting, CR 603.6a: +2/+2,
-- flying, and haste -> 4/4 flying red Rebel can attack immediately!), and Barbed Batterfist
-- (+1/-1 -> 3/1 red Rebel).
#guard
  let (gGliderStack, gliderId) := fmPutToBattlefieldEtbStack fmMain fmDragonwingGlider ⟨0⟩
  let gGliderDone := Idle.settle gGliderStack 20
  let gliderOk :=
    gGliderStack.stack.size == 1 &&
    match (fmRebelTokensOf gGliderDone ⟨0⟩)[0]? with
    | some rebel =>
      (gGliderDone.object! gliderId).attachedTo == some rebel.id &&
      gGliderDone.power rebel == 4 &&
      gGliderDone.toughness rebel == 4 &&
      gGliderDone.colors rebel == ColorSet.singleton .red &&
      gGliderDone.hasFlying rebel &&
      gGliderDone.hasHaste rebel &&
      gGliderDone.canAttack rebel
    | none => false
  let (gFistStack, fistId) := fmPutToBattlefieldEtbStack fmMain fmBarbedBatterfist ⟨0⟩
  let gFistDone := Idle.settle gFistStack 20
  let batterfistOk :=
    gFistStack.stack.size == 1 &&
    match (fmRebelTokensOf gFistDone ⟨0⟩)[0]? with
    | some rebel =>
      (gFistDone.object! fistId).attachedTo == some rebel.id &&
      gFistDone.power rebel == 3 &&
      gFistDone.toughness rebel == 1 &&
      gFistDone.colors rebel == ColorSet.singleton .red
    | none => false
  gliderOk && batterfistOk

-- 2c. CR 704.3 mid-resolution SBA safety under static -2/-2:
-- (i) Mirran Blade (+2/+2) attaches BEFORE SBAs check -> 2/2 - 2/2 + 2/2 = 2/2 red Rebel SURVIVES!
-- (ii) Mirran Pike (+1/+0) leaves Rebel at 1/0 when SBAs run -> Rebel dies to CR 704.5f!
#guard
  let gMiasma := addPermanent fmMain fmMinusTwoMiasma ⟨1⟩ ⟨1⟩
  let (gSurvStack, survEqId) := fmPutToBattlefieldEtbStack gMiasma fmPlainMirrodinEquipment ⟨0⟩
  let gSurvDone := Idle.settle gSurvStack 20
  let survivesWithBuffOk :=
    match (fmRebelTokensOf gSurvDone ⟨0⟩)[0]? with
    | some rebel =>
      (gSurvDone.object! survEqId).attachedTo == some rebel.id &&
      gSurvDone.power rebel == 2 &&
      gSurvDone.toughness rebel == 2
    | none => false
  let (gDieStack, dieEqId) := fmPutToBattlefieldEtbStack gMiasma fmPowerOnlyEquipment ⟨0⟩
  let gDieDone := Idle.settle gDieStack 20
  let diesWithoutToughnessOk :=
    (fmRebelTokensOf gDieDone ⟨0⟩).isEmpty &&
    (gDieDone.object! dieEqId).attachedTo.isNone
  survivesWithBuffOk && diesWithoutToughnessOk

-- 2d. Non-targeting (CR 115.10a) bypasses Shroud & Hexproof, whereas Protection from artifacts
-- (matching the Rebel's red color!) or Protection from red (against a red Equipment like Hexgold
-- Halberd) blocks attachment (CR 702.16d / 701.3b) while still creating the 2/2 red Rebel token!
#guard
  -- Shroud does NOT block For Mirrodin! attachment
  let gShr0 := addPermanent fmMain fmShroudEnchantment ⟨0⟩ ⟨0⟩
  let (gShrStack, shrEqId) := fmPutToBattlefieldEtbStack gShr0 fmPlainMirrodinEquipment ⟨0⟩
  let gShrDone := Idle.settle gShrStack 20
  let shroudOk :=
    match (fmRebelTokensOf gShrDone ⟨0⟩)[0]? with
    | some rebel => gShrDone.hasShroud rebel && (gShrDone.object! shrEqId).attachedTo == some rebel.id
    | none => false
  -- Hexproof does NOT block For Mirrodin! attachment
  let gHex0 := addPermanent fmMain fmHexproofEnchantment ⟨0⟩ ⟨0⟩
  let (gHexStack, hexEqId) := fmPutToBattlefieldEtbStack gHex0 fmPlainMirrodinEquipment ⟨0⟩
  let gHexDone := Idle.settle gHexStack 20
  let hexproofOk :=
    match (fmRebelTokensOf gHexDone ⟨0⟩)[0]? with
    | some rebel => gHexDone.hasHexproof rebel && (gHexDone.object! hexEqId).attachedTo == some rebel.id
    | none => false
  -- Red creatures have protection from artifacts -> blocks attachment to the RED Rebel token!
  let gProtArt0 := addPermanent fmMain fmRedProtArtifacts ⟨0⟩ ⟨0⟩
  let (gProtArtStack, protArtEqId) := fmPutToBattlefieldEtbStack gProtArt0 fmPlainMirrodinEquipment ⟨0⟩
  let gProtArtDone := Idle.settle gProtArtStack 20
  let protArtOk :=
    match (fmRebelTokensOf gProtArtDone ⟨0⟩)[0]? with
    | some rebel =>
      (fmRebelTokensOf gProtArtDone ⟨0⟩).size == 1 &&
      gProtArtDone.colors rebel == ColorSet.singleton .red &&
      (gProtArtDone.object! protArtEqId).attachedTo.isNone &&
      gProtArtDone.power rebel == 2 &&
      gProtArtDone.toughness rebel == 2
    | none => false
  -- Rebel creatures have protection from red -> blocks red Hexgold Halberd from attaching,
  -- while colorless Mirran Blade STILL attaches!
  let gProtRed0 := addPermanent fmMain fmRebelProtRed ⟨0⟩ ⟨0⟩
  let (gProtRedStack, protRedEqId) := fmPutToBattlefieldEtbStack gProtRed0 fmHexgoldHalberd ⟨0⟩
  let gProtRedDone := Idle.settle gProtRedStack 20
  let protRedBlocksRedEqOk :=
    match (fmRebelTokensOf gProtRedDone ⟨0⟩)[0]? with
    | some rebel =>
      (fmRebelTokensOf gProtRedDone ⟨0⟩).size == 1 &&
      (gProtRedDone.object! protRedEqId).attachedTo.isNone &&
      !gProtRedDone.hasFirstStrike rebel
    | none => false
  let (gProtColorlessStack, protColorlessEqId) := fmPutToBattlefieldEtbStack gProtRed0 fmPlainMirrodinEquipment ⟨0⟩
  let gProtColorlessDone := Idle.settle gProtColorlessStack 20
  let protRedAllowsColorlessEqOk :=
    match (fmRebelTokensOf gProtColorlessDone ⟨0⟩)[0]? with
    | some rebel =>
      (gProtColorlessDone.object! protColorlessEqId).attachedTo == some rebel.id
    | none => false
  shroudOk && hexproofOk && protArtOk && protRedBlocksRedEqOk && protRedAllowsColorlessEqOk

-- 2e. Non-battlefield guards: countered Equipment spell, discarded Equipment, and milled Equipment
-- never enter the battlefield and never trigger For Mirrodin! (CR 603.6a).
#guard
  -- Countered spell on the stack
  let gCnt0 := addToHand (addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmPlainMirrodinEquipment ⟨0⟩) fmCounterspell ⟨1⟩
  let eqCardId := (handCardNamed gCnt0 ⟨0⟩ "Mirran Blade Test").id
  let csCardId := (handCardNamed gCnt0 ⟨1⟩ "Counterspell Mirran Test").id
  let gCast := mustApply (mustApply gCnt0 ⟨0⟩ (.cast eqCardId)) ⟨0⟩ .pay
  let gPass0 := mustApply gCast ⟨0⟩ .pass
  let eqStackId := gPass0.stack.back!.objectId
  let gCountered := Idle.settle (mustApply (proposeTargeted gPass0 ⟨1⟩ csCardId (.card eqStackId)) ⟨1⟩ .pay) 20
  let counteredNoTrig :=
    (fmRebelTokensOf gCountered ⟨0⟩).isEmpty &&
    gCountered.battlefield.all (fun o => gCountered.name o != "Mirran Blade Test")
  -- Discarded from hand
  let gDisc0 := addToHand fmMain fmPlainMirrodinEquipment ⟨0⟩
  let discCardId := (handCardNamed gDisc0 ⟨0⟩ "Mirran Blade Test").id
  let gDisc := Idle.settle (gDisc0.applyAbilityEffect ⟨0⟩ { body := .moveZone (.inZones .yourHand (.sameAs .this)) .graveyard .discard {} } #[] (some discCardId)) 20
  let discardNoTrig := (fmRebelTokensOf gDisc ⟨0⟩).isEmpty
  -- Milled from library
  let gMill0 := addToLibraryTop fmMain fmPlainMirrodinEquipment ⟨0⟩
  let gMill := Idle.settle (gMill0.applyAbilityEffect ⟨0⟩ { body := .moveZone (.topOfLibrary .you (.const 1)) .graveyard .mill {} } #[] none) 20
  let millNoTrig := (fmRebelTokensOf gMill ⟨0⟩).isEmpty
  counteredNoTrig && discardNoTrig && millNoTrig

/-! ### 3. Mid-Stack Resolution & Non-Equipment / Zone-Change / Control-Change Edge Cases -/

-- 3a. Equipment destroyed, bounced, phased out, or loses all abilities while For Mirrodin! is on stack:
-- in every case the 2/2 red Rebel token IS STILL created (CR 113.7a / 609.3 / 702.26b);
-- attachment happens ONLY when the Equipment is still a phased-in noncreature Equipment on the battlefield!
#guard
  -- (i) Destroyed in response (Shatter) -> Rebel still created, Equipment in graveyard
  let gDes0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmShatter ⟨1⟩
  let (gDesStack, desEqId) := fmPutToBattlefieldEtbStack gDes0 fmPlainMirrodinEquipment ⟨0⟩
  let shatId := (handCardNamed gDesStack ⟨1⟩ "Shatter Mirran Test").id
  let gDesPass := mustApply gDesStack ⟨0⟩ .pass
  let gDesDone := Idle.settle (mustApply (proposeTargeted gDesPass ⟨1⟩ shatId (.permanent desEqId)) ⟨1⟩ .pay) 20
  let destroyedOk :=
    (fmRebelTokensOf gDesDone ⟨0⟩).size == 1 &&
    (gDesDone.findObject? desEqId).isNone &&
    (gDesDone.player ⟨0⟩).graveyard.any (fun id => (gDesDone.object! id).name == "Mirran Blade Test")
  -- (ii) Bounced in response -> Rebel still created, Equipment in hand
  let gBnc0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmUnsummonArtifact ⟨1⟩
  let (gBncStack, bncEqId) := fmPutToBattlefieldEtbStack gBnc0 fmPlainMirrodinEquipment ⟨0⟩
  let bncSpellId := (handCardNamed gBncStack ⟨1⟩ "Bounce Mirran Gear Test").id
  let gBncPass := mustApply gBncStack ⟨0⟩ .pass
  let gBncDone := Idle.settle (mustApply (proposeTargeted gBncPass ⟨1⟩ bncSpellId (.permanent bncEqId)) ⟨1⟩ .pay) 20
  let bouncedOk :=
    (fmRebelTokensOf gBncDone ⟨0⟩).size == 1 &&
    (gBncDone.findObject? bncEqId).isNone &&
    (gBncDone.player ⟨0⟩).hand.any (fun id => (gBncDone.object! id).name == "Mirran Blade Test")
  -- (iii) Phased out in response (CR 702.26b) -> Rebel still created, Equipment stays phased out & unattached
  let gPh0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmPhaseOutArtifact ⟨1⟩
  let (gPhStack, phEqId) := fmPutToBattlefieldEtbStack gPh0 fmPlainMirrodinEquipment ⟨0⟩
  let phSpellId := (handCardNamed gPhStack ⟨1⟩ "Phase Mirran Gear Test").id
  let gPhPass := mustApply gPhStack ⟨0⟩ .pass
  let gPhDone := Idle.settle (mustApply (proposeTargeted gPhPass ⟨1⟩ phSpellId (.permanent phEqId)) ⟨1⟩ .pay) 20
  let phasedOutOk :=
    (fmRebelTokensOf gPhDone ⟨0⟩).size == 1 &&
    (gPhDone.object! phEqId).status.phasedOut &&
    (gPhDone.object! phEqId).attachedTo.isNone
  -- (iv) Equipment loses all abilities mid-stack (CR 113.7a) -> trigger still creates Rebel & attaches!
  let (gLoseStack, loseEqId) := fmPutToBattlefieldEtbStack fmMain fmPlainMirrodinEquipment ⟨0⟩
  let gLoseMid := gLoseStack.createEffect (.layered (.objects #[loseEqId]) (.abilities {} .all) .untilEndOfTurn)
  let gLoseDone := Idle.settle gLoseMid 20
  let loseAbMidStackOk :=
    match (fmRebelTokensOf gLoseDone ⟨0⟩)[0]? with
    | some rebel => (gLoseDone.object! loseEqId).attachedTo == some rebel.id
    | none => false
  destroyedOk && bouncedOk && phasedOutOk && loseAbMidStackOk

-- 3b. CR 400.7 blinked Equipment, CR 301.5d stolen Equipment, CR 301.5c animated Equipment,
-- and CR 700.7 non-Equipment permanents with For Mirrodin!
#guard
  -- (i) Blinked in response (CR 400.7): returning Equipment has a new ObjectId and triggers a new
  -- For Mirrodin! (which resolves first, creating Rebel #1 and attaching the new Equipment to Rebel #1);
  -- then the ORIGINAL trigger resolves, creating Rebel #2, and does NOT move the new Equipment off Rebel #1!
  let gBlk0 := addToHand (fmEveryColor fmMain ⟨0⟩ 6) fmBlinkArtifact ⟨0⟩
  let (gBlkStack, oldEqId) := fmPutToBattlefieldEtbStack gBlk0 fmPlainMirrodinEquipment ⟨0⟩
  let blkSpellId := (handCardNamed gBlkStack ⟨0⟩ "Blink Mirran Gear Test").id
  let gBlkCast := mustApply (proposeTargeted gBlkStack ⟨0⟩ blkSpellId (.permanent oldEqId)) ⟨0⟩ .pay
  let gBlkDone := Idle.settle gBlkCast 30
  let newEq := namedPermanent gBlkDone "Mirran Blade Test"
  let blkRebels := fmRebelTokensOf gBlkDone ⟨0⟩
  let blinkedOk :=
    newEq.id != oldEqId &&
    blkRebels.size == 2 &&
    newEq.attachedTo == some blkRebels[0]!.id
  -- (ii) Opponent steals the Equipment while For Mirrodin! is on the stack (CR 301.5d / 701.3a):
  -- Trigger controller (P0) still creates the 2/2 red Rebel under P0's control, and the Equipment
  -- (now controlled by P1) STILL attaches to P0's Rebel while remaining controlled by P1!
  let gStl0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmStealArtifact ⟨1⟩
  let (gStlStack, stlEqId) := fmPutToBattlefieldEtbStack gStl0 fmPlainMirrodinEquipment ⟨0⟩
  let stlSpellId := (handCardNamed gStlStack ⟨1⟩ "Steal Mirran Gear Test").id
  let gStlPass := mustApply gStlStack ⟨0⟩ .pass
  let gStlDone := Idle.settle (mustApply (proposeTargeted gStlPass ⟨1⟩ stlSpellId (.permanent stlEqId)) ⟨1⟩ .pay) 20
  let stolenOk :=
    match (fmRebelTokensOf gStlDone ⟨0⟩)[0]? with
    | some rebel =>
      let eq := gStlDone.object! stlEqId
      (fmRebelTokensOf gStlDone ⟨1⟩).isEmpty &&
      gStlDone.controlledBy eq ⟨1⟩ &&
      gStlDone.controlledBy rebel ⟨0⟩ &&
      eq.attachedTo == some rebel.id &&
      gStlDone.power rebel == 4 &&
      gStlDone.toughness rebel == 4
    | none => false
  -- (iii) Animated into a creature mid-stack (CR 301.5c / 701.3b): Rebel still created,
  -- creature-Equipment CANNOT attach and stays unattached!
  let gAni0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmAnimateArtifact ⟨1⟩
  let (gAniStack, aniEqId) := fmPutToBattlefieldEtbStack gAni0 fmPlainMirrodinEquipment ⟨0⟩
  let aniSpellId := (handCardNamed gAniStack ⟨1⟩ "Animate Mirran Gear Test").id
  let gAniPass := mustApply gAniStack ⟨0⟩ .pass
  let gAniDone := Idle.settle (mustApply (proposeTargeted gAniPass ⟨1⟩ aniSpellId (.permanent aniEqId)) ⟨1⟩ .pay) 20
  let animatedNoAttachOk :=
    (fmRebelTokensOf gAniDone ⟨0⟩).size == 1 &&
    gAniDone.isCreature (gAniDone.object! aniEqId) &&
    (gAniDone.object! aniEqId).attachedTo.isNone
  -- (iv) Non-Equipment artifact & creature with For Mirrodin! (CR 700.7 / 701.3b):
  -- both still trigger on ETB and create the 2/2 red Rebel token, without attaching!
  let (gNonEqArtStack, nonEqArtId) := fmPutToBattlefieldEtbStack fmMain fmNonEquipmentArtifact ⟨0⟩
  let gNonEqArtDone := Idle.settle gNonEqArtStack 20
  let (gNonEqCrStack, nonEqCrId) := fmPutToBattlefieldEtbStack fmMain fmNonEquipmentCreature ⟨0⟩
  let gNonEqCrDone := Idle.settle gNonEqCrStack 20
  let nonEquipmentOk :=
    gNonEqArtStack.stack.size == 1 &&
    (fmRebelTokensOf gNonEqArtDone ⟨0⟩).size == 1 &&
    (gNonEqArtDone.object! nonEqArtId).attachedTo.isNone &&
    gNonEqCrStack.stack.size == 1 &&
    (fmRebelTokensOf gNonEqCrDone ⟨0⟩).size == 1 &&
    (gNonEqCrDone.object! nonEqCrId).attachedTo.isNone
  -- (v) Equipment loses Equipment subtype mid-stack (CR 301.5c / 701.3b): Rebel created, stays unattached!
  let (gNoSubStack, noSubEqId) := fmPutToBattlefieldEtbStack fmMain fmPlainMirrodinEquipment ⟨0⟩
  let gNoSubMid := gNoSubStack.createEffect
    (.layered (.objects #[noSubEqId]) (.types .add #[] #[] #[] (removeSubtypes := #[.equipment])) .untilEndOfTurn)
  let gNoSubDone := Idle.settle gNoSubMid 20
  let lostSubtypeOk :=
    (fmRebelTokensOf gNoSubDone ⟨0⟩).size == 1 &&
    !gNoSubDone.isEquipment (gNoSubDone.object! noSubEqId) &&
    (gNoSubDone.object! noSubEqId).attachedTo.isNone
  blinkedOk && stolenOk && animatedNoAttachOk && nonEquipmentOk && lostSubtypeOk

/-! ### 4. CR 113.2c Cumulative Multiple Instances & *Stifle* -/

#guard
  -- (i) Printed duplicate `For Mirrodin!` + `For Mirrodin!` -> 2 triggers, 2 Rebel tokens created in sequence;
  -- first trigger attaches to Rebel #1, second trigger moves the Equipment onto Rebel #2 while Rebel #1 remains!
  let gDup0 := addPermanent fmMain fmRebelWatcher ⟨0⟩ ⟨0⟩
  let lifeBefore := (gDup0.player ⟨0⟩).life
  let (gDupStack, dupEqId) := fmPutToBattlefieldEtbStack gDup0 fmDoublePrinted ⟨0⟩
  let gDupDone := Idle.settle gDupStack 30
  let dupRebels := fmRebelTokensOf gDupDone ⟨0⟩
  let dupPrintedOk :=
    gDupStack.stack.size == 2 &&
    dupRebels.size == 2 &&
    (gDupDone.object! dupEqId).attachedTo == some dupRebels[1]!.id &&
    gDupDone.power dupRebels[0]! == 2 &&
    gDupDone.power dupRebels[1]! == 3 &&
    (gDupDone.player ⟨0⟩).life == lifeBefore + 2
  -- (ii) Printed For Mirrodin! + static `Equipment you control have for Mirrodin!.` -> 2 triggers -> 2 Rebels!
  let gStat0 := addPermanent fmMain fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gStatStack, statEqId) := fmPutToBattlefieldEtbStack gStat0 fmPlainMirrodinEquipment ⟨0⟩
  let gStatDone := Idle.settle gStatStack 30
  let printedPlusStaticOk :=
    gStatStack.stack.size == 2 &&
    (fmRebelTokensOf gStatDone ⟨0⟩).size == 2 &&
    (gStatDone.object! statEqId).attachedTo == some (fmRebelTokensOf gStatDone ⟨0⟩)[1]!.id
  -- (iii) Two static `Equipment you control have for Mirrodin!.` on plain Equipment -> 2 triggers -> 2 Rebels!
  let gTwoStat0 := addPermanent (addPermanent fmMain fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩) fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gTwoStatStack, _) := fmPutToBattlefieldEtbStack gTwoStat0 fmPlainEquipment ⟨0⟩
  let gTwoStatDone := Idle.settle gTwoStatStack 30
  let twoStaticsOk :=
    gTwoStatStack.stack.size == 2 &&
    (fmRebelTokensOf gTwoStatDone ⟨0⟩).size == 2
  -- (iv) Stifle counters one of two For Mirrodin! triggers -> exactly 1 Rebel created & Equipment attached!
  let gStf0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmStifle ⟨1⟩
  let (gStfStack, stfEqId) := fmPutToBattlefieldEtbStack gStf0 fmDoublePrinted ⟨0⟩
  let topTrigId := gStfStack.stack.back!.objectId
  let stifleId := (handCardNamed gStfStack ⟨1⟩ "Stifle Mirran Test").id
  let gStfPass := mustApply gStfStack ⟨0⟩ .pass
  let gStfDone := Idle.settle (mustApply (proposeTargeted gStfPass ⟨1⟩ stifleId (.card topTrigId)) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    (fmRebelTokensOf gStfDone ⟨0⟩).size == 1 &&
    (gStfDone.object! stfEqId).attachedTo == some (fmRebelTokensOf gStfDone ⟨0⟩)[0]!.id
  -- (v) Coexistence with Living weapon (CR 702.92a + 702.163a / 603.3b):
  -- Equipment with both `Living weapon` and `For Mirrodin!` (+2/+2) triggers both on ETB;
  -- resolving `For Mirrodin!` first and `Living weapon` second keeps BOTH the 2/2 red Rebel
  -- (unequipped) and the 0/0 Germ (equipped as 2/2) alive, whereas resolving `Living weapon`
  -- first moves the Equipment onto the 2/2 Rebel and kills the 0/0 Germ via CR 704.5f!
  let fmPlusLiving : CardDef := fromOracle [
    "Mirran Batterkull Test", "{4}", "Artifact — Equipment",
    "Living weapon",
    "For Mirrodin!",
    "Equipped creature gets +2/+2.",
    "Equip {3}"
  ]
  let gLw0 := addToHand fmMain fmPlusLiving ⟨0⟩
  let lwCid := (handCardNamed gLw0 ⟨0⟩ "Mirran Batterkull Test").id
  let gLwEnter := (gLw0.applyAbilityEffect ⟨0⟩
    { body := .moveZone (.inZones .yourHand (.sameAs .this)) (.battlefield .controller) .put {} }
    #[] (some lwCid)).receivePriority ⟨0⟩
  let livingWeaponCoexistOk :=
    match gLwEnter.pending with
    | .chooseTriggerToStack p =>
      -- Stack index 0 (Living weapon) on bottom, index 1 (For Mirrodin!) on top ->
      -- For Mirrodin! resolves first (creates 2/2 Rebel), then Living weapon resolves second
      -- (creates 0/0 Germ and attaches +2/+2 Equipment to it) -> BOTH survive!
      let gBothSurvive := Idle.settle (mustApply gLwEnter p (.stackTriggers #[0, 1])) 30
      -- Stack index 1 (For Mirrodin!) on bottom, index 0 (Living weapon) on top ->
      -- Living weapon resolves first (0/0 Germ gets +2/+2), then For Mirrodin! resolves second
      -- (creates 2/2 Rebel and moves Equipment to Rebel) -> 0/0 Germ dies to CR 704.5f!
      let gGermDies := Idle.settle (mustApply gLwEnter p (.stackTriggers #[1, 0])) 30
      let germsOf (g : Game) := g.battlefield.filter fun o => o.printed.isToken && g.hasSubtype o .germ
      let eqA := namedPermanent gBothSurvive "Mirran Batterkull Test"
      let eqB := namedPermanent gGermDies "Mirran Batterkull Test"
      fmRoundtripOk fmPlusLiving &&
      (fmRebelTokensOf gBothSurvive ⟨0⟩).size == 1 &&
      (germsOf gBothSurvive).size == 1 &&
      eqA.attachedTo == some (germsOf gBothSurvive)[0]!.id &&
      (fmRebelTokensOf gGermDies ⟨0⟩).size == 1 &&
      (germsOf gGermDies).isEmpty &&
      eqB.attachedTo == some (fmRebelTokensOf gGermDies ⟨0⟩)[0]!.id
    | _ => false
  dupPrintedOk && printedPlusStaticOk && twoStaticsOk && stifleOneOk && livingWeaponCoexistOk

/-! ### 5. CR 616.1 Token-Creation Replacements & CR 301.5c / 701.3a–b Legal-Host Filtering -/

-- 5a. Token doubler (Anointed Procession) creates 2 Rebels and prompts interactive choice
-- (`Pending.resolutionChoice` / `.chooseObjects`) to choose which Rebel to attach to; both choices
-- work cleanly! Also verify CR 301.5c: when the opponent steals the Equipment mid-stack while P0
-- controls the doubler, P0 creates 2 Rebels and the Equipment's controller (P1) chooses which Rebel
-- the Equipment attaches to!
#guard
  let gDbl0 := addPermanent fmMain fmTokenDoubler ⟨0⟩ ⟨0⟩
  let (gDblStack, dblEqId) := fmPutToBattlefieldEtbStack gDbl0 fmPlainMirrodinEquipment ⟨0⟩
  let gDblPaused := mustApply (mustApply gDblStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let normalDoublerOk :=
    match gDblPaused.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      let rebels := fmRebelTokensOf gDblPaused ⟨0⟩
      p == ⟨0⟩ &&
      rebels.size == 2 &&
      spec.candidates.size == 2 &&
      spec.candidates.contains rebels[0]!.id &&
      spec.candidates.contains rebels[1]!.id &&
      -- Pick Rebel #1 (index 0)
      (let gPick0 := Idle.settle (mustApply gDblPaused ⟨0⟩ (.choosePermanents #[rebels[0]!.id])) 20
       (gPick0.object! dblEqId).attachedTo == some rebels[0]!.id &&
       gPick0.power rebels[0]! == 4 && gPick0.power rebels[1]! == 2) &&
      -- Pick Rebel #2 (index 1)
      (let gPick1 := Idle.settle (mustApply gDblPaused ⟨0⟩ (.choosePermanents #[rebels[1]!.id])) 20
       (gPick1.object! dblEqId).attachedTo == some rebels[1]!.id &&
       gPick1.power rebels[0]! == 2 && gPick1.power rebels[1]! == 4)
    | _ => false
  -- CR 301.5c: P1 steals the Equipment mid-stack while P0 controls the token doubler ->
  -- P0 creates 2 Rebels, and P1 (Equipment's controller!) receives the attach choice!
  let gStlDbl0 := addToHand (addPermanent (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmTokenDoubler ⟨0⟩ ⟨0⟩) fmStealArtifact ⟨1⟩
  let (gStlDblStack, stlDblEqId) := fmPutToBattlefieldEtbStack gStlDbl0 fmPlainMirrodinEquipment ⟨0⟩
  let stlSpId := (handCardNamed gStlDblStack ⟨1⟩ "Steal Mirran Gear Test").id
  let gStlDblPass := mustApply gStlDblStack ⟨0⟩ .pass
  let gStlDblCast := mustApply (proposeTargeted gStlDblPass ⟨1⟩ stlSpId (.permanent stlDblEqId)) ⟨1⟩ .pay
  let gStlDblResSteal := mustApply (mustApply gStlDblCast ⟨1⟩ .pass) ⟨0⟩ .pass
  let gStlDblPaused := mustApply (mustApply gStlDblResSteal ⟨0⟩ .pass) ⟨1⟩ .pass
  let stolenDoublerControllerChoosesOk :=
    match gStlDblPaused.pending with
    | .resolutionChoice chooser (.chooseObjects spec) =>
      let rebels := fmRebelTokensOf gStlDblPaused ⟨0⟩
      chooser == ⟨1⟩ &&
      rebels.size == 2 &&
      spec.candidates.size == 2 &&
      (let gFin := Idle.settle (mustApply gStlDblPaused ⟨1⟩ (.choosePermanents #[rebels[1]!.id])) 20
       gFin.controlledBy (gFin.object! stlDblEqId) ⟨1⟩ &&
       (gFin.object! stlDblEqId).attachedTo == some rebels[1]!.id &&
       gFin.power rebels[0]! == 2 &&
       gFin.power rebels[1]! == 4)
    | _ => false
  normalDoublerOk && stolenDoublerControllerChoosesOk

-- 5b. Extra noncreature Food token replacement creates 1 Rebel + 1 Food; legal-host filtering
-- excludes the noncreature Food (CR 301.5c / 701.3b) so the Equipment attaches directly to the
-- Rebel with ZERO spurious choice prompt!
-- Also verify: doubler + animated creature-Equipment and doubler + protection-from-artifacts
-- produce ZERO spurious choice prompt when no created token is a legal attachment host!
#guard
  -- (i) Extra Food + For Mirrodin! -> 1 Rebel + 1 Food, NO prompt, directly attached to Rebel!
  let gFd0 := addPermanent fmMain fmExtraFoodRepl ⟨0⟩ ⟨0⟩
  let (gFdStack, fdEqId) := fmPutToBattlefieldEtbStack gFd0 fmPlainMirrodinEquipment ⟨0⟩
  let gFdAfterPass := mustApply (mustApply gFdStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let extraFoodNoPromptOk :=
    gFdAfterPass.pending == .none &&
    (fmRebelTokensOf gFdAfterPass ⟨0⟩).size == 1 &&
    (fmFoodTokensOf gFdAfterPass ⟨0⟩).size == 1 &&
    (gFdAfterPass.object! fdEqId).attachedTo == some (fmRebelTokensOf gFdAfterPass ⟨0⟩)[0]!.id
  -- (ii) Token doubler + animated Equipment -> 2 Rebels, NO prompt, Equipment unattached!
  let gAniDbl0 := addToHand (addPermanent (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmTokenDoubler ⟨0⟩ ⟨0⟩) fmAnimateArtifact ⟨1⟩
  let (gAniDblStack, aniDblEqId) := fmPutToBattlefieldEtbStack gAniDbl0 fmPlainMirrodinEquipment ⟨0⟩
  let aniSpId := (handCardNamed gAniDblStack ⟨1⟩ "Animate Mirran Gear Test").id
  let gAniDblPass := mustApply gAniDblStack ⟨0⟩ .pass
  let gAniDblCast := mustApply (proposeTargeted gAniDblPass ⟨1⟩ aniSpId (.permanent aniDblEqId)) ⟨1⟩ .pay
  let gAniDblResAni := mustApply (mustApply gAniDblCast ⟨1⟩ .pass) ⟨0⟩ .pass
  let gAniDblResFm := mustApply (mustApply gAniDblResAni ⟨0⟩ .pass) ⟨1⟩ .pass
  let animatedDoublerNoPromptOk :=
    gAniDblResFm.pending == .none &&
    (fmRebelTokensOf gAniDblResFm ⟨0⟩).size == 2 &&
    (gAniDblResFm.object! aniDblEqId).attachedTo.isNone
  -- (iii) Token doubler + red-creature protection from artifacts -> 2 Rebels, NO prompt, Equipment unattached!
  let gProtDbl0 := addPermanent (addPermanent fmMain fmTokenDoubler ⟨0⟩ ⟨0⟩) fmRedProtArtifacts ⟨0⟩ ⟨0⟩
  let (gProtDblStack, protDblEqId) := fmPutToBattlefieldEtbStack gProtDbl0 fmPlainMirrodinEquipment ⟨0⟩
  let gProtDblRes := mustApply (mustApply gProtDblStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let protDoublerNoPromptOk :=
    gProtDblRes.pending == .none &&
    (fmRebelTokensOf gProtDblRes ⟨0⟩).size == 2 &&
    (gProtDblRes.object! protDblEqId).attachedTo.isNone
  extraFoodNoPromptOk && animatedDoublerNoPromptOk && protDoublerNoPromptOk

-- 5c. Token-type replacement (Divine Visitation -> 4/4 Angel gets equipped; Gilded Mirror ->
-- noncreature Treasure is created and stays unequipped), plus non-commuting CR 616.1 doubler +
-- extra Food replacement pausing for ordering and then offering ONLY the 2 legal Rebels (not Foods)!
#guard
  -- (i) Divine Visitation-style replacement -> 4/4 white Angel token created and equipped (+2/+2 -> 6/6)!
  let gAng0 := addPermanent fmMain fmAngelRepl ⟨0⟩ ⟨0⟩
  let (gAngStack, angEqId) := fmPutToBattlefieldEtbStack gAng0 fmPlainMirrodinEquipment ⟨0⟩
  let gAngDone := Idle.settle gAngStack 20
  let angelReplOk :=
    (fmRebelTokensOf gAngDone ⟨0⟩).isEmpty &&
    match (fmAngelTokensOf gAngDone ⟨0⟩)[0]? with
    | some ang =>
      (fmAngelTokensOf gAngDone ⟨0⟩).size == 1 &&
      (gAngDone.object! angEqId).attachedTo == some ang.id &&
      gAngDone.power ang == 6 &&
      gAngDone.toughness ang == 6
    | none => false
  -- (ii) All tokens become Treasure (noncreature) -> Treasure created, Equipment stays unattached!
  let gTr0 := addPermanent fmMain fmAllToTreasureRepl ⟨0⟩ ⟨0⟩
  let (gTrStack, trEqId) := fmPutToBattlefieldEtbStack gTr0 fmPlainMirrodinEquipment ⟨0⟩
  let gTrDone := Idle.settle gTrStack 20
  let treasureReplOk :=
    (fmRebelTokensOf gTrDone ⟨0⟩).isEmpty &&
    (fmTreasureTokensOf gTrDone ⟨0⟩).size == 1 &&
    (gTrDone.object! trEqId).attachedTo.isNone
  -- (iii) Non-commuting Doubler + Extra Food:
  --   Extra Food first -> (1 Rebel + 1 Food) × 2 = 2 Rebels + 2 Foods, attach prompt lists ONLY the 2 Rebels!
  --   Doubler first -> (1 Rebel × 2) + 1 Food = 2 Rebels + 1 Food, attach prompt lists ONLY the 2 Rebels!
  let gNc0 := addPermanent (addPermanent fmMain fmTokenDoubler ⟨0⟩ ⟨0⟩) fmExtraFoodRepl ⟨0⟩ ⟨0⟩
  let (gNcStack, ncEqId) := fmPutToBattlefieldEtbStack gNc0 fmPlainMirrodinEquipment ⟨0⟩
  let gNcPaused := mustApply (mustApply gNcStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let nonCommutingOk :=
    match gNcPaused.pending with
    | .chooseReplacement p choices =>
      let dblId? := choices.find? (fun c : ReplacementId => c.kind == .tokenDoubling)
      let exId? := choices.find? (fun c : ReplacementId => c.kind == .foodAlsoCreatesTreasure)
      match exId?, dblId? with
      | some exId, some dbId =>
        let gExFirst := mustApply gNcPaused p (.chooseReplacement exId)
        let gDbFirst := mustApply gNcPaused p (.chooseReplacement dbId)
        let checkAttachChoice (gStep : Game) (expectedFoods : Nat) : Bool :=
          match gStep.pending with
          | .resolutionChoice _ (.chooseObjects spec) =>
            let rs := fmRebelTokensOf gStep ⟨0⟩
            let fs := fmFoodTokensOf gStep ⟨0⟩
            rs.size == 2 &&
            fs.size == expectedFoods &&
            spec.candidates.size == 2 &&
            spec.candidates.all (fun cid => rs.any (·.id == cid)) &&
            (let gFin := Idle.settle (mustApply gStep ⟨0⟩ (.choosePermanents #[rs[1]!.id])) 20
             (gFin.object! ncEqId).attachedTo == some rs[1]!.id)
          | _ => false
        checkAttachChoice gExFirst 2 && checkAttachChoice gDbFirst 1
      | _, _ => false
    | _ => false
  angelReplOk && treasureReplOk && nonCommutingOk

/-! ### 6. CR 613 Layers 1a, 3, and 6 & Face-Down Masking (CR 708.2a / 708.8) -/

-- 6a. Layer 1a copy (Sculpting Steel & token copy trigger For Mirrodin! on ETB) and Layer 3
-- text-change immunity (CR 612.2: changing BOTH color word `red → blue` AND creature type
-- `Rebel → Elf` still creates a 2/2 RED REBEL creature token!).
#guard
  -- (i) Sculpting Steel entering as a copy of Mirran Blade triggers For Mirrodin! and attaches to its Rebel!
  let gCp0 := addToHand (addPermanent (fmEveryColor fmMain ⟨0⟩ 6) fmPlainMirrodinEquipment ⟨0⟩ ⟨0⟩) fmSculptingSteel ⟨0⟩
  let origEqId := (namedPermanent gCp0 "Mirran Blade Test").id
  let steelCardId := (handCardNamed gCp0 ⟨0⟩ "Mirran Sculpting Steel Test").id
  let gCpCast := mustApply (mustApply gCp0 ⟨0⟩ (.cast steelCardId)) ⟨0⟩ .pay
  let gCpPrompt := mustApply (mustApply gCpCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpDone : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origEqId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 30
      | none => Idle.settle gCpPrompt 30
    | _ => Idle.settle gCpPrompt 30
  let copyEq? := gCpDone.battlefield.find? fun o => o.id != origEqId && gCpDone.name o == "Mirran Blade Test"
  let copyOk :=
    match copyEq?, (fmRebelTokensOf gCpDone ⟨0⟩)[0]? with
    | some cpEq, some rebel =>
      (fmRebelTokensOf gCpDone ⟨0⟩).size == 1 &&
      cpEq.attachedTo == some rebel.id &&
      gCpDone.colors rebel == ColorSet.singleton .red &&
      gCpDone.power rebel == 4 &&
      gCpDone.toughness rebel == 4
    | _, _ => false
  -- (ii) Token copy of a For Mirrodin! Equipment (CR 707.2) also triggers For Mirrodin! on ETB!
  let gTokCp0 := addPermanent fmMain fmPlainMirrodinEquipment ⟨0⟩ ⟨0⟩
  let tokSrcId := (namedPermanent gTokCp0 "Mirran Blade Test").id
  let gTokCp1 := gTokCp0.applyAbilityEffect ⟨0⟩
    { body := .create (.tokens .you (.const 1) (.copyOf (.inZones .battlefield (.sameAs .this)) #[]) {}) }
    #[] (some tokSrcId)
  let gTokCpDone := Idle.settle (fmStackWaitingTriggers (gTokCp1.receivePriority gTokCp1.activePlayer)) 30
  let tokCopyEq? := gTokCpDone.battlefield.find? fun o => o.id != tokSrcId && o.printed.isToken && gTokCpDone.name o == "Mirran Blade Test"
  let tokenCopyOk :=
    match tokCopyEq?, (fmRebelTokensOf gTokCpDone ⟨0⟩)[0]? with
    | some tEq, some rebel =>
      (fmRebelTokensOf gTokCpDone ⟨0⟩).size == 1 &&
      tEq.attachedTo == some rebel.id &&
      gTokCpDone.colors rebel == ColorSet.singleton .red &&
      gTokCpDone.power rebel == 4 &&
      gTokCpDone.toughness rebel == 4
    | _, _ => false
  -- (ii-b) Casting `Create a colorless Equipment artifact token with for Mirrodin!.` and
  -- `Create a token that's a copy of target artifact you control, except it has for Mirrodin!.`
  -- both create Equipment tokens that trigger For Mirrodin! and attach to their 2/2 red Rebel!
  let gForgeTok0 := addToHand (fmEveryColor fmMain ⟨0⟩ 6) fmTokenWithForMirrodin ⟨0⟩
  let forgeTokCid := (handCardNamed gForgeTok0 ⟨0⟩ "Forge Rebel Blade Test").id
  let gForgeTokDone := Idle.settle (mustApply (mustApply gForgeTok0 ⟨0⟩ (.cast forgeTokCid)) ⟨0⟩ .pay) 30
  let forgedEq? := gForgeTokDone.battlefield.find? fun o => o.printed.isToken && gForgeTokDone.isEquipment o
  let forgedTokenOk :=
    match forgedEq?, (fmRebelTokensOf gForgeTokDone ⟨0⟩)[0]? with
    | some fEq, some rebel =>
      (fmRebelTokensOf gForgeTokDone ⟨0⟩).size == 1 &&
      fEq.attachedTo == some rebel.id &&
      gForgeTokDone.colors rebel == ColorSet.singleton .red
    | _, _ => false
  let gCopyMod0 := addToHand (addPermanent (fmEveryColor fmMain ⟨0⟩ 6) fmPlainEquipment ⟨0⟩ ⟨0⟩) fmCopyModWithForMirrodin ⟨0⟩
  let plainEqId := (namedPermanent gCopyMod0 "Plain Mirran Sword Test").id
  let copyModCid := (handCardNamed gCopyMod0 ⟨0⟩ "Mirror Mirran Blade Test").id
  let gCopyModDone := Idle.settle (mustApply (proposeTargeted gCopyMod0 ⟨0⟩ copyModCid (.permanent plainEqId)) ⟨0⟩ .pay) 30
  let copyModEq? := gCopyModDone.battlefield.find? fun o => o.id != plainEqId && o.printed.isToken && gCopyModDone.isEquipment o
  let copyModOk :=
    match copyModEq?, (fmRebelTokensOf gCopyModDone ⟨0⟩)[0]? with
    | some cmEq, some rebel =>
      (fmRebelTokensOf gCopyModDone ⟨0⟩).size == 1 &&
      cmEq.attachedTo == some rebel.id &&
      gCopyModDone.power rebel == 3 &&
      gCopyModDone.toughness rebel == 3
    | _, _ => false
  -- (iii) Layer 3 Text-Change immunity (CR 612.1 / 612.2): replacing BOTH `red → blue` AND
  -- `Rebel → Elf` does NOT alter For Mirrodin!'s 2/2 red Rebel token!
  let (gTcStack, tcEqId) := fmPutToBattlefieldEtbStack fmMain fmPlainMirrodinEquipment ⟨0⟩
  let gTcMid1 := gTcStack.createEffect (.layered (.objects #[tcEqId]) (.text (.replaceColorWord .red .blue)) .untilEndOfTurn)
  let gTcMid2 := gTcMid1.createEffect (.layered (.objects #[tcEqId]) (.text (.replaceCreatureType .rebel .elf)) .untilEndOfTurn)
  let gTcDone := Idle.settle gTcMid2 20
  let textChangeOk :=
    match (fmRebelTokensOf gTcDone ⟨0⟩)[0]? with
    | some rebel =>
      gTcDone.colors rebel == ColorSet.singleton .red &&
      gTcDone.hasSubtype rebel .rebel &&
      !gTcDone.hasSubtype rebel .elf &&
      (gTcDone.object! tcEqId).attachedTo == some rebel.id
    | none => false
  copyOk && tokenCopyOk && forgedTokenOk && copyModOk && textChangeOk

-- 6b. Layer 6 grants: Emblem grant, Max speed (incl. CR 702.178b non-battlefield guard),
-- Solved Case granting For Mirrodin! to Equipment, ∞ (Infinity) harness, and Backup granting
-- the For Mirrodin! keyword!
#guard
  -- (i) Emblem granting `Equipment you control have for Mirrodin!.` triggers on plain Equipment ETB
  let emblemDef : CardDef := {
    name := "For Mirrodin! Emblem"
    types := #[]
    staticAbilities := fmStaticEquipmentGrant.staticAbilities
  }
  let gEmb0 := fmMain.createCommandObject ⟨0⟩ emblemDef
  let (gEmbStack, embEqId) := fmPutToBattlefieldEtbStack gEmb0 fmPlainEquipment ⟨0⟩
  let gEmbDone := Idle.settle gEmbStack 20
  let emblemOk :=
    gEmbStack.stack.size == 1 &&
    match (fmRebelTokensOf gEmbDone ⟨0⟩)[0]? with
    | some rebel => (gEmbDone.object! embEqId).attachedTo == some rebel.id
    | none => false
  -- (ii) `Max speed — For Mirrodin!`: does NOT trigger at speed 3, DOES trigger at speed 4,
  -- and does NOT grant For Mirrodin! while in hand (CR 702.178b)!
  let gSp3 := fmMain.record (GameEvent.speedSet fmMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gSp4 := fmMain.record (GameEvent.speedSet fmMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let (gMs3Stack, _) := fmPutToBattlefieldEtbStack gSp3 fmMaxSpeedEquip ⟨0⟩
  let (gMs4Stack, ms4EqId) := fmPutToBattlefieldEtbStack gSp4 fmMaxSpeedEquip ⟨0⟩
  let gMs4Done := Idle.settle gMs4Stack 20
  let gMsHand := addToHand gSp4 fmMaxSpeedEquip ⟨0⟩
  let msHandObj := handCardNamed gMsHand ⟨0⟩ "Speed Halberd Test"
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    gMs4Stack.stack.size == 1 &&
    match (fmRebelTokensOf gMs4Done ⟨0⟩)[0]? with
    | some rebel =>
      (gMs4Done.object! ms4EqId).attachedTo == some rebel.id &&
      !gMsHand.hasSimpleKeyword msHandObj (.mechanic .forMirrodin)
    | none => false
  -- (iii) `Solved — Equipment you control have for Mirrodin!.`: inactive before solved, active once solved!
  let gSol0 := addPermanent fmMain fmSolvedCase ⟨0⟩ ⟨0⟩
  let solCaseId := (namedPermanent gSol0 "Case of the Mirran Resistance Test").id
  let (gSolUnsolvedStack, _) := fmPutToBattlefieldEtbStack gSol0 fmPlainEquipment ⟨0⟩
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let (gSolSolvedStack, solEqId) := fmPutToBattlefieldEtbStack gSol1 fmPlainEquipment ⟨0⟩
  let gSolSolvedDone := Idle.settle gSolSolvedStack 20
  let solvedOk :=
    gSolUnsolvedStack.stack.isEmpty &&
    gSolSolvedStack.stack.size == 1 &&
    match (fmRebelTokensOf gSolSolvedDone ⟨0⟩)[0]? with
    | some rebel => (gSolSolvedDone.object! solEqId).attachedTo == some rebel.id
    | none => false
  -- (iv) `∞ — For Mirrodin!`: unharnessed lacks keyword, harnessed has keyword
  let gInf0 := addPermanent fmMain fmInfinityEquip ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Halberd Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    !gInf0.hasSimpleKeyword (gInf0.object! infId) (.mechanic .forMirrodin) &&
    gInf1.hasSimpleKeyword (gInf1.object! infId) (.mechanic .forMirrodin)
  -- (v) Backup 1 grants `For Mirrodin!` keyword to target creature until end of turn
  let gBk0 := addPermanent (addToHand (fmEveryColor fmMain ⟨0⟩ 6) fmBackupCreature ⟨0⟩) fmVanillaBear ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Mirran Bear Test").id
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Mirran Trainer Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let gBkEtb := fmStackWaitingTriggers (mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass)
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 30
    | _ => Idle.settle gBkEtb 30
  let backupOk :=
    gBkResolved.hasSimpleKeyword (gBkResolved.object! bkBearId) (.mechanic .forMirrodin) &&
    (fmRebelTokensOf gBkResolved ⟨0⟩).size == 1
  emblemOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 6c. Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps,
-- CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies, and `with` / `without for Mirrodin!`
-- predicates (battlefield & graveyard)!
#guard
  -- (i) Entering under `Artifacts lose all abilities` or `Equipment lose for Mirrodin!.` suppresses ETB trigger!
  let gNoAll0 := addPermanent fmMain fmStaticLoseAllArtifacts ⟨0⟩ ⟨0⟩
  let (gNoAllStack, _) := fmPutToBattlefieldEtbStack gNoAll0 fmPlainMirrodinEquipment ⟨0⟩
  let gNoFm0 := addPermanent fmMain fmStaticLoseForMirrodin ⟨0⟩ ⟨0⟩
  let (gNoFmStack, _) := fmPutToBattlefieldEtbStack gNoFm0 fmPlainMirrodinEquipment ⟨0⟩
  let removalsSuppressOk := gNoAllStack.stack.isEmpty && gNoFmStack.stack.isEmpty
  -- (ii) CR 613.7a timestamps: lose For Mirrodin! THEN grant For Mirrodin! -> triggers; grant THEN lose -> does NOT!
  let gTsA := addPermanent (addPermanent fmMain fmStaticLoseForMirrodin ⟨0⟩ ⟨0⟩) fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gTsAStack, _) := fmPutToBattlefieldEtbStack gTsA fmPlainEquipment ⟨0⟩
  let gTsB := addPermanent (addPermanent fmMain fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩) fmStaticLoseForMirrodin ⟨0⟩ ⟨0⟩
  let (gTsBStack, _) := fmPutToBattlefieldEtbStack gTsB fmPlainEquipment ⟨0⟩
  let timestampsOk := gTsAStack.stack.size == 1 && gTsBStack.stack.isEmpty
  -- (iii) CR 101.2 `cantHaveKeywords`: suppresses both printed and later-granted For Mirrodin!!
  let gCh0 := addPermanent (addPermanent fmMain fmCantHaveForMirrodin ⟨1⟩ ⟨1⟩) fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gChStack, _) := fmPutToBattlefieldEtbStack gCh0 fmPlainMirrodinEquipment ⟨0⟩
  let cantHaveOk := gChStack.stack.isEmpty
  -- (iv) CR 613.8 Layer 6 dependency: `Artifacts with for Mirrodin! have indestructible.` sees
  -- `Equipment you control have for Mirrodin!.` regardless of entry order!
  let gDepA := addPermanent (addPermanent (addPermanent fmMain fmPredDepIndestructible ⟨0⟩ ⟨0⟩)
    fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩) fmPlainEquipment ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent fmMain fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩)
    fmPredDepIndestructible ⟨0⟩ ⟨0⟩) fmPlainEquipment ⟨0⟩ ⟨0⟩
  let depOk :=
    gDepA.hasIndestructible (namedPermanent gDepA "Plain Mirran Sword Test") &&
    gDepB.hasIndestructible (namedPermanent gDepB "Plain Mirran Sword Test")
  -- (v) `with for Mirrodin!` / `without for Mirrodin!` predicates + selective `loseKeywords` spell
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent (fmEveryColor fmMain ⟨0⟩ 6)
    fmPredBuff ⟨0⟩ ⟨0⟩) fmWithoutCantBlock ⟨0⟩ ⟨0⟩) fmNonEquipmentCreature ⟨1⟩ ⟨1⟩) fmVanillaBear ⟨1⟩ ⟨1⟩
  let predCr := namedPermanent gPred0 "Mirran Automaton Test"
  let predBear := namedPermanent gPred0 "Mirran Bear Test"
  let predBeforeOk :=
    gPred0.power predCr == 3 &&
    gPred0.power predBear == 2 &&
    gPred0.mayDeclareAsBlocker predCr &&
    !gPred0.mayDeclareAsBlocker predBear
  -- Cast `Strip Mirrodin Test` on Mirran Automaton -> loses For Mirrodin! until EOT!
  let gPredHand := addToHand gPred0 fmLoseForMirrodinSpell ⟨0⟩
  let stripId := (handCardNamed gPredHand ⟨0⟩ "Strip Mirrodin Test").id
  let gPredAfter := Idle.settle (mustApply (proposeTargeted gPredHand ⟨0⟩ stripId (.permanent predCr.id)) ⟨0⟩ .pay) 20
  let predAfterOk :=
    gPredAfter.power (gPredAfter.object! predCr.id) == 2 &&
    !gPredAfter.mayDeclareAsBlocker (gPredAfter.object! predCr.id)
  -- Graveyard `hasKeyword` check
  let gGy := addToGraveyard fmMain fmPlainMirrodinEquipment ⟨0⟩
  let gyObj := gGy.object! (gGy.player ⟨0⟩).graveyard[0]!
  let gyPredOk := gGy.hasSimpleKeyword gyObj (.mechanic .forMirrodin)
  removalsSuppressOk && timestampsOk && cantHaveOk && depOk && predBeforeOk && predAfterOk && gyPredOk

-- 6d. Face-down Morph masking (CR 708.2a / 708.8):
-- Casting Hidden Halberd face down for {3} does NOT trigger For Mirrodin!; turning it face up
-- for {1} does NOT trigger For Mirrodin! either (it didn't enter the battlefield)!
#guard
  let gM0 := addToHand (fmEveryColor fmMain ⟨0⟩ 8) fmMorphMirrodinEquipment ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Hidden Halberd Test").id
  let gMCast := mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gMRes := fmStackWaitingTriggers (mustApply (mustApply gMCast ⟨0⟩ .pass) ⟨1⟩ .pass)
  let mPerm := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let faceDownNoTrig :=
    gMRes.stack.isEmpty &&
    (fmRebelTokensOf gMRes ⟨0⟩).isEmpty &&
    mPerm.isSome
  let faceUpNoTrig :=
    match mPerm with
    | some mp =>
      let gTurnUp := Idle.settle (mustApply (mustApply gMRes ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
      !(gTurnUp.object! mp.id).status.faceDown &&
      gTurnUp.hasSimpleKeyword (gTurnUp.object! mp.id) (.mechanic .forMirrodin) &&
      (fmRebelTokensOf gTurnUp ⟨0⟩).isEmpty
    | none => false
  faceDownNoTrig && faceUpNoTrig

/-! ### 7. CR 603.2d Trigger Doubling, Multiplayer (3-Player FFA & 2HG), & Replay Determinism -/

#guard
  -- (i) Panharmonicon doubles For Mirrodin! ETB trigger (2 triggers -> 2 Rebels, attached to Rebel #2)!
  let gPan0 := addPermanent fmMain fmPanharmonicon ⟨0⟩ ⟨0⟩
  let (gPanStack, panEqId) := fmPutToBattlefieldEtbStack gPan0 fmPlainMirrodinEquipment ⟨0⟩
  let gPanDone := Idle.settle gPanStack 30
  let panharmoniconOk :=
    gPanStack.stack.size == 2 &&
    (fmRebelTokensOf gPanDone ⟨0⟩).size == 2 &&
    (gPanDone.object! panEqId).attachedTo == some (fmRebelTokensOf gPanDone ⟨0⟩)[1]!.id
  -- (ii) Attack-trigger-only doubler does NOT double For Mirrodin! (1 trigger -> 1 Rebel)!
  let gAtk0 := addPermanent fmMain fmAttackDoubler ⟨0⟩ ⟨0⟩
  let (gAtkStack, _) := fmPutToBattlefieldEtbStack gAtk0 fmPlainMirrodinEquipment ⟨0⟩
  let gAtkDone := Idle.settle gAtkStack 20
  let attackDoublerNoDoubleOk :=
    gAtkStack.stack.size == 1 &&
    (fmRebelTokensOf gAtkDone ⟨0⟩).size == 1
  -- (iii) Artifact-and-creature ETB suppressor suppresses For Mirrodin! (0 triggers -> 0 Rebels)!
  let gSup0 := addPermanent fmMain fmEtbSuppressor ⟨1⟩ ⟨1⟩
  let (gSupStack, _) := fmPutToBattlefieldEtbStack gSup0 fmPlainMirrodinEquipment ⟨0⟩
  let etbSuppressOk := gSupStack.stack.isEmpty
  -- (iv) 3-player FFA: Equipment entering under nonactive player P1 creates Rebel under P1
  -- and attaches to P1's Rebel; if P1 concedes while trigger is on stack (CR 800.4a), trigger
  -- is removed and no Rebel is created!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let (g3pStack, eq3Id) := fmPutToBattlefieldEtbStack g3p0 fmPlainMirrodinEquipment opp3A
  let g3pDone := Idle.settle g3pStack 20
  let threePlayerOk :=
    (fmRebelTokensOf g3pDone ap3).isEmpty &&
    match (fmRebelTokensOf g3pDone opp3A)[0]? with
    | some rebel =>
      (fmRebelTokensOf g3pDone opp3A).size == 1 &&
      (g3pDone.object! eq3Id).attachedTo == some rebel.id
    | none => false
  let g3pConcede := Idle.settle (mustApply g3pStack opp3A .concede) 20
  let threePlayerDepartedOk :=
    !g3pConcede.over &&
    !g3pConcede.stillInGame opp3A &&
    (fmRebelTokensOf g3pConcede opp3A).isEmpty &&
    (fmRebelTokensOf g3pConcede ap3).isEmpty
  -- (v) Two-Headed Giant (CR 810.5): Equipment entering under teammate P0 creates the 2/2 red Rebel
  -- strictly under P0's control (NOT teammate's control) and attaches P0's Equipment to P0's Rebel!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let (g2hStack, eq2hId) := fmPutToBattlefieldEtbStack g2h0 fmPlainMirrodinEquipment p0
  let g2hDone := Idle.settle g2hStack 20
  let twoHgOk :=
    (fmRebelTokensOf g2hDone mate).isEmpty &&
    match (fmRebelTokensOf g2hDone p0)[0]? with
    | some rebel =>
      (fmRebelTokensOf g2hDone p0).size == 1 &&
      (g2hDone.object! eq2hId).attachedTo == some rebel.id
    | none => false
  -- (vi) `Game.replayEvents` determinism across cast + For Mirrodin! + interactive Doubling Season choice
  let gRep0 := addToHand (addPermanent (fmEveryColor fmMain ⟨0⟩ 6) fmTokenDoubler ⟨0⟩ ⟨0⟩) fmHexgoldHalberd ⟨0⟩
  let repCardId := (handCardNamed gRep0 ⟨0⟩ "Hexgold Halberd Test").id
  let gRepStack := fmCastToEtbStack gRep0 ⟨0⟩ repCardId
  let gRepPaused := mustApply (mustApply gRepStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let repRebels := fmRebelTokensOf gRepPaused ⟨0⟩
  let gRepEnd := Idle.settle (mustApply gRepPaused ⟨0⟩ (.choosePermanents #[repRebels[1]!.id])) 20
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    (fmRebelTokensOf replayed ⟨0⟩).size == 2 &&
    (namedPermanent replayed "Hexgold Halberd Test").attachedTo == some repRebels[1]!.id
  panharmoniconOk && attackDoublerNoDoubleOk && etbSuppressOk &&
    threePlayerOk && threePlayerDepartedOk && twoHgOk && replayOk

end Mtg.Engine.Tests.ForMirrodin
end
