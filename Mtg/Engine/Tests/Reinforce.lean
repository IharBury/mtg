import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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

namespace Mtg.Engine.Tests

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
  kw1.displayOrder == 155 &&
  kwX.displayOrder == 155 &&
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

end Mtg.Engine.Tests
