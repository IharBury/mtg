import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Escalate (CR 702.120)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 702.120** (**CR 702.120a**) and related rules interactions:

1. **Parser, AST, `HasTextChange`, Commander Color Identity (CR 903.4), Negative Parse Guards,
   & Canonical `ToOracle` Round-Trips**:
   - All 9 official Gatherer Escalate cards verified verbatim (including reminder-text
     stripping and canonical `renderFullOracle` round-trips):
     *Blessed Alliance*, *Borrowed Grace*, *Borrowed Hostility*, *Borrowed Malevolence*,
     *Collective Brutality*, *Collective Defiance*, *Collective Effort*,
     *Collective Resistance*, and *Savage Alliance*
   - Synthetic non-mana, mixed, multi-count, `{X}`, Phyrexian, hybrid, `{0}`, and dual-instance
     Escalate cards (sacrifice, pay life, tap two, discard two, discard hand, exile graveyard,
     return land, remove counter, mill, blight, behold, have opponent gain life, poison counter,
     energy `{E}`, waterbend, forage) and `"with escalate"` / `"without escalate"` predicates
   - `ParamKeywordTag.escalate`, `Keyword.escalate`, `KeywordAbility.escalateCosts` /
     `hasEscalate` / `isCumulative` / `expand` / `matchesTag`, `CardDef.escalateCosts` /
     `hasEscalate`, `Deck.keywordColors` CR 903.4 Commander color identity, Layer-3
     `HasTextChange` rewriting color/subtype words inside Escalate costs, and negative parse guards
2. **Core CR 702.120a Mode-Count Scaling (0× / 1× / 2×) & Official Gatherer Rulings**:
   - *Blessed Alliance* (`Escalate {2}`): 1 mode (`{1}{W}`), 2 modes (`{3}{W}`), 3 modes (`{5}{W}`),
     stack mana value invariance (`2`, CR 202.3), and duplicate mode rejection (CR 700.2d)
   - *Borrowed Grace* (`Escalate {1}{W}`): 1 mode vs. both modes (`+2/+2`)
   - *Borrowed Hostility* (`Escalate {3}`): 2 modes targeting the same creature (`+3/+0` & first strike)
   - *Collective Resistance* (`Escalate {G}`): reverse mode selection (`2, 1, 0`) resolving in strict
     printed order (CR 608.2c), CR 608.2b partial target fizzle vs. all-targets-illegal fizzle
   - *Savage Alliance* (`Escalate {1}`): modes 2 and 3 targeting an opponent's creature deal 2 then
     1 damage (`3` total, firing `"Whenever a creature you control is dealt damage"` twice)
   - *Collective Effort* (`Escalate—Tap an untapped creature you control`) & *Collective Brutality*
     (`Escalate—Discard a card`): 1 mode pays 0 escalate even with 0 creatures / empty hand;
     3 modes pays 2 distinct taps / discards
   - Non-modal spells and `"Choose one —"` spells ignore or pay 0 Escalate
3. **Complete Non-Mana & Mixed Escalate Cost Coverage**:
   - `Escalate—Sacrifice a creature` (1 mode with 0 creatures, 2 modes sacrificing a creature tapped
     for mana during CR 601.2g before CR 601.2h & pre-cast-trigger CR 601.2i departure, 3 modes
     sacrificing 2 distinct creatures)
   - `Escalate—Pay 2 life` and mixed `Escalate—{1}{B}, Pay 2 life` (0 / 2 / 4 life across 1 / 2 / 3 modes)
   - Multi-count `Escalate—Tap two untapped creatures you control` and `Escalate—Discard two cards`
     (2 modes requires 2, 3 modes requires 4)
   - `Escalate—Discard your hand` (CR 701.9a, full & empty hand), `Escalate—Exile two cards from
     your graveyard`, `Escalate—Return a land you control to its owner's hand`,
     `Escalate—Remove a +1/+1 counter from a creature you control`
   - `Escalate—Blight 1`, `Escalate—Behold a Dragon`, `Escalate—Have an opponent gain 3 life`,
     `Escalate—Get a poison counter`, `Escalate—Pay {E}{E}`, `Escalate—Waterbend {2}`,
     `Escalate—Forage`
   - Mixed `Escalate—{1}, Discard a card`, `{0}`, hybrid (`{R/G}`), and Phyrexian (`{B/P}`) Escalate
4. **`{X}` in Escalate Costs & CR 601.2h Phase-2 Library-Move Ordering**:
   - `Escalate {X}` (no `{X}` in base cost): 1 mode skips `.chooseX`; 3 modes (`extra = 2`) opens
     `.chooseX` and scales `2 * X`
   - `Escalate—Pay X life` and `Escalate—Sacrifice X creatures` (`X = 0` and `X = 2`)
   - Printed `{X}` in base mana cost + `Escalate {X}` sharing a single `X` (CR 107.3a), plus
     CR 107.3b enforcement: casting `{X}{R}` + `Escalate {X}` / `Entwine {X}` via
     `withoutManaCost`, Flashback `{R}`, or Spectacle `{B}` (without `{X}`) locks/resets `X = 0`
     (including X-dependent Escalate life costs) without opening `.chooseX`, whereas Flashback
     `{X}{R}` or a no-printed-`{X}` spell with `Escalate {X}` still opens `.chooseX` (CR 107.3a)
   - `Escalate—Mill two cards` (1 mode skips mill on empty library; 3 modes mills 4; CR 701.17b
     short-library reversal at 3 cards)
   - CR 601.2h two-phase ordering (`Escalate—Mill two cards` + `Escalate—Sacrifice a land` with
     *Nexus Swamp* + *Rest in Peace*: sacrifice runs before mill and pauses at `.chooseReplacement`)
5. **Multiple Cumulative Escalate Instances (CR 113.2c), CR 601.2f Modifiers, CR 118.9d
   Alternative Costs, Entwine + Escalate, & CR 707.10 Stack Copies**:
   - Two identical `Escalate {1}` instances (2 modes adds `{2}`, 3 modes adds `{4}`)
   - Two distinct instances (`Escalate {1}` + `Escalate—Sacrifice a creature`, and
     `Escalate—Tap an untapped creature you control` + `Escalate—Discard a card`)
   - CR 601.2f cost reduction (`-{1}`) and increase (`+{1}`) applying to total cost including
     Escalate mana while preserving colored Escalate mana (`{G}` on *Collective Resistance*)
   - CR 118.9d alternative costs + Escalate: `"without paying its mana cost"` (both mana and
     non-mana sacrifice/life Escalate), Flashback + Escalate, Spectacle (`Pay 2 life`) +
     `Escalate—Pay 2 life` (`4` total life), Escape (`exile 2`) + `Escalate—Exile two cards
     from your graveyard` (`4` disjoint graveyard cards)
   - Entwine + Escalate composition (Entwine chooses all modes and Escalate still charges for
     each mode beyond the first)
   - CR 707.10 stack copy preserving all chosen modes without re-paying Escalate
6. **CR 734.1 Reversal, Replacement Pauses, Layers 3 & 6, Multiplayer (3-Player FFA & 2HG),
   `Agent.choose`, & `Game.replayEvents`**:
   - CR 734.1 reversal on insufficient mana, insufficient creatures, `cantSacrificeObject`,
     insufficient life / `cantLoseLife`, insufficient `{E}`, short library mill, and CR 601.2g
     mana-ability self-sacrifice / self-tap consuming the last Escalate resource
   - Non-commuting double graveyard replacement pause mid-multi-creature Escalate sacrifice
   - Layers 3 & 6: static battlefield grant, one-shot `nextSpellHasKeyword` grant, wildcard &
     exact `loseKeywords`, `cantHaveKeywords`, `Max speed — Escalate` CR 702.178a–b zone scope,
     and Layer-3 `TextChange` (`blue → red`) rewriting color words inside an Escalate cost
   - 3-player FFA CR 800.4a departure mid-Escalate `.costPicks` prompt and multi-opponent
     `havePlayerGainLife` choice
   - Two-Headed Giant per-head resource isolation (CR 810.5)
   - `Agent.choose` casting Escalate spells and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Escalate

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def escMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def escEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def escRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def escIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def escWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def escClearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun acc id => (acc.move id .exile none).1) g

private def escPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def escCastInHand (g : Game) (p : PlayerId) (card : CardDef) (manaN : Nat := 10) :
    Game × ObjectId :=
  let g0 := escPassTo g p
  let g1 := addToHand (if manaN > 0 then escEveryColor g0 p manaN else g0) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  (g2, (g2.proposedSpell.map (·.spellId)).getD cid)

private def escPickModes (g : Game) (p : PlayerId) (modes : Array Nat) : Game :=
  let g1 := modes.foldl (fun acc m => mustApply acc p (.chooseMode m)) g
  if g1.pending == .chooseMode p then mustApply g1 p .decline else g1

-- ============================================================================
-- Official Gatherer Escalate Cards (all 9 printed cards)
-- ============================================================================

private def escBlessedAlliance : CardDef :=
  fromOracle [
    "Blessed Alliance",
    "{1}{W}",
    "Instant",
    "Escalate {2} (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or more —",
    "• Target player gains 4 life.",
    "• Untap up to two target creatures.",
    "• Target opponent sacrifices an attacking creature of their choice."
  ]

private def escBorrowedGrace : CardDef :=
  fromOracle [
    "Borrowed Grace",
    "{2}{W}",
    "Instant",
    "Escalate {1}{W} (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or both —",
    "• Creatures you control get +2/+0 until end of turn.",
    "• Creatures you control get +0/+2 until end of turn."
  ]

private def escBorrowedMalevolence : CardDef :=
  fromOracle [
    "Borrowed Malevolence",
    "{B}",
    "Instant",
    "Escalate {2} (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or both —",
    "• Target creature gets +1/+1 until end of turn.",
    "• Target creature gets -1/-1 until end of turn."
  ]

private def officialEscalateCards : Array CardDef := #[
  escBlessedAlliance,
  escBorrowedGrace,
  borrowedHostility,
  escBorrowedMalevolence,
  collectiveBrutality,
  collectiveDefiance,
  collectiveEffort,
  collectiveResistance,
  savageAlliance
]

-- ============================================================================
-- Synthetic Fixtures
-- ============================================================================

private def escBear : CardDef :=
  fromOracle [
    "Esc Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

private def escDragon : CardDef :=
  fromOracle [
    "Esc Dragon",
    "{3}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying"
  ]

private def escManaElf : CardDef :=
  fromOracle [
    "Esc Mana Elf",
    "{G}",
    "Creature — Elf Druid",
    "1/1",
    "{T}: Add {G}."
  ]

private def escCastWatcher : CardDef :=
  fromOracle [
    "Esc Cast Watcher",
    "{1}{W}",
    "Creature — Human",
    "1/1",
    "Whenever you cast a spell, you gain 5 life."
  ]

private def escProspector : CardDef :=
  fromOracle [
    "Esc Prospector",
    "{R}",
    "Creature — Goblin",
    "1/1",
    "Sacrifice this creature: Add {R}."
  ]

private def escDamageWatcher : CardDef :=
  fromOracle [
    "Esc Damage Watcher",
    "{2}{W}",
    "Creature — Human",
    "2/5",
    "Whenever a creature you control is dealt damage, you gain 3 life."
  ]

private def escSwamp : CardDef :=
  fromOracle [
    "Swamp",
    "Basic Land — Swamp"
  ]

private def escArtifact : CardDef :=
  fromOracle [
    "Esc Relic",
    "{1}",
    "Artifact"
  ]

private def escEnchantment : CardDef :=
  fromOracle [
    "Esc Auraless",
    "{1}{W}",
    "Enchantment"
  ]

private def escRedCard : CardDef :=
  fromOracle [
    "Esc Red Filler",
    "{R}",
    "Creature — Goblin",
    "1/1"
  ]

private def escBlueCard : CardDef :=
  fromOracle [
    "Esc Blue Filler",
    "{U}",
    "Creature — Merfolk",
    "1/1"
  ]

private def escFood : CardDef :=
  fromOracle [
    "Esc Food Artifact",
    "{1}",
    "Artifact — Food"
  ]

private def escCostReducer : CardDef :=
  fromOracle [
    "Esc Cost Reducer",
    "{1}{U}",
    "Creature — Goblin Wizard",
    "2/2",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]

private def escTaxer : CardDef :=
  fromOracle [
    "Esc Taxer",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/1",
    "Noncreature spells your opponents cast cost {1} more to cast."
  ]

private def escCantSacAura : CardDef :=
  fromOracle [
    "Esc Cant Sac Lock",
    "{1}{W}",
    "Enchantment",
    "Players can't sacrifice permanents."
  ]

private def escCantLoseLife : CardDef :=
  fromOracle [
    "Esc Emperion",
    "{4}",
    "Artifact Creature — Golem",
    "4/4",
    "Your life total can't change."
  ]

private def escRestInPeace : CardDef :=
  fromOracle [
    "Esc Rest in Peace",
    "{1}{W}",
    "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def escShuffleSwamp : CardDef :=
  fromOracle [
    "Esc Nexus Swamp",
    "Land — Swamp",
    "If Esc Nexus Swamp would be put into a graveyard from anywhere, shuffle it into its owner's library instead."
  ]

private def escSacCreature : CardDef :=
  fromOracle [
    "Esc Sacrifice Modal",
    "{G}",
    "Sorcery",
    "Escalate—Sacrifice a creature.",
    "Choose one or more —",
    "• Draw a card.",
    "• You gain 2 life.",
    "• Each opponent loses 2 life."
  ]

private def escPayLife : CardDef :=
  fromOracle [
    "Esc Pay Life Modal",
    "{B}",
    "Sorcery",
    "Escalate—Pay 2 life.",
    "Choose one or more —",
    "• Draw a card.",
    "• You gain 1 life.",
    "• Each opponent loses 2 life."
  ]

private def escMixedManaLife : CardDef :=
  fromOracle [
    "Esc Mixed Mana Life",
    "{B}",
    "Instant",
    "Escalate—{1}{B}, Pay 2 life.",
    "Choose one or more —",
    "• Draw a card.",
    "• You gain 1 life.",
    "• Each opponent loses 2 life."
  ]

private def escTapTwo : CardDef :=
  fromOracle [
    "Esc Tap Two Modal",
    "{W}",
    "Instant",
    "Escalate—Tap two untapped creatures you control.",
    "Choose one or more —",
    "• Draw a card.",
    "• You gain 2 life.",
    "• Each opponent loses 2 life."
  ]

private def escDiscardTwo : CardDef :=
  fromOracle [
    "Esc Discard Two Modal",
    "{B}",
    "Sorcery",
    "Escalate—Discard two cards.",
    "Choose one or more —",
    "• Draw a card.",
    "• You gain 2 life.",
    "• Each opponent loses 2 life."
  ]

private def escDiscardHand : CardDef :=
  fromOracle [
    "Esc Discard Hand Modal",
    "{1}{U}",
    "Sorcery",
    "Escalate—Discard your hand.",
    "Choose one or both —",
    "• Draw two cards.",
    "• You gain 3 life."
  ]

private def escExileGy : CardDef :=
  fromOracle [
    "Esc Exile GY Modal",
    "{B}",
    "Instant",
    "Escalate—Exile two cards from your graveyard.",
    "Choose one or more —",
    "• Draw a card.",
    "• You gain 2 life.",
    "• Each opponent loses 2 life."
  ]

private def escReturnLand : CardDef :=
  fromOracle [
    "Esc Return Land Modal",
    "{G}",
    "Instant",
    "Escalate—Return a land you control to its owner's hand.",
    "Choose one or both —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def escRemoveCounter : CardDef :=
  fromOracle [
    "Esc Remove Counter Modal",
    "{G}",
    "Instant",
    "Escalate—Remove a +1/+1 counter from a creature you control.",
    "Choose one or both —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def escMillTwo : CardDef :=
  fromOracle [
    "Esc Mill Two Modal",
    "{U}",
    "Sorcery",
    "Escalate—Mill two cards.",
    "Choose one or more —",
    "• Draw a card.",
    "• You gain 2 life.",
    "• Each opponent loses 2 life."
  ]

private def escBlightOne : CardDef :=
  fromOracle [
    "Esc Blight Modal",
    "{B}",
    "Sorcery",
    "Escalate—Blight 1.",
    "Choose one or both —",
    "• Draw a card.",
    "• Each opponent loses 2 life."
  ]

private def escBeholdDragon : CardDef :=
  fromOracle [
    "Esc Behold Modal",
    "{R}",
    "Instant",
    "Escalate—Behold a Dragon.",
    "Choose one or both —",
    "• Draw a card.",
    "• Each opponent loses 2 life."
  ]

private def escOppGainLife : CardDef :=
  fromOracle [
    "Esc Opp Gain Life Modal",
    "{W}",
    "Instant",
    "Escalate—Have an opponent gain 3 life.",
    "Choose one or both —",
    "• Draw a card.",
    "• You gain 4 life."
  ]

private def escPoison : CardDef :=
  fromOracle [
    "Esc Poison Modal",
    "{B}",
    "Sorcery",
    "Escalate—Get a poison counter.",
    "Choose one or more —",
    "• Draw a card.",
    "• You gain 2 life.",
    "• Each opponent loses 2 life."
  ]

private def escEnergy : CardDef :=
  fromOracle [
    "Esc Energy Modal",
    "{R}",
    "Instant",
    "Escalate—Pay {E}{E}.",
    "Choose one or more —",
    "• Draw a card.",
    "• You gain 2 life.",
    "• Each opponent loses 2 life."
  ]

private def escWaterbend : CardDef :=
  fromOracle [
    "Esc Waterbend Modal",
    "{U}",
    "Instant",
    "Escalate—Waterbend {2}.",
    "Choose one or both —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def escForage : CardDef :=
  fromOracle [
    "Esc Forage Modal",
    "{G}",
    "Sorcery",
    "Escalate—Forage.",
    "Choose one or both —",
    "• Draw a card.",
    "• You gain 3 life."
  ]

private def escMixedManaDiscard : CardDef :=
  fromOracle [
    "Esc Mixed Mana Discard",
    "{R}",
    "Instant",
    "Escalate—{1}, Discard a card.",
    "Choose one or both —",
    "• Draw a card.",
    "• Each opponent loses 2 life."
  ]

private def escZeroCost : CardDef :=
  fromOracle [
    "Esc Zero Modal",
    "{R}",
    "Instant",
    "Escalate {0}",
    "Choose one or both —",
    "• Draw a card.",
    "• Each opponent loses 1 life."
  ]

private def escHybrid : CardDef :=
  fromOracle [
    "Esc Hybrid Modal",
    "{R}",
    "Instant",
    "Escalate {R/G}",
    "Choose one or both —",
    "• Draw a card.",
    "• Each opponent loses 1 life."
  ]

private def escPhyrexian : CardDef :=
  fromOracle [
    "Esc Phyrexian Modal",
    "{B}",
    "Instant",
    "Escalate {B/P}",
    "Choose one or both —",
    "• Draw a card.",
    "• Each opponent loses 1 life."
  ]

private def escXMana : CardDef :=
  fromOracle [
    "Esc X Mana Modal",
    "{U}",
    "Sorcery",
    "Escalate {X}",
    "Choose one or more —",
    "• Draw X cards.",
    "• You gain X life.",
    "• Each opponent loses X life."
  ]

private def escXLife : CardDef :=
  fromOracle [
    "Esc X Life Modal",
    "{B}",
    "Sorcery",
    "Escalate—Pay X life.",
    "Choose one or both —",
    "• Draw X cards.",
    "• Each opponent loses X life."
  ]

private def escXSac : CardDef :=
  fromOracle [
    "Esc X Sac Modal",
    "{G}",
    "Sorcery",
    "Escalate—Sacrifice X creatures.",
    "Choose one or both —",
    "• Draw a card.",
    "• Each opponent loses X life."
  ]

private def escBaseXAndEscX : CardDef :=
  fromOracle [
    "Esc Dual X Modal",
    "{X}{R}",
    "Sorcery",
    "Escalate {X}",
    "Choose one or both —",
    "• You gain X life.",
    "• Each opponent loses X life."
  ]

private def escNonModal : CardDef :=
  fromOracle [
    "Esc NonModal",
    "{R}",
    "Instant",
    "Escalate {2}",
    "You gain 2 life."
  ]

private def escChooseOneOnly : CardDef :=
  fromOracle [
    "Esc Choose One Only",
    "{R}",
    "Instant",
    "Escalate {2}",
    "Choose one —",
    "• You gain 2 life.",
    "• Each opponent loses 2 life."
  ]

private def escColorWordDiscard : CardDef :=
  fromOracle [
    "Esc Color Word Modal",
    "{U}",
    "Instant",
    "Escalate—Discard a blue card.",
    "Choose one or both —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def escPlainChooseMore : CardDef :=
  fromOracle [
    "Esc Plain Modal",
    "{R}",
    "Instant",
    "Choose one or more —",
    "• Draw a card.",
    "• You gain 2 life.",
    "• Each opponent loses 2 life."
  ]

private def escDualIdentical : CardDef :=
  { escPlainChooseMore with
    name := "Esc Dual Identical"
    keywords := #[Keyword.escalate (CostSpec.ofGeneric 1), Keyword.escalate (CostSpec.ofGeneric 1)] }

private def escDualManaAndSac : CardDef :=
  { escPlainChooseMore with
    name := "Esc Dual Mana Sac"
    keywords := #[
      Keyword.escalate (CostSpec.ofGeneric 1),
      Keyword.escalate (CostSpec.ofItem (.sacrifice (.count (.const 1)) (.filter (.hasType .creature))))] }

private def escDualTapAndDiscard : CardDef :=
  { escPlainChooseMore with
    name := "Esc Dual Tap Discard"
    keywords := #[
      Keyword.escalate (CostSpec.ofItem (.tapObjects (.count (.const 1)) (.hasType .creature))),
      Keyword.escalate (CostSpec.ofItem (.discard (.count (.const 1)) .hand))] }

private def escMillTwoAndSacLand : CardDef :=
  { escPlainChooseMore with
    name := "Esc Mill Two Sac Land"
    keywords := #[
      Keyword.escalate (CostSpec.ofItem (.mill (.const 2))),
      Keyword.escalate (CostSpec.ofItem (.sacrifice (.count (.const 1)) (.filter (.hasType .land))))] }

private def escFlashback : CardDef :=
  fromOracle [
    "Esc Flashback Modal",
    "{1}{B}",
    "Sorcery",
    "Escalate—Pay 2 life.",
    "Flashback {B}",
    "Choose one or both —",
    "• Draw a card.",
    "• Each opponent loses 2 life."
  ]

private def escSpectacleLife : CardDef :=
  fromOracle [
    "Esc Spectacle Life",
    "{2}{B}",
    "Sorcery",
    "Escalate—Pay 2 life.",
    "Spectacle—{B}, Pay 2 life.",
    "Choose one or both —",
    "• Draw a card.",
    "• Each opponent loses 2 life."
  ]

private def escEscapeExile : CardDef :=
  fromOracle [
    "Esc Escape Exile",
    "{1}{B}",
    "Sorcery",
    "Escalate—Exile two cards from your graveyard.",
    "Escape—{B}, Exile two other cards from your graveyard.",
    "Choose one or both —",
    "• Draw a card.",
    "• Each opponent loses 2 life."
  ]

private def escEntwineAndEscalate : CardDef :=
  { escChooseOneOnly with
    name := "Esc Entwine Combo"
    keywords := #[Keyword.entwine (CostSpec.ofGeneric 1), Keyword.escalate (CostSpec.ofGeneric 2)] }

private def escCopySpell : CardDef :=
  fromOracle [
    "Esc Copy Instant",
    "{U}",
    "Instant",
    "Copy target instant or sorcery spell."
  ]

private def escStaticGrant : CardDef :=
  fromOracle [
    "Esc Static Grantor",
    "{2}{W}",
    "Enchantment",
    "Instant spells you cast have escalate {1}."
  ]

private def escMaxSpeed : CardDef :=
  fromOracle [
    "Esc Max Speed Modal",
    "{R}",
    "Instant",
    "Max speed — Escalate {2}",
    "Choose one or both —",
    "• Draw a card.",
    "• Each opponent loses 2 life."
  ]

private def escPredWith : CardDef :=
  fromOracle [
    "Esc Pred With",
    "{U}{U}",
    "Instant",
    "Counter target spell with escalate."
  ]

private def escPredWithout : CardDef :=
  fromOracle [
    "Esc Pred Without",
    "{U}{U}",
    "Instant",
    "Counter target spell without escalate."
  ]

private def escNonCommuteShuffle : CardDef :=
  fromOracle [
    "Esc NonCommute Shuffle",
    "{1}{G}",
    "Creature — Beast",
    "2/2",
    "If Esc NonCommute Shuffle would be put into a graveyard from anywhere, shuffle it into its owner's library instead."
  ]

-- ============================================================================
-- 1. Parser, AST, HasTextChange, CR 903.4 Color Identity, Negative Guards,
--    & Canonical ToOracle Round-Trips
-- ============================================================================

#guard
  -- All 9 official Gatherer Escalate cards parse cleanly, expose escalateCosts, and round-trip verbatim!
  let officialOk := officialEscalateCards.all fun c =>
    escRoundtripOk c && c.hasEscalate && c.escalateCosts.size == 1 && c.isModal
  -- Synthetic non-mana / mixed / {X} / hybrid / Phyrexian / {0} / predicate cards round-trip cleanly!
  let synCards : Array CardDef := #[
    escSacCreature, escPayLife, escMixedManaLife, escTapTwo, escDiscardTwo, escDiscardHand,
    escExileGy, escReturnLand, escRemoveCounter, escMillTwo, escBlightOne, escBeholdDragon,
    escOppGainLife, escPoison, escEnergy, escWaterbend, escForage, escMixedManaDiscard,
    escZeroCost, escHybrid, escPhyrexian, escXMana, escXLife, escXSac, escBaseXAndEscX,
    escNonModal, escChooseOneOnly, escColorWordDiscard, escFlashback, escSpectacleLife,
    escEscapeExile, escPredWith, escPredWithout
  ]
  let synOk := synCards.all escRoundtripOk
  -- AST helpers: ParamKeywordTag.escalate, Keyword.escalate, isCumulative, expand, CR 903.4 color identity
  let k1 := Keyword.escalate (CostSpec.ofGeneric 1)
  let kG := Keyword.escalate (CostSpec.ofMana (ManaCost.ofColor .green))
  let kBlueDisc := Keyword.escalate (CostSpec.ofItem (.discard (.count (.const 1)) (.matching (.hasColor (.literal .blue)))))
  let kRedDisc := Keyword.escalate (CostSpec.ofItem (.discard (.count (.const 1)) (.matching (.hasColor (.literal .red)))))
  let astOk :=
    k1.matchesTag (.param .escalate) &&
    ParamKeywordTag.escalate.oracleName == "escalate" &&
    k1.isCumulative &&
    KeywordAbility.merge #[k1] #[k1] == #[k1, k1] &&
    KeywordAbility.escalateCosts #[k1, kG] == #[CostSpec.ofGeneric 1, CostSpec.ofMana (ManaCost.ofColor .green)] &&
    KeywordAbility.hasEscalate #[k1] &&
    !KeywordAbility.hasEscalate #[] &&
    (KeywordAbility.expand k1).additionalCosts == #[AdditionalCostSpec.opt (CostSpec.ofGeneric 1) (some .escalate)] &&
    keywordColors kG == ColorSet.singleton .green &&
    cardFullColorIdentity escHybrid == ColorSet.ofList [.red, .green] &&
    HasTextChange.applyTextChanges #[.replaceColorWord .blue .red] kBlueDisc == kRedDisc
  -- Negative parse guards: malformed escalate text must not produce `.escalate`
  let neg1 := parseOracleCard "Bad Esc\n{1}{R}\nInstant\nEscalate\nYou gain 1 life."
  let neg2 := parseOracleCard "Bad Esc 2\n{1}{R}\nInstant\nEscalate—\nYou gain 1 life."
  let negOk :=
    (match neg1 with | .ok c => !c.hasEscalate | .error _ => true) &&
    (match neg2 with | .ok c => !c.hasEscalate | .error _ => true)
  officialOk && synOk && astOk && negOk

-- ============================================================================
-- 2. Core CR 702.120a Scaling (0× / 1× / 2×) & Official Gatherer Rulings
-- ============================================================================

#guard
  -- (a) Blessed Alliance ({1}{W}, Escalate {2}):
  -- 1 mode -> 2 mana; 2 modes -> 4 mana; 3 modes -> 6 mana; stack MV stays 2 (CR 202.3);
  -- choosing the same mode twice is rejected (CR 700.2d).
  let gBase := addPermanent escMain escBear ⟨1⟩ ⟨1⟩
  let bearId := (namedPermanent gBase "Esc Bear").id
  let gBase := gBase.becomeTapped (gBase.object! bearId)
  -- Attack with bear in combat? Actually test mode 0 (gain 4) & mode 1 (untap bear) & mode 2 (attacking sac)
  -- First, 1 mode (mode 0) with 2 white mana:
  let (g1m0, sp1) := escCastInHand (withMana gBase ⟨0⟩ .white 2) ⟨0⟩ escBlessedAlliance 0
  let g1m1 := escPickModes g1m0 ⟨0⟩ #[0]
  let g1m2 := mustApply g1m1 ⟨0⟩ (.target (.player ⟨0⟩))
  let mv1Ok := (g1m2.findObject? sp1).any fun sp => g1m2.objectManaValue sp == 2
  let g1m3 := Idle.settle (mustApply g1m2 ⟨0⟩ .pay) 40
  -- Duplicate mode choice rejected (CR 700.2d):
  let dupModeRej := escIsErr ((mustApply g1m0 ⟨0⟩ (.chooseMode 0)).apply ⟨0⟩ (.chooseMode 0))
  -- 2 modes (0 and 1) with 4 white mana (untaps bear + gains 4 life):
  let (g2m0, sp2) := escCastInHand (withMana gBase ⟨0⟩ .white 4) ⟨0⟩ escBlessedAlliance 0
  let g2m1 := escPickModes g2m0 ⟨0⟩ #[0, 1]
  let g2m2 := mustApply (mustApply g2m1 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.permanent bearId))
  let g2m2 := if g2m2.pending == .chooseTargets ⟨0⟩ then mustApply g2m2 ⟨0⟩ .decline else g2m2
  let mv2Ok := (g2m2.findObject? sp2).any fun sp => g2m2.objectManaValue sp == 2
  let g2m3 := Idle.settle (mustApply g2m2 ⟨0⟩ .pay) 40
  -- 3 modes (0, 1, 2) with 6 white mana during P1's combat with P1's bear attacking:
  let gAtk0 := addPermanent escMain escBear ⟨1⟩ ⟨1⟩
  let gAtk1 := skipToPending gAtk0 .declareAttackers 60
  let gAtk2 := if gAtk1.activePlayer == ⟨1⟩ then gAtk1 else skipToPending (mustApply gAtk1 gAtk1.activePlayer (.declareAttackers #[])) .declareAttackers 100
  let atkBear := (namedPermanent gAtk2 "Esc Bear").id
  let gAtk3 := mustApply gAtk2 ⟨1⟩ (.declareAttackers #[atkBear])
  let gAtk4 := escPassTo gAtk3 ⟨0⟩
  let gAtk4 := withMana gAtk4 ⟨0⟩ .white 6
  let gAtk5 := addToHand gAtk4 escBlessedAlliance ⟨0⟩
  let ba3Id := (handCardNamed gAtk5 ⟨0⟩ "Blessed Alliance").id
  let g3m0 := mustApply gAtk5 ⟨0⟩ (.cast ba3Id)
  let sp3 := (g3m0.proposedSpell.map (·.spellId)).getD ba3Id
  let g3m1 := escPickModes g3m0 ⟨0⟩ #[0, 1, 2]
  let g3m2 := mustApply (mustApply g3m1 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.permanent atkBear))
  let g3m3 := mustApply g3m2 ⟨0⟩ (.target (.player ⟨1⟩))
  let mv3Ok := (g3m3.findObject? sp3).any fun sp => g3m3.objectManaValue sp == 2
  let g3m4 := Idle.settle (mustApply g3m3 ⟨0⟩ .pay) 40
  mv1Ok && mv2Ok && mv3Ok && dupModeRej &&
  (g1m3.player ⟨0⟩).life == 24 && (g1m3.player ⟨0⟩).manaPool.total == 0 &&
  (g2m3.player ⟨0⟩).life == 24 && !(g2m3.object! bearId).status.tapped && (g2m3.player ⟨0⟩).manaPool.total == 0 &&
  (g3m4.player ⟨0⟩).life == 24 && !onBattlefield g3m4 "Esc Bear" && (g3m4.player ⟨0⟩).manaPool.total == 0

#guard
  -- (b) Borrowed Grace (1 mode vs both), Borrowed Hostility (2 modes on same target),
  -- Collective Resistance (reverse mode order 2,1,0 resolves in printed order + partial/full fizzle),
  -- Savage Alliance (modes 1+2 deal 2 then 1 = 3 dmg, firing damage watcher twice!),
  -- non-modal & choose-one-only ignore Escalate.
  let gBg0 := addPermanent escMain escBear ⟨0⟩ ⟨0⟩
  let bgBear := (namedPermanent gBg0 "Esc Bear").id
  let (gBg1s, _) := escCastInHand (withMana gBg0 ⟨0⟩ .white 3) ⟨0⟩ escBorrowedGrace 0
  let gBg2s := Idle.settle (mustApply (escPickModes gBg1s ⟨0⟩ #[0]) ⟨0⟩ .pay) 40
  let (gBg1, _) := escCastInHand (withMana gBg0 ⟨0⟩ .white 5) ⟨0⟩ escBorrowedGrace 0
  let gBg2 := Idle.settle (mustApply (escPickModes gBg1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let bgOk :=
    gBg2s.power (gBg2s.object! bgBear) == 4 && gBg2s.toughness (gBg2s.object! bgBear) == 2 &&
    (gBg2s.player ⟨0⟩).manaPool.total == 0 &&
    gBg2.power (gBg2.object! bgBear) == 4 && gBg2.toughness (gBg2.object! bgBear) == 4 &&
    (gBg2.player ⟨0⟩).manaPool.total == 0
  -- Borrowed Hostility ({R}, Escalate {3}) targeting the SAME creature for both modes:
  let (gBh1, _) := escCastInHand (withMana gBg0 ⟨0⟩ .red 4) ⟨0⟩ borrowedHostility 0
  let gBh2 := escPickModes gBh1 ⟨0⟩ #[0, 1]
  let gBh3 := mustApply (mustApply gBh2 ⟨0⟩ (.target (.permanent bgBear))) ⟨0⟩ (.target (.permanent bgBear))
  let gBh4 := Idle.settle (mustApply gBh3 ⟨0⟩ .pay) 40
  let bhOk :=
    gBh4.power (gBh4.object! bgBear) == 5 &&
    gBh4.hasFirstStrike (gBh4.object! bgBear) &&
    (gBh4.player ⟨0⟩).manaPool.total == 0
  -- Collective Resistance ({1}{G}, Escalate {G}): choose modes [2, 1, 0] -> printed order [0, 1, 2]!
  -- Also test CR 608.2b partial target fizzle (destroy artifact target removed -> enchantment still destroyed)
  -- and full target fizzle (all targets removed -> spell doesn't resolve).
  let gCr0 := addPermanent (addPermanent (addPermanent escMain escArtifact ⟨1⟩ ⟨1⟩) escEnchantment ⟨1⟩ ⟨1⟩) escBear ⟨0⟩ ⟨0⟩
  let crArt := (namedPermanent gCr0 "Esc Relic").id
  let crEnch := (namedPermanent gCr0 "Esc Auraless").id
  let crBear := (namedPermanent gCr0 "Esc Bear").id
  let (gCr1, _) := escCastInHand (withMana gCr0 ⟨0⟩ .green 4) ⟨0⟩ collectiveResistance 0
  let gCr2 := escPickModes gCr1 ⟨0⟩ #[2, 1, 0]
  -- Targets are prompted in printed order (mode 0 artifact, mode 1 enchantment, mode 2 creature):
  let gCr3 := mustApply (mustApply (mustApply gCr2 ⟨0⟩ (.target (.permanent crArt)))
    ⟨0⟩ (.target (.permanent crEnch))) ⟨0⟩ (.target (.permanent crBear))
  let gCr4 := Idle.settle (mustApply gCr3 ⟨0⟩ .pay) 40
  let crOrderOk :=
    !onBattlefield gCr4 "Esc Relic" && !onBattlefield gCr4 "Esc Auraless" &&
    gCr4.hasHexproof (gCr4.object! crBear) && gCr4.hasIndestructible (gCr4.object! crBear) &&
    (gCr4.player ⟨0⟩).manaPool.total == 0
  -- Partial fizzle (exile artifact before resolution; enchantment still dies, bear still gains hexproof):
  let gCrP1 := mustApply gCr3 ⟨0⟩ .pay
  let (gCrP2, _) := gCrP1.move crArt .exile none
  let gCrP3 := Idle.settle gCrP2 40
  let crPartialOk :=
    !onBattlefield gCrP3 "Esc Auraless" && gCrP3.hasHexproof (gCrP3.object! crBear)
  -- Full fizzle (exile all 3 targets before resolution -> Collective Resistance does not resolve):
  let (gCrF1, _) := gCrP1.move crArt .exile none
  let (gCrF2, _) := gCrF1.move crEnch .exile none
  let (gCrF3, _) := gCrF2.move crBear .exile none
  let gCrF4 := Idle.settle gCrF3 40
  let crFullFizzleOk := gCrF4.stack.isEmpty && (gCrF4.player ⟨0⟩).graveyard.size == 1
  -- Savage Alliance ({2}{R}, Escalate {1}): modes 1 & 2 on opponent's Esc Damage Watcher (2/5):
  -- Deals 2 damage then 1 damage (total 3 marked, watcher survives and triggers TWICE -> P1 gains 6 life!).
  let gSa0 := addPermanent escMain escDamageWatcher ⟨1⟩ ⟨1⟩
  let saW := (namedPermanent gSa0 "Esc Damage Watcher").id
  let (gSa1, _) := escCastInHand (withMana gSa0 ⟨0⟩ .red 4) ⟨0⟩ savageAlliance 0
  let gSa2 := escPickModes gSa1 ⟨0⟩ #[1, 2]
  let gSa3 := mustApply (mustApply gSa2 ⟨0⟩ (.target (.permanent saW))) ⟨0⟩ (.target (.player ⟨1⟩))
  let gSa4 := Idle.settle (mustApply gSa3 ⟨0⟩ .pay) 40
  let saOk :=
    onBattlefield gSa4 "Esc Damage Watcher" &&
    (gSa4.object! saW).status.damage == 3 &&
    (gSa4.player ⟨1⟩).life == 26 &&
    (gSa4.player ⟨0⟩).manaPool.total == 0
  -- Non-modal & choose-one-only ignore Escalate (only pay base {R}):
  let (gNm1, _) := escCastInHand (withMana escMain ⟨0⟩ .red 1) ⟨0⟩ escNonModal 0
  let gNm2 := Idle.settle (mustApply gNm1 ⟨0⟩ .pay) 40
  let (gCo1, _) := escCastInHand (withMana escMain ⟨0⟩ .red 1) ⟨0⟩ escChooseOneOnly 0
  let gCo2 := Idle.settle (mustApply (mustApply gCo1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 40
  let ignoreOk :=
    (gNm2.player ⟨0⟩).life == 22 && (gNm2.player ⟨0⟩).manaPool.total == 0 &&
    (gCo2.player ⟨0⟩).life == 22 && (gCo2.player ⟨0⟩).manaPool.total == 0
  bgOk && bhOk && crOrderOk && crPartialOk && crFullFizzleOk && saOk && ignoreOk

#guard
  -- (c) Legacy single-tap (Collective Effort) & single-discard (Collective Brutality) with 1 mode vs 3 modes!
  -- Collective Effort: 1 mode with 0 creatures succeeds; 3 modes taps 2 distinct untapped creatures.
  let gCe10 := addPermanent escMain escEnchantment ⟨1⟩ ⟨1⟩
  let ce1Ench := (namedPermanent gCe10 "Esc Auraless").id
  let (gCe11, _) := escCastInHand (withMana gCe10 ⟨0⟩ .white 3) ⟨0⟩ collectiveEffort 0
  let gCe12 := mustApply (escPickModes gCe11 ⟨0⟩ #[1]) ⟨0⟩ (.target (.permanent ce1Ench))
  let gCe13 := Idle.settle (mustApply gCe12 ⟨0⟩ .pay) 40
  let ce1Ok := !onBattlefield gCe13 "Esc Auraless" && (gCe13.permanentsOf ⟨0⟩).isEmpty
  let gCe0 := addPermanent (addPermanent (addPermanent (addPermanent escMain
    escDragon ⟨1⟩ ⟨1⟩) escEnchantment ⟨1⟩ ⟨1⟩) escBear ⟨0⟩ ⟨0⟩) escManaElf ⟨0⟩ ⟨0⟩
  let ceDrag := (namedPermanent gCe0 "Esc Dragon").id
  let ceEnch := (namedPermanent gCe0 "Esc Auraless").id
  let ceBear := (namedPermanent gCe0 "Esc Bear").id
  let ceElf := (namedPermanent gCe0 "Esc Mana Elf").id
  let (gCe1, _) := escCastInHand (withMana gCe0 ⟨0⟩ .white 3) ⟨0⟩ collectiveEffort 0
  let gCe2 := escPickModes gCe1 ⟨0⟩ #[0, 1, 2]
  let gCe3 := mustApply gCe2 ⟨0⟩ (.choosePermanents #[ceBear, ceElf])
  let gCe4 := mustApply (mustApply (mustApply gCe3 ⟨0⟩ (.target (.permanent ceDrag)))
    ⟨0⟩ (.target (.permanent ceEnch))) ⟨0⟩ (.target (.player ⟨0⟩))
  let gCe5 := Idle.settle (mustApply gCe4 ⟨0⟩ .pay) 40
  let ce3Ok :=
    !onBattlefield gCe5 "Esc Dragon" && !onBattlefield gCe5 "Esc Auraless" &&
    (gCe5.object! ceBear).status.tapped && (gCe5.object! ceElf).status.tapped &&
    (gCe5.object! ceBear).status.counterCount .plusOnePlusOne == 1 &&
    (gCe5.object! ceElf).status.counterCount .plusOnePlusOne == 1
  -- Collective Brutality: 1 mode with empty hand succeeds; 3 modes discards 2 distinct cards!
  let gCb10 := addPermanent escMain escBear ⟨1⟩ ⟨1⟩
  let cb1Bear := (namedPermanent gCb10 "Esc Bear").id
  let (gCb11, _) := escCastInHand (withMana gCb10 ⟨0⟩ .black 2) ⟨0⟩ collectiveBrutality 0
  let gCb12 := mustApply (escPickModes gCb11 ⟨0⟩ #[1]) ⟨0⟩ (.target (.permanent cb1Bear))
  let gCb13 := Idle.settle (mustApply gCb12 ⟨0⟩ .pay) 40
  let cb1Ok := !onBattlefield gCb13 "Esc Bear" && (gCb13.player ⟨0⟩).hand.isEmpty
  let gCb30 := addToHand (addToHand (addToHand gCb10 escRedCard ⟨0⟩) escBlueCard ⟨0⟩) escBear ⟨1⟩
  let cbRed := (handCardNamed gCb30 ⟨0⟩ "Esc Red Filler").id
  let cbBlue := (handCardNamed gCb30 ⟨0⟩ "Esc Blue Filler").id
  let (gCb31, _) := escCastInHand (withMana gCb30 ⟨0⟩ .black 2) ⟨0⟩ collectiveBrutality 0
  let gCb32 := escPickModes gCb31 ⟨0⟩ #[0, 1, 2]
  let gCb33 := mustApply gCb32 ⟨0⟩ (.choosePermanents #[cbRed, cbBlue])
  let gCb34 := mustApply (mustApply (mustApply gCb33 ⟨0⟩ (.target (.player ⟨1⟩)))
    ⟨0⟩ (.target (.permanent cb1Bear))) ⟨0⟩ (.target (.player ⟨1⟩))
  let gCb35 := Idle.settle (mustApply gCb34 ⟨0⟩ .pay) 40
  let cb3Ok :=
    !onBattlefield gCb35 "Esc Bear" &&
    (gCb35.player ⟨1⟩).life == 18 && (gCb35.player ⟨0⟩).life == 22 &&
    (gCb35.player ⟨0⟩).graveyard.size == 3 -- 2 discarded + Collective Brutality
  ce1Ok && ce3Ok && cb1Ok && cb3Ok

-- ============================================================================
-- 3. Complete Non-Mana & Mixed Escalate Costs (1 Mode vs 2 & 3 Modes)
-- ============================================================================

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc escBear ⟨0⟩) escMain
  -- (a) Escalate—Sacrifice a creature:
  -- 1 mode with 0 creatures succeeds!
  let (gS10, _) := escCastInHand (withMana gDeck ⟨0⟩ .green 1) ⟨0⟩ escSacCreature 0
  let gS11 := Idle.settle (mustApply (escPickModes gS10 ⟨0⟩ #[0]) ⟨0⟩ .pay) 40
  let sac1ModeOk := (gS11.player ⟨0⟩).hand.size == 1 && (gS11.player ⟨0⟩).life == 20
  -- 2 modes: tap Esc Mana Elf for {G} during CR 601.2g, then sacrifice it at CR 601.2h!
  let gS20 := addPermanent gDeck escManaElf ⟨0⟩ ⟨0⟩
  let s2Elf := (namedPermanent gS20 "Esc Mana Elf").id
  let (gS21, _) := escCastInHand gS20 ⟨0⟩ escSacCreature 0
  let gS22 := escPickModes gS21 ⟨0⟩ #[0, 1]
  let gS23 := mustApply gS22 ⟨0⟩ (.tapForMana s2Elf (.colored .green))
  let gS24 := mustApply gS23 ⟨0⟩ .pay
  let gS25 := Idle.settle (mustApply gS24 ⟨0⟩ (.choosePermanents #[s2Elf])) 40
  let sac2TapThenSacOk :=
    !onBattlefield gS25 "Esc Mana Elf" &&
    (gS25.player ⟨0⟩).hand.size == 1 && (gS25.player ⟨0⟩).life == 22
  -- 2 modes sacrificing Esc Cast Watcher leaves at CR 601.2h BEFORE CR 601.2i cast triggers!
  let gCw0 := addPermanent gDeck escCastWatcher ⟨0⟩ ⟨0⟩
  let cwId := (namedPermanent gCw0 "Esc Cast Watcher").id
  let (gCw1, _) := escCastInHand (withMana gCw0 ⟨0⟩ .green 1) ⟨0⟩ escSacCreature 0
  let gCw2 := mustApply (escPickModes gCw1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay
  let gCw3 := Idle.settle (mustApply gCw2 ⟨0⟩ (.choosePermanents #[cwId])) 40
  let sacPreCastTrigOk :=
    !onBattlefield gCw3 "Esc Cast Watcher" && (gCw3.player ⟨0⟩).life == 22 -- +2 from mode 1, NOT +5 from watcher!
  -- 3 modes requires sacrificing 2 distinct creatures!
  let gS30 := addPermanent (addPermanent gDeck escBear ⟨0⟩ ⟨0⟩) escManaElf ⟨0⟩ ⟨0⟩
  let s3Bear := (namedPermanent gS30 "Esc Bear").id
  let s3Elf := (namedPermanent gS30 "Esc Mana Elf").id
  let (gS31, _) := escCastInHand (withMana gS30 ⟨0⟩ .green 1) ⟨0⟩ escSacCreature 0
  let gS32 := mustApply (escPickModes gS31 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay
  let gS33 := mustApply gS32 ⟨0⟩ (.choosePermanents #[s3Bear])
  let gS34 := Idle.settle (mustApply gS33 ⟨0⟩ (.choosePermanents #[s3Elf])) 40
  let sac3ModesOk :=
    !onBattlefield gS34 "Esc Bear" && !onBattlefield gS34 "Esc Mana Elf" &&
    (gS34.player ⟨0⟩).hand.size == 1 && (gS34.player ⟨0⟩).life == 22 && (gS34.player ⟨1⟩).life == 18
  sac1ModeOk && sac2TapThenSacOk && sacPreCastTrigOk && sac3ModesOk

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc escBear ⟨0⟩) escMain
  -- (b) Pay 2 life (1 / 2 / 3 modes -> 0 / 2 / 4 life) & Mixed {1}{B}, Pay 2 life (3 modes -> {2}{B}{B} + 4 life)!
  let (gL10, _) := escCastInHand (withMana gDeck ⟨0⟩ .black 1) ⟨0⟩ escPayLife 0
  let gL11 := Idle.settle (mustApply (escPickModes gL10 ⟨0⟩ #[0]) ⟨0⟩ .pay) 40
  let (gL20, _) := escCastInHand (withMana gDeck ⟨0⟩ .black 1) ⟨0⟩ escPayLife 0
  let gL21 := Idle.settle (mustApply (escPickModes gL20 ⟨0⟩ #[0, 2]) ⟨0⟩ .pay) 40
  let (gL30, _) := escCastInHand (withMana gDeck ⟨0⟩ .black 1) ⟨0⟩ escPayLife 0
  let gL31 := Idle.settle (mustApply (escPickModes gL30 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay) 40
  let (gMix0, _) := escCastInHand (withMana gDeck ⟨0⟩ .black 5) ⟨0⟩ escMixedManaLife 0
  let gMix1 := Idle.settle (mustApply (escPickModes gMix0 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay) 40
  let lifeOk :=
    (gL11.player ⟨0⟩).life == 20 && (gL11.player ⟨0⟩).hand.size == 1 &&
    (gL21.player ⟨0⟩).life == 18 && (gL21.player ⟨1⟩).life == 18 &&
    (gL31.player ⟨0⟩).life == 17 && (gL31.player ⟨1⟩).life == 18 && -- 20 - 4 + 1 = 17
    (gMix1.player ⟨0⟩).life == 17 && (gMix1.player ⟨1⟩).life == 18 && (gMix1.player ⟨0⟩).manaPool.total == 0
  -- (c) Multi-count Escalate: Tap two untapped creatures (3 modes -> 4 distinct creatures)
  -- and Discard two cards (2 modes -> 2 distinct cards)!
  let gT4 := [0, 1, 2, 3].foldl (fun acc _ => addPermanent acc escBear ⟨0⟩ ⟨0⟩) gDeck
  let t4Ids := (gT4.permanentsOf ⟨0⟩).map (·.id)
  let (gT41, _) := escCastInHand (withMana gT4 ⟨0⟩ .white 1) ⟨0⟩ escTapTwo 0
  let gT42 := mustApply (escPickModes gT41 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay
  let gT43 := mustApply gT42 ⟨0⟩ (.choosePermanents (t4Ids.extract 0 2))
  let gT44 := Idle.settle (mustApply gT43 ⟨0⟩ (.choosePermanents (t4Ids.extract 2 4))) 40
  let tapTwoOk :=
    t4Ids.all (fun id => (gT44.object! id).status.tapped) &&
    (gT44.player ⟨0⟩).life == 22 && (gT44.player ⟨1⟩).life == 18 && (gT44.player ⟨0⟩).hand.size == 1
  let gD2 := addToHand (addToHand gDeck escRedCard ⟨0⟩) escBlueCard ⟨0⟩
  let d2Ids := #[(handCardNamed gD2 ⟨0⟩ "Esc Red Filler").id, (handCardNamed gD2 ⟨0⟩ "Esc Blue Filler").id]
  let (gD21, _) := escCastInHand (withMana gD2 ⟨0⟩ .black 1) ⟨0⟩ escDiscardTwo 0
  let gD22 := mustApply (escPickModes gD21 ⟨0⟩ #[0, 2]) ⟨0⟩ .pay
  let gD23 := Idle.settle (mustApply gD22 ⟨0⟩ (.choosePermanents d2Ids)) 40
  let discTwoOk :=
    (gD23.player ⟨0⟩).graveyard.size == 3 && (gD23.player ⟨0⟩).hand.size == 1 && (gD23.player ⟨1⟩).life == 18
  -- (d) Discard your hand (CR 701.9a: full hand AND empty hand both work):
  let gDhF := addToHand (addToHand gDeck escRedCard ⟨0⟩) escBlueCard ⟨0⟩
  let (gDhF1, _) := escCastInHand (withMana gDhF ⟨0⟩ .blue 2) ⟨0⟩ escDiscardHand 0
  let gDhF2 := Idle.settle (mustApply (escPickModes gDhF1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let (gDhE1, _) := escCastInHand (withMana gDeck ⟨0⟩ .blue 2) ⟨0⟩ escDiscardHand 0
  let gDhE2 := Idle.settle (mustApply (escPickModes gDhE1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let discHandOk :=
    (gDhF2.player ⟨0⟩).life == 23 && (gDhF2.player ⟨0⟩).hand.size == 2 && (gDhF2.player ⟨0⟩).graveyard.size == 3 &&
    (gDhE2.player ⟨0⟩).life == 23 && (gDhE2.player ⟨0⟩).hand.size == 2 && (gDhE2.player ⟨0⟩).graveyard.size == 1
  lifeOk && tapTwoOk && discTwoOk && discHandOk

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc escBear ⟨0⟩) escMain
  -- (e) Exile GY (3 modes -> 4 cards), Return land, Remove +1/+1 counter, Blight 1, Behold Dragon:
  let gEx0 := [0, 1, 2, 3].foldl (fun acc _ => addToGraveyard acc escRedCard ⟨0⟩) gDeck
  let exIds := (gEx0.player ⟨0⟩).graveyard
  let (gEx1, _) := escCastInHand (withMana gEx0 ⟨0⟩ .black 1) ⟨0⟩ escExileGy 0
  let gEx2 := mustApply (escPickModes gEx1 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay
  let gEx3 := mustApply gEx2 ⟨0⟩ (.choosePermanents (exIds.extract 0 2))
  let gEx4 := Idle.settle (mustApply gEx3 ⟨0⟩ (.choosePermanents (exIds.extract 2 4))) 40
  let exileOk :=
    (gEx4.objects.filter (·.zone == .exile)).size == 4 &&
    (gEx4.player ⟨0⟩).life == 22 && (gEx4.player ⟨1⟩).life == 18 && (gEx4.player ⟨0⟩).hand.size == 1
  let gRet0 := addPermanent gDeck escSwamp ⟨0⟩ ⟨0⟩
  let retLand := (namedPermanent gRet0 "Swamp").id
  let (gRet1, _) := escCastInHand (withMana gRet0 ⟨0⟩ .green 1) ⟨0⟩ escReturnLand 0
  let gRet2 := mustApply (escPickModes gRet1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay
  let gRet3 := Idle.settle (mustApply gRet2 ⟨0⟩ (.choosePermanents #[retLand])) 40
  let retLandOk :=
    !onBattlefield gRet3 "Swamp" && (gRet3.handObjects ⟨0⟩).any (·.name == "Swamp") &&
    (gRet3.player ⟨0⟩).life == 22 && (gRet3.player ⟨0⟩).hand.size == 2
  let gRem0 := addPermanent gDeck escBear ⟨0⟩ ⟨0⟩
  let remBear := (namedPermanent gRem0 "Esc Bear").id
  let gRem0 := gRem0.recordPutCounters remBear .plusOnePlusOne 1 (byPlayer := some ⟨0⟩)
  let (gRem1, _) := escCastInHand (withMana gRem0 ⟨0⟩ .green 1) ⟨0⟩ escRemoveCounter 0
  let gRem2 := mustApply (escPickModes gRem1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay
  let gRem3 := Idle.settle (mustApply gRem2 ⟨0⟩ (.choosePermanents #[remBear])) 40
  let remCtrOk :=
    (gRem3.object! remBear).status.counterCount .plusOnePlusOne == 0 &&
    (gRem3.player ⟨0⟩).life == 22 && (gRem3.player ⟨0⟩).hand.size == 1
  let gBl0 := addPermanent gDeck escBear ⟨0⟩ ⟨0⟩
  let blBear := (namedPermanent gBl0 "Esc Bear").id
  let (gBl1, _) := escCastInHand (withMana gBl0 ⟨0⟩ .black 1) ⟨0⟩ escBlightOne 0
  let gBl2 := mustApply (escPickModes gBl1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay
  let gBl3 := Idle.settle (mustApply gBl2 ⟨0⟩ (.choosePermanents #[blBear])) 40
  let blightOk :=
    (gBl3.object! blBear).status.counterCount .minusOneMinusOne == 1 &&
    (gBl3.player ⟨1⟩).life == 18 && (gBl3.player ⟨0⟩).hand.size == 1
  let gBeh0 := addPermanent gDeck escDragon ⟨0⟩ ⟨0⟩
  let (gBeh1, _) := escCastInHand (withMana gBeh0 ⟨0⟩ .red 1) ⟨0⟩ escBeholdDragon 0
  let gBeh2 := Idle.settle (mustApply (escPickModes gBeh1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let beholdOk :=
    onBattlefield gBeh2 "Esc Dragon" && (gBeh2.player ⟨1⟩).life == 18 && (gBeh2.player ⟨0⟩).hand.size == 1
  exileOk && retLandOk && remCtrOk && blightOk && beholdOk

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc escBear ⟨0⟩) escMain
  -- (f) Have opponent gain life, Poison counter (3 modes -> 2 poison), Energy {E}{E} (3 modes -> 4 {E}),
  -- Waterbend {2}, Forage (Food), Mixed {1} + Discard, {0}, Hybrid {R/G}, Phyrexian {B/P}!
  let (gOg1, _) := escCastInHand (withMana gDeck ⟨0⟩ .white 1) ⟨0⟩ escOppGainLife 0
  let gOg2 := Idle.settle (mustApply (escPickModes gOg1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let oppGainOk := (gOg2.player ⟨1⟩).life == 23 && (gOg2.player ⟨0⟩).life == 24 && (gOg2.player ⟨0⟩).hand.size == 1
  let (gPoi1, _) := escCastInHand (withMana gDeck ⟨0⟩ .black 1) ⟨0⟩ escPoison 0
  let gPoi2 := Idle.settle (mustApply (escPickModes gPoi1 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay) 40
  let poisonOk :=
    (gPoi2.player ⟨0⟩).poison == 2 && (gPoi2.player ⟨0⟩).life == 22 && (gPoi2.player ⟨1⟩).life == 18
  let gEn0 := gDeck.addPlayerCounters ⟨0⟩ .energy 4
  let (gEn1, _) := escCastInHand (withMana gEn0 ⟨0⟩ .red 1) ⟨0⟩ escEnergy 0
  let gEn2 := Idle.settle (mustApply (escPickModes gEn1 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay) 40
  let energyOk :=
    (gEn2.player ⟨0⟩).counterCount .energy == 0 && (gEn2.player ⟨0⟩).life == 22 && (gEn2.player ⟨1⟩).life == 18
  -- Waterbend {2}: P0 has only {U} mana + 2 untapped creatures -> taps 2 creatures for waterbend {2}!
  let gWb0 := addPermanent (addPermanent gDeck escBear ⟨0⟩ ⟨0⟩) escManaElf ⟨0⟩ ⟨0⟩
  let wbBear := (namedPermanent gWb0 "Esc Bear").id
  let wbElf := (namedPermanent gWb0 "Esc Mana Elf").id
  let (gWb1, _) := escCastInHand (withMana gWb0 ⟨0⟩ .blue 1) ⟨0⟩ escWaterbend 0
  let gWb2 := escPickModes gWb1 ⟨0⟩ #[0, 1]
  let gWb3 := mustApply gWb2 ⟨0⟩ (.choosePermanents #[wbBear, wbElf])
  let gWb4 := Idle.settle (mustApply gWb3 ⟨0⟩ .pay) 40
  let waterbendOk :=
    (gWb4.object! wbBear).status.tapped && (gWb4.object! wbElf).status.tapped &&
    (gWb4.player ⟨0⟩).life == 22 && (gWb4.player ⟨0⟩).hand.size == 1
  -- Forage: sacrifices Food artifact!
  let gFg0 := addPermanent gDeck escFood ⟨0⟩ ⟨0⟩
  let fgId := (namedPermanent gFg0 "Esc Food Artifact").id
  let (gFg1, _) := escCastInHand (withMana gFg0 ⟨0⟩ .green 1) ⟨0⟩ escForage 0
  let gFg2 := mustApply (escPickModes gFg1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay
  let gFg3 := Idle.settle (mustApply gFg2 ⟨0⟩ (.choosePermanents #[fgId])) 40
  let forageOk :=
    !onBattlefield gFg3 "Esc Food Artifact" && (gFg3.player ⟨0⟩).life == 23 && (gFg3.player ⟨0⟩).hand.size == 1
  -- Mixed {1}, Discard a card: pays {1}{R} (2 red mana) AND discards Esc Red Filler!
  let gMd0 := addToHand gDeck escRedCard ⟨0⟩
  let mdCard := (handCardNamed gMd0 ⟨0⟩ "Esc Red Filler").id
  let (gMd1, _) := escCastInHand (withMana gMd0 ⟨0⟩ .red 2) ⟨0⟩ escMixedManaDiscard 0
  let gMd2 := mustApply (escPickModes gMd1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay
  let gMd3 := Idle.settle (mustApply gMd2 ⟨0⟩ (.choosePermanents #[mdCard])) 40
  let mixedDiscOk :=
    (gMd3.player ⟨0⟩).manaPool.total == 0 && (gMd3.player ⟨0⟩).graveyard.size == 2 &&
    (gMd3.player ⟨1⟩).life == 18 && (gMd3.player ⟨0⟩).hand.size == 1
  -- {0}, Hybrid {R/G} paid with {G}, and Phyrexian {B/P} paid with 2 life!
  let (gZ1, _) := escCastInHand (withMana gDeck ⟨0⟩ .red 1) ⟨0⟩ escZeroCost 0
  let gZ2 := Idle.settle (mustApply (escPickModes gZ1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let (gH1, _) := escCastInHand (withMana (withMana gDeck ⟨0⟩ .red 1) ⟨0⟩ .green 1) ⟨0⟩ escHybrid 0
  let gH2 := Idle.settle (mustApply (escPickModes gH1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let (gP1, _) := escCastInHand (withMana gDeck ⟨0⟩ .black 1) ⟨0⟩ escPhyrexian 0
  let gP2 := escPickModes gP1 ⟨0⟩ #[0, 1]
  -- Pay Phyrexian {B/P} with 2 life (`accept` on Phyrexian life prompt):
  let gP3 := if (match gP2.pending with | .resolutionChoice _ (.chooseBool ..) => true | _ => false)
             then mustApply gP2 ⟨0⟩ .accept else gP2
  let gP4 := Idle.settle (mustApply gP3 ⟨0⟩ .pay) 40
  let specialManaOk :=
    (gZ2.player ⟨0⟩).manaPool.total == 0 && (gZ2.player ⟨1⟩).life == 19 &&
    (gH2.player ⟨0⟩).manaPool.total == 0 && (gH2.player ⟨1⟩).life == 19 &&
    (gP4.player ⟨0⟩).life == 18 && (gP4.player ⟨0⟩).manaPool.total == 0 && (gP4.player ⟨1⟩).life == 19
  oppGainOk && poisonOk && energyOk && waterbendOk && forageOk && mixedDiscOk && specialManaOk

-- ============================================================================
-- 4. {X} in Escalate Costs & CR 601.2h Phase-2 Library-Move Ordering
-- ============================================================================

#guard
  let gDeck := [0, 1, 2, 3, 4, 5].foldl (fun acc _ => addToLibraryTop acc escBear ⟨0⟩) escMain
  -- (a) Escalate {X} (no {X} in printed cost):
  -- 1 mode skips `.chooseX` (X treated as 0, only pays {U});
  -- 3 modes (`extra = 2`) opens `.chooseX`, choosing X = 2 pays {U} + {2} + {2} = 5 mana!
  let (gX10, _) := escCastInHand (withMana gDeck ⟨0⟩ .blue 1) ⟨0⟩ escXMana 0
  let gX11 := escPickModes gX10 ⟨0⟩ #[1]
  let x1SkipsChooseX := gX11.pending == .activateManaAbilities ⟨0⟩
  let gX12 := Idle.settle (mustApply gX11 ⟨0⟩ .pay) 40
  let (gX30, _) := escCastInHand (withMana gDeck ⟨0⟩ .blue 5) ⟨0⟩ escXMana 0
  let gX31 := escPickModes gX30 ⟨0⟩ #[0, 1, 2]
  let x3OpensChooseX := gX31.pending == .chooseX ⟨0⟩
  let gX32 := Idle.settle (mustApply (mustApply gX31 ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let xManaOk :=
    x1SkipsChooseX && (gX12.player ⟨0⟩).life == 20 && (gX12.player ⟨0⟩).manaPool.total == 0 &&
    x3OpensChooseX && (gX32.player ⟨0⟩).manaPool.total == 0 &&
    (gX32.player ⟨0⟩).hand.size == 2 && (gX32.player ⟨0⟩).life == 22 && (gX32.player ⟨1⟩).life == 18
  -- (b) Escalate—Pay X life (2 modes, X = 2 -> pays 2 life; X = 0 -> pays 0 life):
  let (gXl0, _) := escCastInHand (withMana gDeck ⟨0⟩ .black 1) ⟨0⟩ escXLife 0
  let gXl1 := Idle.settle (mustApply (mustApply (escPickModes gXl0 ⟨0⟩ #[0, 1]) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let (gXlZ0, _) := escCastInHand (withMana gDeck ⟨0⟩ .black 1) ⟨0⟩ escXLife 0
  let gXlZ1 := Idle.settle (mustApply (mustApply (escPickModes gXlZ0 ⟨0⟩ #[0, 1]) ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay) 40
  let xLifeOk :=
    (gXl1.player ⟨0⟩).life == 18 && (gXl1.player ⟨1⟩).life == 18 && (gXl1.player ⟨0⟩).hand.size == 2 &&
    (gXlZ1.player ⟨0⟩).life == 20 && (gXlZ1.player ⟨1⟩).life == 20 && (gXlZ1.player ⟨0⟩).hand.size == 0
  -- (c) Escalate—Sacrifice X creatures (2 modes, X = 2 -> sacrifices 2 creatures):
  let gXs0 := addPermanent (addPermanent gDeck escBear ⟨0⟩ ⟨0⟩) escManaElf ⟨0⟩ ⟨0⟩
  let xsIds := (gXs0.permanentsOf ⟨0⟩).map (·.id)
  let (gXs1, _) := escCastInHand (withMana gXs0 ⟨0⟩ .green 1) ⟨0⟩ escXSac 0
  let gXs2 := mustApply (mustApply (escPickModes gXs1 ⟨0⟩ #[0, 1]) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gXs3 := Idle.settle (mustApply gXs2 ⟨0⟩ (.choosePermanents xsIds)) 40
  let xSacOk :=
    (gXs3.permanentsOf ⟨0⟩).isEmpty && (gXs3.player ⟨0⟩).hand.size == 1 && (gXs3.player ⟨1⟩).life == 18
  -- (d) Printed {X}{R} + Escalate {X}: single `.chooseX` (X = 2) -> {2}{R} + {2} = 5 mana!
  let (gBx0, _) := escCastInHand (withMana gDeck ⟨0⟩ .red 5) ⟨0⟩ escBaseXAndEscX 0
  let gBx1 := mustApply gBx0 ⟨0⟩ (.chooseX 2)
  let gBx2 := Idle.settle (mustApply (escPickModes gBx1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let baseXOk :=
    (gBx2.player ⟨0⟩).manaPool.total == 0 && (gBx2.player ⟨0⟩).life == 22 && (gBx2.player ⟨1⟩).life == 18
  -- (d2) CR 107.3b: Printed {X}{R} + Escalate {X} cast via `withoutManaCost` locks X = 0 (no `.chooseX`),
  -- pays {0} total even for 2 modes, and resolves with X = 0!
  let (gBxF0, bxFObj) := gDeck.allocObject escBaseXAndEscX ⟨0⟩ .exile
  let bxFId := bxFObj.id
  let gBxF1 := gBxF0.createEffect (.permission (some ⟨0⟩) (.playFromExile bxFId { player := ⟨0⟩, withoutManaCost := true }) .untilEndOfTurn)
  let gBxF2 := mustApply gBxF1 ⟨0⟩ (.cast bxFId)
  let bxFSp := (gBxF2.proposedSpell.map (·.spellId)).getD bxFId
  let gBxF3 := escPickModes gBxF2 ⟨0⟩ #[0, 1]
  let gBxF4 := Idle.settle gBxF3 40
  let baseXFreeZeroOk :=
    gBxF2.pending == .chooseMode ⟨0⟩ &&
    gBxF2.chosenXOf? bxFSp == some 0 &&
    gBxF3.pending != .chooseX ⟨0⟩ &&
    (gBxF4.player ⟨0⟩).life == 20 && (gBxF4.player ⟨1⟩).life == 20
  -- (d3) CR 107.3b: Printed {X}{R} + Escalate {X} + Flashback {R} (no {X}) locks X = 0 (pays {R} only),
  -- whereas Printed {X}{R} + Escalate {X} + Flashback {X}{R} opens `.chooseX` (X = 2 -> pays {4}{R})!
  let escBaseXFbNoX : CardDef :=
    { escBaseXAndEscX with
      name := "Esc Base X Flashback R"
      keywords := escBaseXAndEscX.keywords.push (.flashback (CostSpec.ofMana (ManaCost.ofColor .red))) }
  let gFbNoX0 := addToGraveyard (withMana gDeck ⟨0⟩ .red 1) escBaseXFbNoX ⟨0⟩
  let fbNoXId := (namedGraveyardCard gFbNoX0 ⟨0⟩ "Esc Base X Flashback R").id
  let gFbNoX1 := mustApply gFbNoX0 ⟨0⟩ (.cast fbNoXId)
  let gFbNoX2 := escPickModes gFbNoX1 ⟨0⟩ #[0, 1]
  let gFbNoX3 := Idle.settle (mustApply gFbNoX2 ⟨0⟩ .pay) 40
  let escBaseXFbWithX : CardDef :=
    { escBaseXAndEscX with
      name := "Esc Base X Flashback XR"
      keywords := escBaseXAndEscX.keywords.push (.flashback (CostSpec.ofMana { symbols := #[.x, .colored .red] })) }
  let gFbWX0 := addToGraveyard (withMana gDeck ⟨0⟩ .red 5) escBaseXFbWithX ⟨0⟩
  let fbWXId := (namedGraveyardCard gFbWX0 ⟨0⟩ "Esc Base X Flashback XR").id
  let gFbWX1 := mustApply gFbWX0 ⟨0⟩ (.cast fbWXId)
  let gFbWX2 := mustApply gFbWX1 ⟨0⟩ (.chooseX 2)
  let gFbWX3 := Idle.settle (mustApply (escPickModes gFbWX2 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let baseXFbOk :=
    gFbNoX1.pending == .chooseMode ⟨0⟩ &&
    gFbNoX2.pending == .activateManaAbilities ⟨0⟩ &&
    (gFbNoX3.player ⟨0⟩).manaPool.total == 0 &&
    (gFbNoX3.player ⟨0⟩).life == 20 && (gFbNoX3.player ⟨1⟩).life == 20 &&
    gFbWX1.pending == .chooseX ⟨0⟩ &&
    (gFbWX3.player ⟨0⟩).manaPool.total == 0 &&
    (gFbWX3.player ⟨0⟩).life == 22 && (gFbWX3.player ⟨1⟩).life == 18
  -- (d4) CR 107.3b mid-proposal reset: Printed {X}{B} + Escalate—Pay X life + Spectacle {B}:
  -- Announcing X = 3 then choosing 2 modes commits 3 life, then accepting Spectacle {B} resets X = 0
  -- AND resets `escalatePayLife` / `payLife` back to 0!
  let escBaseXLifeSpec : CardDef :=
    { escXLife with
      name := "Esc Base X Life Spectacle"
      manaCost := { symbols := #[.x, .colored .black] }
      keywords := escXLife.keywords.push (.spectacle (CostSpec.ofMana (ManaCost.ofColor .black))) }
  let gSpX0 := gDeck.record (GameEvent.life gDeck.turnNumber ⟨1⟩ 1 false false false (.gameRule .spellCast))
  let (gSpX1, spXId) := escCastInHand (withMana gSpX0 ⟨0⟩ .black 1) ⟨0⟩ escBaseXLifeSpec 0
  let gSpX2 := mustApply gSpX1 ⟨0⟩ (.chooseX 3)
  let gSpX3 := escPickModes gSpX2 ⟨0⟩ #[0, 1]
  let gSpX4 := mustApply gSpX3 ⟨0⟩ (.announceAlternativeCast true)
  let gSpX5 := Idle.settle (mustApply gSpX4 ⟨0⟩ .pay) 40
  let baseXSpecResetOk :=
    gSpX4.chosenXOf? spXId == some 0 &&
    (gSpX4.proposedSpell.map (·.escalatePayLife)) == some 0 &&
    (gSpX4.proposedSpell.map (·.payLife)) == some 0 &&
    (gSpX5.player ⟨0⟩).life == 20 && (gSpX5.player ⟨1⟩).life == 19 &&
    (gSpX5.player ⟨0⟩).hand.size == 0 && (gSpX5.player ⟨0⟩).manaPool.total == 0
  -- (d5) CR 107.3a (no {X} in printed mana cost): {U} + Escalate {X} cast via `withoutManaCost`
  -- STILL opens `.chooseX` for 2 modes (CR 107.3b does NOT apply!) and pays {2} for X = 2!
  let (gNoMX0, noMXObj) := (withMana gDeck ⟨0⟩ .blue 2).allocObject escXMana ⟨0⟩ .exile
  let noMXId := noMXObj.id
  let gNoMX1 := gNoMX0.createEffect (.permission (some ⟨0⟩) (.playFromExile noMXId { player := ⟨0⟩, withoutManaCost := true }) .untilEndOfTurn)
  let gNoMX2 := escPickModes (mustApply gNoMX1 ⟨0⟩ (.cast noMXId)) ⟨0⟩ #[0, 1]
  let gNoMX3 := Idle.settle (mustApply (mustApply gNoMX2 ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let noManaXStillChoosesOk :=
    gNoMX2.pending == .chooseX ⟨0⟩ &&
    (gNoMX3.player ⟨0⟩).manaPool.total == 0 &&
    (gNoMX3.player ⟨0⟩).hand.size == 2 && (gNoMX3.player ⟨0⟩).life == 22
  -- (d6) CR 107.3b: Printed {X}{R} + Entwine {X} cast via `withoutManaCost` locks X = 0 (no `.chooseX`)!
  let escBaseXEntwineX : CardDef :=
    fromOracle [
      "Esc Base X Entwine X",
      "{X}{R}",
      "Sorcery",
      "Entwine {X}",
      "Choose one —",
      "• You gain X life.",
      "• Each opponent loses X life."
    ]
  let (gEntX0, entXObj) := gDeck.allocObject escBaseXEntwineX ⟨0⟩ .exile
  let entXId := entXObj.id
  let gEntX1 := gEntX0.createEffect (.permission (some ⟨0⟩) (.playFromExile entXId { player := ⟨0⟩, withoutManaCost := true }) .untilEndOfTurn)
  let gEntX2 := mustApply gEntX1 ⟨0⟩ (.cast entXId)
  let gEntX3 := Idle.settle (mustApply gEntX2 ⟨0⟩ .accept) 40
  let baseXEntwineZeroOk :=
    gEntX2.pending != .chooseX ⟨0⟩ &&
    (gEntX3.player ⟨0⟩).life == 20 && (gEntX3.player ⟨1⟩).life == 20
  xManaOk && xLifeOk && xSacOk && baseXOk && baseXFreeZeroOk && baseXFbOk &&
    baseXSpecResetOk && noManaXStillChoosesOk && baseXEntwineZeroOk

#guard
  -- (e) Escalate—Mill two cards (CR 701.17b) & CR 601.2h two-phase sacrifice-before-mill!
  let gEmpty := escClearLibrary escMain ⟨0⟩
  -- 1 mode on empty library: 0 mill, resolves mode 1 (+2 life) cleanly!
  let (gM10, _) := escCastInHand (withMana gEmpty ⟨0⟩ .blue 1) ⟨0⟩ escMillTwo 0
  let gM11 := Idle.settle (mustApply (escPickModes gM10 ⟨0⟩ #[1]) ⟨0⟩ .pay) 40
  -- 3 modes on 5-card library: mills 4 cards (2 + 2) and draws 1!
  let gLib5 := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc escBear ⟨0⟩) gEmpty
  let (gM30, _) := escCastInHand (withMana gLib5 ⟨0⟩ .blue 1) ⟨0⟩ escMillTwo 0
  let gM31 := Idle.settle (mustApply (escPickModes gM30 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay) 40
  -- 3 modes on 3-card library (needs 4): reverses cleanly under CR 701.17b / 734.1!
  let gLib3 := [0, 1, 2].foldl (fun acc _ => addToLibraryTop acc escBear ⟨0⟩) gEmpty
  let (gMs0, _) := escCastInHand (withMana gLib3 ⟨0⟩ .blue 1) ⟨0⟩ escMillTwo 0
  let gMs1 := mustApply (escPickModes gMs0 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay
  let millBasicOk :=
    (gM11.player ⟨0⟩).life == 22 && !gM11.over &&
    (gM31.player ⟨0⟩).library.size == 0 && (gM31.player ⟨0⟩).hand.size == 1 &&
    (gM31.player ⟨0⟩).graveyard.size == 5 && (gM31.player ⟨0⟩).life == 22 && (gM31.player ⟨1⟩).life == 18 &&
    gMs1.stack.isEmpty && (gMs1.player ⟨0⟩).library.size == 3 &&
    (gMs1.handObjects ⟨0⟩).any (·.name == "Esc Mill Two Modal")
  -- CR 601.2h two-phase: `Escalate—Mill two cards` + `Escalate—Sacrifice a land` (2 modes) with
  -- 1 card in library + Esc Nexus Swamp + Rest in Peace:
  -- Sacrifice runs FIRST while library still has 1 card, pausing at `.chooseReplacement`.
  -- Exile branch -> library stays 1 < 2 -> CR 734.1 reversal; Shuffle branch -> library grows 1 -> 2 -> succeeds!
  let gLib1 := addToLibraryTop gEmpty escBear ⟨0⟩
  let gPh0 := addPermanent (addPermanent gLib1 escRestInPeace ⟨1⟩ ⟨1⟩) escShuffleSwamp ⟨0⟩ ⟨0⟩
  let phLand := (namedPermanent gPh0 "Esc Nexus Swamp").id
  let (gPh1, _) := escCastInHand (withMana gPh0 ⟨0⟩ .red 1) ⟨0⟩ escMillTwoAndSacLand 0
  let gPh2 := mustApply (escPickModes gPh1 ⟨0⟩ #[1, 2]) ⟨0⟩ .pay
  let gPhPause := mustApply gPh2 ⟨0⟩ (.choosePermanents #[phLand])
  let twoPhaseOk :=
    (gPh2.player ⟨0⟩).library.size == 1 &&
    match gPhPause.pending with
    | .chooseReplacement p choices =>
      let exOpt? := choices.find? (fun c => c.kind == .exileAllGraveyard)
      let shOpt? := choices.find? (fun c => c.kind == .shuffleIntoLibraryInsteadOfGraveyard)
      match exOpt?, shOpt? with
      | some exId, some shId =>
        let gEx := Idle.settle (mustApply gPhPause p (.chooseReplacement exId)) 40
        let gSh := Idle.settle (mustApply gPhPause p (.chooseReplacement shId)) 40
        gEx.stack.isEmpty && (gEx.player ⟨0⟩).library.size == 1 &&
        onBattlefield gEx "Esc Nexus Swamp" &&
        (gEx.handObjects ⟨0⟩).any (·.name == "Esc Mill Two Sac Land") &&
        gSh.stack.isEmpty && !onBattlefield gSh "Esc Nexus Swamp" &&
        (gSh.player ⟨0⟩).life == 22 && (gSh.player ⟨1⟩).life == 18 && !gSh.over
      | _, _ => false
    | _ => false
  millBasicOk && twoPhaseOk

-- ============================================================================
-- 5. Cumulative Escalate (CR 113.2c), CR 601.2f Modifiers, CR 118.9d Alt Costs,
--    Entwine + Escalate, & CR 707.10 Stack Copies
-- ============================================================================

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc escBear ⟨0⟩) escMain
  -- (a) Two identical `Escalate {1}` instances: 2 modes adds {2} (total 3), 3 modes adds {4} (total 5)!
  let (gD20, _) := escCastInHand (withMana gDeck ⟨0⟩ .red 3) ⟨0⟩ escDualIdentical 0
  let gD21 := Idle.settle (mustApply (escPickModes gD20 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let (gD30, _) := escCastInHand (withMana gDeck ⟨0⟩ .red 5) ⟨0⟩ escDualIdentical 0
  let gD31 := Idle.settle (mustApply (escPickModes gD30 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay) 40
  let dualIdOk :=
    (gD21.player ⟨0⟩).manaPool.total == 0 && (gD21.player ⟨0⟩).hand.size == 1 && (gD21.player ⟨0⟩).life == 22 &&
    (gD31.player ⟨0⟩).manaPool.total == 0 && (gD31.player ⟨0⟩).hand.size == 1 &&
    (gD31.player ⟨0⟩).life == 22 && (gD31.player ⟨1⟩).life == 18
  -- (b) Two distinct instances: `Escalate {1}` + `Escalate—Sacrifice a creature` (3 modes -> +{2} & 2 sacs)!
  let gMs0 := addPermanent (addPermanent gDeck escBear ⟨0⟩ ⟨0⟩) escManaElf ⟨0⟩ ⟨0⟩
  let msBear := (namedPermanent gMs0 "Esc Bear").id
  let msElf := (namedPermanent gMs0 "Esc Mana Elf").id
  let (gMs1, _) := escCastInHand (withMana gMs0 ⟨0⟩ .red 3) ⟨0⟩ escDualManaAndSac 0
  let gMs2 := mustApply (escPickModes gMs1 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay
  let gMs3 := mustApply gMs2 ⟨0⟩ (.choosePermanents #[msBear])
  let gMs4 := Idle.settle (mustApply gMs3 ⟨0⟩ (.choosePermanents #[msElf])) 40
  let dualManaSacOk :=
    (gMs4.player ⟨0⟩).manaPool.total == 0 && (gMs4.permanentsOf ⟨0⟩).isEmpty &&
    (gMs4.player ⟨0⟩).hand.size == 1 && (gMs4.player ⟨0⟩).life == 22 && (gMs4.player ⟨1⟩).life == 18
  -- (c) Two distinct non-mana instances: `Escalate—Tap an untapped creature` + `Escalate—Discard a card`
  -- (previously broken because legacy tap set `escalateAnnounced = true` and skipped discard!):
  let gTd0 := addToHand (addPermanent gDeck escBear ⟨0⟩ ⟨0⟩) escRedCard ⟨0⟩
  let tdBear := (namedPermanent gTd0 "Esc Bear").id
  let tdCard := (handCardNamed gTd0 ⟨0⟩ "Esc Red Filler").id
  let (gTd1, _) := escCastInHand (withMana gTd0 ⟨0⟩ .red 1) ⟨0⟩ escDualTapAndDiscard 0
  let gTd2 := mustApply (escPickModes gTd1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay
  let gTd3 := mustApply gTd2 ⟨0⟩ (.choosePermanents #[tdBear])
  let gTd4 := Idle.settle (mustApply gTd3 ⟨0⟩ (.choosePermanents #[tdCard])) 40
  let dualTapDiscOk :=
    (gTd4.object! tdBear).status.tapped && (gTd4.player ⟨0⟩).graveyard.size == 2 &&
    (gTd4.player ⟨0⟩).hand.size == 1 && (gTd4.player ⟨0⟩).life == 22
  -- (d) CR 601.2f cost reduction & increase:
  -- Blessed Alliance ({1}{W} + Escalate {2} = {3}{W} for 2 modes):
  -- With Esc Cost Reducer (-{1}) -> {2}{W} (3 white mana suffices!);
  -- With Esc Taxer (+{1}) -> {4}{W} (4 white mana reverses, 5 white mana succeeds!).
  -- Collective Resistance ({1}{G} + Escalate {G} = {1}{G}{G} for 2 modes) with Reducer (-{1}) -> {G}{G} (colored {G} preserved!).
  let gRed0 := addPermanent (addPermanent gDeck escCostReducer ⟨0⟩ ⟨0⟩) escBear ⟨1⟩ ⟨1⟩
  let rBear := (namedPermanent gRed0 "Esc Bear").id
  let (gRed1, _) := escCastInHand (withMana gRed0 ⟨0⟩ .white 3) ⟨0⟩ escBlessedAlliance 0
  let gRed2 := mustApply (mustApply (escPickModes gRed1 ⟨0⟩ #[0, 1]) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.permanent rBear))
  let gRed2 := if gRed2.pending == .chooseTargets ⟨0⟩ then mustApply gRed2 ⟨0⟩ .decline else gRed2
  let gRed3 := Idle.settle (mustApply gRed2 ⟨0⟩ .pay) 40
  let gTax0 := addPermanent (addPermanent gDeck escTaxer ⟨1⟩ ⟨1⟩) escBear ⟨1⟩ ⟨1⟩
  let tBear := (namedPermanent gTax0 "Esc Bear").id
  let (gTaxF1, _) := escCastInHand (withMana gTax0 ⟨0⟩ .white 4) ⟨0⟩ escBlessedAlliance 0
  let gTaxF2 := mustApply (mustApply (escPickModes gTaxF1 ⟨0⟩ #[0, 1]) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.permanent tBear))
  let gTaxF2 := if gTaxF2.pending == .chooseTargets ⟨0⟩ then mustApply gTaxF2 ⟨0⟩ .decline else gTaxF2
  let gTaxF3 := mustApply gTaxF2 ⟨0⟩ .pay
  let gCrR0 := addPermanent (addPermanent (addPermanent gDeck escCostReducer ⟨0⟩ ⟨0⟩) escArtifact ⟨1⟩ ⟨1⟩) escEnchantment ⟨1⟩ ⟨1⟩
  let crRArt := (namedPermanent gCrR0 "Esc Relic").id
  let crREnch := (namedPermanent gCrR0 "Esc Auraless").id
  let (gCrR1, _) := escCastInHand (withMana gCrR0 ⟨0⟩ .green 2) ⟨0⟩ collectiveResistance 0
  let gCrR2 := mustApply (mustApply (escPickModes gCrR1 ⟨0⟩ #[0, 1]) ⟨0⟩ (.target (.permanent crRArt))) ⟨0⟩ (.target (.permanent crREnch))
  let gCrR3 := Idle.settle (mustApply gCrR2 ⟨0⟩ .pay) 40
  let costModOk :=
    (gRed3.player ⟨0⟩).life == 24 && (gRed3.player ⟨0⟩).manaPool.total == 0 &&
    gTaxF3.stack.isEmpty && (gTaxF3.handObjects ⟨0⟩).any (·.name == "Blessed Alliance") &&
    !onBattlefield gCrR3 "Esc Relic" && !onBattlefield gCrR3 "Esc Auraless" && (gCrR3.player ⟨0⟩).manaPool.total == 0
  dualIdOk && dualManaSacOk && dualTapDiscOk && costModOk

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc escBear ⟨0⟩) escMain
  -- (e) CR 118.9d alternative costs + Escalate:
  -- (e1) Casting without paying mana cost (`PlayPermission.withoutManaCost`) STILL pays mana Escalate
  -- (Blessed Alliance 2 modes -> pays {2}, NOT {3}{W}!) AND STILL pays non-mana Escalate (sacrifice creature)!
  let gFree0 := addPermanent gDeck escBear ⟨1⟩ ⟨1⟩
  let fBear := (namedPermanent gFree0 "Esc Bear").id
  let (gFree1, fBaObj) := gFree0.allocObject escBlessedAlliance ⟨0⟩ .exile
  let fBaId := fBaObj.id
  let gFree1 := gFree1.addMana ⟨0⟩ .colorless 2
  let gFree2 := gFree1.createEffect (.permission (some ⟨0⟩) (.playFromExile fBaId { player := ⟨0⟩, withoutManaCost := true }) .untilEndOfTurn)
  let gFree3 := mustApply gFree2 ⟨0⟩ (.cast fBaId)
  let gFree4 := mustApply (mustApply (escPickModes gFree3 ⟨0⟩ #[0, 1]) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.permanent fBear))
  let gFree4 := if gFree4.pending == .chooseTargets ⟨0⟩ then mustApply gFree4 ⟨0⟩ .decline else gFree4
  let gFree5 := Idle.settle (mustApply gFree4 ⟨0⟩ .pay) 40
  let freeManaEscOk := (gFree5.player ⟨0⟩).life == 24 && (gFree5.player ⟨0⟩).manaPool.total == 0
  let gFreeSacBase := addPermanent gDeck escBear ⟨0⟩ ⟨0⟩
  let fSacBear := (namedPermanent gFreeSacBase "Esc Bear").id
  let (gFreeSac0, fSacObj) := gFreeSacBase.allocObject escSacCreature ⟨0⟩ .exile
  let fSacId := fSacObj.id
  let gFreeSac1 := gFreeSac0.createEffect (.permission (some ⟨0⟩) (.playFromExile fSacId { player := ⟨0⟩, withoutManaCost := true }) .untilEndOfTurn)
  let gFreeSac2 := escPickModes (mustApply gFreeSac1 ⟨0⟩ (.cast fSacId)) ⟨0⟩ #[0, 1]
  -- Base mana is {0} and no payLife, so goes straight to sacrifice cost pick!
  let gFreeSac3 := Idle.settle (mustApply gFreeSac2 ⟨0⟩ (.choosePermanents #[fSacBear])) 40
  let freeSacEscOk :=
    !onBattlefield gFreeSac3 "Esc Bear" && (gFreeSac3.player ⟨0⟩).hand.size == 1 && (gFreeSac3.player ⟨0⟩).life == 22
  -- (e2) Flashback + Escalate—Pay 2 life (exiles on resolution, pays {B} + 2 life!):
  let gFb0 := addToGraveyard (withMana gDeck ⟨0⟩ .black 1) escFlashback ⟨0⟩
  let fbId := (namedGraveyardCard gFb0 ⟨0⟩ "Esc Flashback Modal").id
  let gFb1 := mustApply gFb0 ⟨0⟩ (.cast fbId)
  let gFb2 := Idle.settle (mustApply (escPickModes gFb1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let fbOk :=
    (gFb2.objects.filter (fun o => o.zone == .exile && o.name == "Esc Flashback Modal")).size == 1 &&
    (gFb2.player ⟨0⟩).life == 18 && (gFb2.player ⟨1⟩).life == 18 && (gFb2.player ⟨0⟩).hand.size == 1
  -- (e3) Spectacle ({B}, Pay 2 life) + Escalate—Pay 2 life = 4 total life paid (must NOT clobber escalatePayLife!):
  let gSp0 := gDeck.record (GameEvent.life gDeck.turnNumber ⟨1⟩ 1 false false false (.gameRule .spellCast))
  let (gSp1, _) := escCastInHand (withMana gSp0 ⟨0⟩ .black 1) ⟨0⟩ escSpectacleLife 0
  let gSp2 := escPickModes gSp1 ⟨0⟩ #[0, 1]
  let gSp3 := mustApply gSp2 ⟨0⟩ (.announceAlternativeCast true)
  let gSp4 := Idle.settle (mustApply gSp3 ⟨0⟩ .pay) 40
  let specLifeOk :=
    (gSp4.player ⟨0⟩).life == 16 && (gSp4.player ⟨1⟩).life == 17 && (gSp4.player ⟨0⟩).hand.size == 1
  -- (e4) Escape ({B}, Exile 2 other GY cards) + Escalate—Exile 2 GY cards = 4 disjoint GY cards!
  let gEe4 := [0, 1, 2, 3].foldl (fun acc _ => addToGraveyard acc escRedCard ⟨0⟩) gDeck
  let gEe0 := addToGraveyard (withMana gEe4 ⟨0⟩ .black 1) escEscapeExile ⟨0⟩
  let eeId := (namedGraveyardCard gEe0 ⟨0⟩ "Esc Escape Exile").id
  let eePool := (gEe0.player ⟨0⟩).graveyard.filter (· != eeId)
  let gEe1 := mustApply (escPickModes (mustApply gEe0 ⟨0⟩ (.cast eeId)) ⟨0⟩ #[0, 1]) ⟨0⟩ .pay
  let gEe2 := mustApply gEe1 ⟨0⟩ (.choosePermanents (eePool.extract 0 2))
  let gEe3 := Idle.settle (mustApply gEe2 ⟨0⟩ (.choosePermanents (eePool.extract 2 4))) 40
  let gEe3Short := [0, 1, 2].foldl (fun acc _ => addToGraveyard acc escRedCard ⟨0⟩) gDeck
  let gEeS0 := addToGraveyard (withMana gEe3Short ⟨0⟩ .black 1) escEscapeExile ⟨0⟩
  let eeSId := (namedGraveyardCard gEeS0 ⟨0⟩ "Esc Escape Exile").id
  let gEeS1 := mustApply (escPickModes (mustApply gEeS0 ⟨0⟩ (.cast eeSId)) ⟨0⟩ #[0, 1]) ⟨0⟩ .pay
  let escapeEscOk :=
    (gEe3.objects.filter (·.zone == .exile)).size == 4 && (gEe3.player ⟨1⟩).life == 18 &&
    gEeS1.stack.isEmpty && (gEeS1.player ⟨0⟩).graveyard.contains eeSId
  -- (f) Entwine {1} + Escalate {2} on a 2-mode spell: accepting Entwine chooses both modes (extra = 1),
  -- paying {R} + {1} (Entwine) + {2} (Escalate) = 4 mana!
  let (gEeC0, _) := escCastInHand (withMana gDeck ⟨0⟩ .red 4) ⟨0⟩ escEntwineAndEscalate 0
  let gEeC1 := Idle.settle (mustApply (mustApply gEeC0 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let entwineComboOk :=
    (gEeC1.player ⟨0⟩).manaPool.total == 0 && (gEeC1.player ⟨0⟩).life == 22 && (gEeC1.player ⟨1⟩).life == 18
  -- (g) CR 707.10 stack copy: copying an escalated Esc Pay Life Modal (modes 0 & 2) copies both modes
  -- without re-paying the 2-life Escalate cost!
  let gCp0 := addToHand (escEveryColor gDeck ⟨0⟩ 6) escCopySpell ⟨0⟩
  let cpId := (handCardNamed gCp0 ⟨0⟩ "Esc Copy Instant").id
  let (gCp1, origSp) := escCastInHand gCp0 ⟨0⟩ escPayLife 0
  let gCp2 := mustApply (escPickModes gCp1 ⟨0⟩ #[0, 2]) ⟨0⟩ .pay
  let gCp3 := mustApply (mustApply (mustApply gCp2 ⟨0⟩ (.cast cpId)) ⟨0⟩ (.target (.card origSp))) ⟨0⟩ .pay
  let gCp4 := Idle.settle gCp3 40
  let copyOk :=
    (gCp4.player ⟨0⟩).life == 18 && -- paid 2 life ONCE (not 4!)
    (gCp4.player ⟨1⟩).life == 16 && -- lost 2 + 2 = 4 life (both original & copy ran mode 2!)
    (gCp4.player ⟨0⟩).hand.size == 2 -- drew 1 + 1 = 2 cards (both original & copy ran mode 0!)
  freeManaEscOk && freeSacEscOk && fbOk && specLifeOk && escapeEscOk && entwineComboOk && copyOk

-- ============================================================================
-- 6. CR 734.1 Reversal, Replacement Pauses, Layers 3 & 6, Multiplayer,
--    Agent.choose, & Game.replayEvents
-- ============================================================================

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc escBear ⟨0⟩) escMain
  -- (a) CR 734.1 illegal-cast reversals:
  -- (a1) Insufficient mana for escalated Blessed Alliance ({3}{W} needed, only {2}{W} available):
  let gRevM0 := addPermanent gDeck escBear ⟨1⟩ ⟨1⟩
  let rmBear := (namedPermanent gRevM0 "Esc Bear").id
  let (gRevM1, _) := escCastInHand (withMana gRevM0 ⟨0⟩ .white 3) ⟨0⟩ escBlessedAlliance 0
  let gRevM2 := mustApply (mustApply (escPickModes gRevM1 ⟨0⟩ #[0, 1]) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.permanent rmBear))
  let gRevM2 := if gRevM2.pending == .chooseTargets ⟨0⟩ then mustApply gRevM2 ⟨0⟩ .decline else gRevM2
  let gRevM3 := mustApply gRevM2 ⟨0⟩ .pay
  -- (a2) Insufficient creatures for Escalate—Sacrifice a creature (3 modes needs 2, only 1 on bf):
  let gRevS0 := addPermanent gDeck escBear ⟨0⟩ ⟨0⟩
  let (gRevS1, _) := escCastInHand (withMana gRevS0 ⟨0⟩ .green 1) ⟨0⟩ escSacCreature 0
  let gRevS2 := mustApply (escPickModes gRevS1 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay
  -- (a3) cantSacrificeObject blocks Escalate—Sacrifice a creature:
  let gRevCs0 := addPermanent (addPermanent gDeck escCantSacAura ⟨0⟩ ⟨0⟩) escBear ⟨0⟩ ⟨0⟩
  let (gRevCs1, _) := escCastInHand (withMana gRevCs0 ⟨0⟩ .green 1) ⟨0⟩ escSacCreature 0
  let gRevCs2 := mustApply (escPickModes gRevCs1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay
  -- (a4) cantLoseLife blocks Escalate—Pay 2 life:
  let gRevL0 := addPermanent gDeck escCantLoseLife ⟨0⟩ ⟨0⟩
  let (gRevL1, _) := escCastInHand (withMana gRevL0 ⟨0⟩ .black 1) ⟨0⟩ escPayLife 0
  let gRevL2 := mustApply (escPickModes gRevL1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay
  -- (a5) Insufficient Energy {E} (needs 4 for 3 modes, only 2 available):
  let gRevE0 := gDeck.addPlayerCounters ⟨0⟩ .energy 2
  let (gRevE1, _) := escCastInHand (withMana gRevE0 ⟨0⟩ .red 1) ⟨0⟩ escEnergy 0
  let gRevE2 := mustApply (escPickModes gRevE1 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay
  -- (a6) CR 601.2g mana ability self-sacrifice consumes the only creature for Escalate—Sacrifice a creature:
  let gRevP0 := addPermanent gDeck escProspector ⟨0⟩ ⟨0⟩
  let revPId := (namedPermanent gRevP0 "Esc Prospector").id
  let (gRevP1, _) := escCastInHand (withMana gRevP0 ⟨0⟩ .green 1) ⟨0⟩ escSacCreature 0
  let gRevP2 := escPickModes gRevP1 ⟨0⟩ #[0, 1]
  let gRevP3 := mustApply gRevP2 ⟨0⟩ (.activate revPId 0)
  let gRevP4 := mustApply gRevP3 ⟨0⟩ .pay
  -- (a7) CR 601.2g mana ability self-tap consumes the chosen creature for Collective Effort:
  let gRevT0 := addPermanent (addPermanent gDeck escDragon ⟨1⟩ ⟨1⟩) escManaElf ⟨0⟩ ⟨0⟩
  let rtDrag := (namedPermanent gRevT0 "Esc Dragon").id
  let rtElf := (namedPermanent gRevT0 "Esc Mana Elf").id
  let (gRevT1, _) := escCastInHand (withMana gRevT0 ⟨0⟩ .white 3) ⟨0⟩ collectiveEffort 0
  let gRevT2 := mustApply (escPickModes gRevT1 ⟨0⟩ #[0, 2]) ⟨0⟩ (.choosePermanents #[rtElf])
  let gRevT3 := mustApply (mustApply gRevT2 ⟨0⟩ (.target (.permanent rtDrag))) ⟨0⟩ (.target (.player ⟨0⟩))
  let gRevT4 := mustApply gRevT3 ⟨0⟩ (.tapForMana rtElf (.colored .green))
  let gRevT5 := mustApply gRevT4 ⟨0⟩ .pay
  let revOk :=
    gRevM3.stack.isEmpty && (gRevM3.handObjects ⟨0⟩).any (·.name == "Blessed Alliance") &&
    gRevS2.stack.isEmpty && (gRevS2.handObjects ⟨0⟩).any (·.name == "Esc Sacrifice Modal") &&
    gRevCs2.stack.isEmpty && (gRevCs2.handObjects ⟨0⟩).any (·.name == "Esc Sacrifice Modal") &&
    gRevL2.stack.isEmpty && (gRevL2.handObjects ⟨0⟩).any (·.name == "Esc Pay Life Modal") &&
    gRevE2.stack.isEmpty && (gRevE2.handObjects ⟨0⟩).any (·.name == "Esc Energy Modal") &&
    gRevP4.stack.isEmpty && (gRevP4.handObjects ⟨0⟩).any (·.name == "Esc Sacrifice Modal") &&
    onBattlefield gRevP4 "Esc Prospector" &&
    gRevT5.stack.isEmpty && (gRevT5.handObjects ⟨0⟩).any (·.name == "Collective Effort") &&
    !(gRevT5.object! rtElf).status.tapped
  -- (b) Non-commuting double graveyard replacement pause mid-multi-creature Escalate sacrifice:
  let gRp0 := addPermanent (addPermanent (addPermanent gDeck escRestInPeace ⟨1⟩ ⟨1⟩)
    escNonCommuteShuffle ⟨0⟩ ⟨0⟩) escBear ⟨0⟩ ⟨0⟩
  let rpShuf := (namedPermanent gRp0 "Esc NonCommute Shuffle").id
  let rpBear := (namedPermanent gRp0 "Esc Bear").id
  let (gRp1, _) := escCastInHand (withMana gRp0 ⟨0⟩ .green 1) ⟨0⟩ escSacCreature 0
  let gRp2 := mustApply (escPickModes gRp1 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay
  let gRpPause := mustApply gRp2 ⟨0⟩ (.choosePermanents #[rpShuf])
  let replPauseOk :=
    match gRpPause.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c => c.kind == .exileAllGraveyard) with
      | some exId =>
        let gRpNext := mustApply gRpPause p (.chooseReplacement exId)
        let gRpDone := Idle.settle (mustApply gRpNext ⟨0⟩ (.choosePermanents #[rpBear])) 40
        !onBattlefield gRpDone "Esc NonCommute Shuffle" && !onBattlefield gRpDone "Esc Bear" &&
        (gRpDone.player ⟨0⟩).life == 22 && (gRpDone.player ⟨1⟩).life == 18 && (gRpDone.player ⟨0⟩).hand.size == 1
      | none => false
    | _ => false
  revOk && replPauseOk

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc escBear ⟨0⟩) escMain
  -- (c) Layers 3 & 6:
  -- (c1) Static battlefield grant (`Esc Static Grantor`: "Instant spells you cast have escalate {1}."):
  let gGr0 := addPermanent gDeck escStaticGrant ⟨0⟩ ⟨0⟩
  let (gGr1, _) := escCastInHand (withMana gGr0 ⟨0⟩ .red 3) ⟨0⟩ escPlainChooseMore 0
  let gGr2 := Idle.settle (mustApply (escPickModes gGr1 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay) 40
  let staticGrantOk :=
    (gGr2.player ⟨0⟩).manaPool.total == 0 && (gGr2.player ⟨0⟩).life == 22 && (gGr2.player ⟨1⟩).life == 18
  -- (c2) One-shot `nextSpellHasKeyword` Escalate grant applies to first cast and expires before second!
  let gNx0 := gDeck.createEffect (.playerRule ⟨0⟩
    (.nextSpellHasKeyword (.hasType .instant) (Keyword.escalate (CostSpec.ofGeneric 2))) .untilEndOfTurn)
  let (gNx1, _) := escCastInHand (withMana gNx0 ⟨0⟩ .red 3) ⟨0⟩ escPlainChooseMore 0
  let gNx2 := Idle.settle (mustApply (escPickModes gNx1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let (gNx3, _) := escCastInHand (withMana gNx2 ⟨0⟩ .red 1) ⟨0⟩ escPlainChooseMore 0
  let gNx4 := Idle.settle (mustApply (escPickModes gNx3 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let nextGrantOk :=
    (gNx2.player ⟨0⟩).manaPool.total == 0 && (gNx2.player ⟨0⟩).life == 22 &&
    (gNx4.player ⟨0⟩).manaPool.total == 0 && (gNx4.player ⟨0⟩).life == 24
  -- (c3) Layer-6 wildcard `loseKeywords` strips Escalate (3 modes pays only base {R}) & exact `loseKeywords`
  -- strips one Escalate cost while preserving another; `cantHaveKeywords` forbids Escalate;
  -- `"with escalate"` / `"without escalate"` runtime object predicates!
  let (gLs0, lsSp) := escCastInHand (withMana gDeck ⟨0⟩ .red 1) ⟨0⟩ escDualIdentical 0
  let withEscPredOk :=
    EvalExpr.evalObjectPred gLs0 { controller := ⟨0⟩ } (.live (gLs0.object! lsSp)) (.hasKeyword (.param .escalate)) &&
    !EvalExpr.evalObjectPred gLs0 { controller := ⟨0⟩ } (.live (gLs0.object! lsSp)) (.not (.hasKeyword (.param .escalate)))
  let gLs1 := gLs0.createEffect (.layered (.objects #[lsSp]) (.abilities {} (.loseKeywords #[Keyword.escalate {}])) .indefinite)
  let withoutEscPredOk :=
    !EvalExpr.evalObjectPred gLs1 { controller := ⟨0⟩ } (.live (gLs1.object! lsSp)) (.hasKeyword (.param .escalate)) &&
    EvalExpr.evalObjectPred gLs1 { controller := ⟨0⟩ } (.live (gLs1.object! lsSp)) (.not (.hasKeyword (.param .escalate)))
  let gLs2 := Idle.settle (mustApply (escPickModes gLs1 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay) 40
  let (gExLs0, exLsSp) := escCastInHand (withMana (addPermanent gDeck escBear ⟨0⟩ ⟨0⟩) ⟨0⟩ .red 2) ⟨0⟩ escDualManaAndSac 0
  let gExLs1 := gExLs0.createEffect (.layered (.objects #[exLsSp])
    (.abilities {} (.loseKeywords #[Keyword.escalate (CostSpec.ofItem (.sacrifice (.count (.const 1)) (.filter (.hasType .creature))))])) .indefinite)
  let gExLs3 := Idle.settle (mustApply (escPickModes gExLs1 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let gCant0 := addPermanent gDeck escBear ⟨0⟩ ⟨0⟩
  let cantId := (namedPermanent gCant0 "Esc Bear").id
  let gCant1 := gCant0.createEffect (.layered (.objects #[cantId]) (.abilities { keywords := #[Keyword.escalate (CostSpec.ofGeneric 2)] } .none) .untilEndOfTurn)
  let gCant2 := gCant1.createEffect (.gameRule (.cantHaveKeywords ⟨1⟩ { zones := .battlefield, pred := .anyObject } #[Keyword.escalate {}]) .untilEndOfTurn)
  let layer6RemoveOk :=
    withEscPredOk && withoutEscPredOk &&
    (gLs2.player ⟨0⟩).manaPool.total == 0 && (gLs2.player ⟨0⟩).life == 22 && (gLs2.player ⟨1⟩).life == 18 &&
    onBattlefield gExLs3 "Esc Bear" && (gExLs3.player ⟨0⟩).manaPool.total == 0 && (gExLs3.player ⟨0⟩).life == 22 &&
    gCant1.hasEscalate (gCant1.object! cantId) && !gCant2.hasEscalate (gCant2.object! cantId)
  -- (c4) Max speed — Escalate {2} (CR 702.178a–b): inactive at speed 3 (2 modes pays {R}), active at speed 4 (pays {2}{R})!
  let gSp3 := escWithSpeed (withMana gDeck ⟨0⟩ .red 1) ⟨0⟩ 3
  let (gSp31, _) := escCastInHand gSp3 ⟨0⟩ escMaxSpeed 0
  let gSp32 := Idle.settle (mustApply (escPickModes gSp31 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let gSp4 := escWithSpeed (withMana gDeck ⟨0⟩ .red 3) ⟨0⟩ 4
  let (gSp41, _) := escCastInHand gSp4 ⟨0⟩ escMaxSpeed 0
  let gSp42 := Idle.settle (mustApply (escPickModes gSp41 ⟨0⟩ #[0, 1]) ⟨0⟩ .pay) 40
  let maxSpeedOk :=
    (gSp32.player ⟨0⟩).manaPool.total == 0 && (gSp32.player ⟨1⟩).life == 18 &&
    (gSp42.player ⟨0⟩).manaPool.total == 0 && (gSp42.player ⟨1⟩).life == 18
  -- (c5) Layer-3 TextChange (`blue → red`) rewrites `Escalate—Discard a blue card` to accept a red card!
  let gTc0 := addToHand gDeck escRedCard ⟨0⟩
  let tcRed := (handCardNamed gTc0 ⟨0⟩ "Esc Red Filler").id
  let (gTc1, tcSp) := escCastInHand (withMana gTc0 ⟨0⟩ .blue 1) ⟨0⟩ escColorWordDiscard 0
  let gTc2 := gTc1.createEffect (.layered (.objects #[tcSp]) (.text (.replaceColorWord .blue .red)) .indefinite)
  let gTc3 := escPickModes gTc2 ⟨0⟩ #[0, 1]
  let gTc4 := mustApply gTc3 ⟨0⟩ (.choosePermanents #[tcRed])
  let gTc5 := Idle.settle (mustApply gTc4 ⟨0⟩ .pay) 40
  let textChangeOk :=
    (gTc5.player ⟨0⟩).life == 22 && (gTc5.player ⟨0⟩).graveyard.size == 2 && (gTc5.player ⟨0⟩).hand.size == 1
  staticGrantOk && nextGrantOk && layer6RemoveOk && maxSpeedOk && textChangeOk

#guard
  -- (d) 3-player FFA: CR 800.4a caster departure mid-Escalate `.costPicks` prompt + multi-opponent
  -- `havePlayerGainLife` choice!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p30 := g3p0.activePlayer
  let g3p1 := addPermanent (addToLibraryTop g3p0 escBear p30) escBear p30 p30
  let (g3p2, _) := escCastInHand (withMana g3p1 p30 .green 1) p30 escSacCreature 0
  let g3p3 := mustApply (escPickModes g3p2 p30 #[0, 1]) p30 .pay
  let g3pDep := mustApply g3p3 p30 .concede
  let ffaDepOk :=
    (match g3p3.pending with | .resolutionChoice q (.payProposalCost _ (.costPicks ..)) => q == p30 | _ => false) &&
    g3pDep.proposedSpell.isNone && g3pDep.pending == .none
  -- Multi-opponent `havePlayerGainLife`: prompts choice among 2 opponents, choosing opponent index 1 gives them +3 life!
  let (g3o1, _) := escCastInHand (withMana (addToLibraryTop g3p0 escBear p30) p30 .white 1) p30 escOppGainLife 0
  let g3o2 := mustApply (escPickModes g3o1 p30 #[0, 1]) p30 .pay
  let ffaOppGainOk :=
    match g3o2.pending with
    | .resolutionChoice q (.payProposalCost _ (.havePlayerGainLife 3 opps)) =>
      if h : 1 < opps.size then
        let chosenOpp := opps[1]'h
        let g3o3 := Idle.settle (mustApply g3o2 q (.chooseMode 1)) 40
        q == p30 && opps.size == 2 && (g3o3.player chosenOpp).life == 23 && (g3o3.player p30).life == 24
      else false
    | _ => false
  -- (e) Two-Headed Giant (CR 810.5): teammate cannot sacrifice their creature for caster's Escalate or answer prompt!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let pA := g2h0.activePlayer
  let pMate := (g2h0.livingPlayers.find? fun pl => pl.id != pA && g2h0.areTeammates pA pl.id).get!.id
  let g2h1 := addPermanent (addPermanent (addToLibraryTop g2h0 escBear pA) escBear pA pA) escBear pMate pMate
  let (g2h2, _) := escCastInHand (withMana g2h1 pA .green 1) pA escSacCreature 0
  -- 3 modes needs 2 creatures controlled by pA; pA controls 1 and teammate controls 1 -> reverses cleanly!
  let g2h3 := mustApply (escPickModes g2h2 pA #[0, 1, 2]) pA .pay
  -- 2 modes opens cost pick for pA; teammate attempting to answer is rejected!
  let (g2h4, _) := escCastInHand (withMana g2h1 pA .green 1) pA escSacCreature 0
  let g2h5 := mustApply (escPickModes g2h4 pA #[0, 1]) pA .pay
  let mateBear := (g2h5.permanentsOf pMate)[0]!.id
  let mateRej := escIsErr (g2h5.apply pMate (.choosePermanents #[mateBear]))
  let twoHgOk :=
    g2h3.stack.isEmpty && (g2h3.handObjects pA).any (·.name == "Esc Sacrifice Modal") && mateRej
  -- (f) Agent.choose & deterministic Game.replayEvents!
  let gAg0 := addPermanent (addToHand (withMana escMain ⟨0⟩ .white 4) escBlessedAlliance ⟨0⟩) escBear ⟨1⟩ ⟨1⟩
  let agBaId := (handCardNamed gAg0 ⟨0⟩ "Blessed Alliance").id
  let gAg1 := mustApply gAg0 ⟨0⟩ (.cast agBaId)
  let gAgDone :=
    (List.range 16).foldl (fun acc _ =>
      if acc.over || (acc.stack.isEmpty && acc.pending == .none && (acc.player ⟨0⟩).hand.isEmpty) then acc
      else
        let actor := acc.pending.promptPlayer?.getD acc.priority
        match Agent.choose acc actor with
        | some act =>
          match acc.apply actor act with
          | .ok next => next
          | .error _ => acc
        | none => acc) gAg1
  let agentOk :=
    (match Agent.choose gAg1 ⟨0⟩ with | some (.chooseMode _) => true | _ => false) &&
    gAgDone.stack.isEmpty && (gAgDone.player ⟨0⟩).hand.isEmpty && (gAgDone.player ⟨0⟩).life == 24
  let gRp0 := addPermanent (addPermanent (addToLibraryTop escMain escBear ⟨0⟩) escBear ⟨0⟩ ⟨0⟩) escManaElf ⟨0⟩ ⟨0⟩
  let rpBear := (namedPermanent gRp0 "Esc Bear").id
  let rpElf := (namedPermanent gRp0 "Esc Mana Elf").id
  let (gRp1, _) := escCastInHand (withMana gRp0 ⟨0⟩ .green 1) ⟨0⟩ escSacCreature 0
  let gRp2 := mustApply (escPickModes gRp1 ⟨0⟩ #[0, 1, 2]) ⟨0⟩ .pay
  let gRp3 := mustApply gRp2 ⟨0⟩ (.choosePermanents #[rpBear])
  let gRp4 := Idle.settle (mustApply gRp3 ⟨0⟩ (.choosePermanents #[rpElf])) 40
  let replayed := gRp0.replayEvents (gRp4.events.extract gRp0.events.size gRp4.events.size)
  let replayOk :=
    replayed.events.size == gRp4.events.size &&
    (replayed.permanentsOf ⟨0⟩).isEmpty &&
    (replayed.player ⟨0⟩).life == (gRp4.player ⟨0⟩).life &&
    (replayed.player ⟨1⟩).life == (gRp4.player ⟨1⟩).life &&
    replayed.stack.isEmpty
  ffaDepOk && ffaOppGainOk && twoHgOk && agentOk && replayOk

end Mtg.Engine.Tests.Escalate
