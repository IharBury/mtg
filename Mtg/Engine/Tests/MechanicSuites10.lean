import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.MysteryBoosterCommander

/-! ## Consolidated from `Entwine.lean` -/

section
/-!
# Entwine (CR 702.42)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.42 (`702.42a` and `702.42b`):
- AST, parser, canonical `ToOracle` printer round-trips, `Keyword.entwine`,
  `KeywordAbility.entwineCosts`, `KeywordAbility.hasEntwine`, `CardDef.entwineCosts`,
  `CardDef.hasEntwine`, `KeywordAbility.expand`, `KeywordAbility.matchesTag`,
  `CostSpec.containsX`, `HasTextChange` on color/subtype words inside Entwine costs,
  reminder-text stripping, and `loseKeywords` / `without entwine` predicates
- CR 702.42a core modal casting & declining vs. accepting Entwine (mana, 2-mode,
  4-mode choose-2, `GameEvent.wasEntwined`, `GameEvent.additionalCostPaid`)
- CR 702.42b strict printed resolution order (including Layer-7 lord removal in mode 0
  changing mode 1's power-filtered board wipe, and targeting across multiple modes)
- Complete non-mana & mixed Entwine cost coverage:
  - Multi-land sacrifice (*Betrayal of Flesh* `Entwine—Sacrifice three lands`, *Solar Tide*
    `Entwine—Sacrifice two lands`, including tapping lands for mana in CR 601.2g before
    sacrificing those same tapped lands in CR 601.2h)
  - Life payment (`Entwine—Pay 3 life`, mixed `Entwine—{1}{B}, Pay 2 life`),
    discard (`Discard a card`, `Discard two cards`, `Discard your hand` incl. empty hand CR 701.9c),
    tap creature (`Tap an untapped creature you control`), graveyard exile (`Exile two cards from
    your graveyard`), return land to hand, remove counter from creature, mill (`Mill three cards`),
    blight (`Blight 2`), behold (`Behold a Dragon`), have opponent gain life (`Have an opponent
    gain 3 life`, single & multi-opponent choice), poison counter cost (`Get 2 poison counters`),
    waterbend (`Waterbend {2}`), sacrifice another creature or artifact (`optionalCostPickOfItem?`),
    Phyrexian mana (`{B/P}`), hybrid mana (`{R/G}`), `{0}` entwine, and `{X}` in Entwine costs
    (`Entwine {X}`, `Entwine—Pay X life`, `Entwine—Sacrifice X lands`, both X-only-in-entwine
    and X-in-base-cost, including `X = 0`)
- Multiple Entwine abilities (CR 113.2c / 601.2b / 601.2f / 702.42a): each `Entwine [cost]`
  instance is an independent optional additional cost prompted in order; decline, pay one,
  or pay multiple (including paying two identical instances cumulatively for both costs while
  still choosing all modes once)
- CR 601.2b/c/f–h, CR 118.9d, CR 608.2b, CR 734.1 reversal, & replacement pauses:
  - Illegal mode targets skip Entwine and allow single-mode cast; non-modal spells ignore Entwine
  - Partial target fizzle resolves remaining mode(s); all targets illegal fizzles entire spell
  - Cost reductions & increases apply to total cost incl. mana Entwine (not non-mana costs)
  - Alternative costs + Entwine (without paying mana cost / Cascade resolution cast / Flashback /
    life-paying alternative cost preserving Entwine life / non-mana alt cost + non-mana Entwine
    disjointness per CR 118.10)
  - CR 734.1 illegal-cast reversal on insufficient lands, `cantSacrificeObject`, insufficient life
    / `cantLoseLife`, empty hand discard, short library mill, and insufficient mana
  - Replacement effects during Entwine payment (*Rest in Peace* exiling sacrificed lands, and
    non-commuting double graveyard replacements pausing mid-multi-land sacrifice and resuming)
- CR 707.10 stack copying (copying entwined spell preserves all modes & `wasEntwined` without
  re-paying Entwine; copying non-entwined spell preserves only the chosen mode)
- Layers 3 & 6 (static battlefield spell-keyword grant, one-shot next-spell grant,
  Layer 6 `loseKeywords` removing Entwine on stack, Layer 3 `TextChange` rewriting color/subtype
  words inside Entwine cost)
- Multiplayer (3-player FFA incl. CR 800.4a departure mid-`.entwine` & mid-`.entwineOptions`),
  Two-Headed Giant per-head resource isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Entwine
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def entMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def entEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def entRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def entIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def entPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def entCastInHand (g : Game) (p : PlayerId) (card : CardDef) (manaN : Nat := 10) :
    Game × ObjectId :=
  let g0 := entPassTo g p
  let g1 := addToHand (if manaN > 0 then entEveryColor g0 p manaN else g0) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  (g2, (g2.proposedSpell.map (·.spellId)).getD cid)

private def entHasSinglePrompt (g : Game) : Bool :=
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.entwine _)) => true
  | _ => false

private def entPromptCost? (g : Game) : Option CostSpec :=
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.entwine cs)) => some cs
  | _ => none

private def entChooseCostObjects (g : Game) (p : PlayerId) (ids : Array ObjectId) : Game :=
  mustApply g p (.choosePermanents ids)

private def entClearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun acc id => (acc.move id .exile none).1) g

-- Representative Gatherer & synthetic Entwine test cards

private def entBetrayalOfFlesh : CardDef :=
  fromOracle [
    "Betrayal of Flesh Test",
    "{5}{B}",
    "Instant",
    "Choose one —",
    "• Destroy target creature.",
    "• Return target creature card from your graveyard to the battlefield.",
    "Entwine—Sacrifice three lands. (Choose both if you pay the entwine cost.)"
  ]

private def entSolarTide : CardDef :=
  fromOracle [
    "Solar Tide Test",
    "{4}{W}{W}",
    "Sorcery",
    "Choose one —",
    "• Destroy all creatures with power 2 or less.",
    "• Destroy all creatures with power 3 or greater.",
    "Entwine—Sacrifice two lands."
  ]

private def entBarbedLightning : CardDef :=
  fromOracle [
    "Barbed Lightning Test",
    "{2}{R}",
    "Instant",
    "Choose one —",
    "• Barbed Lightning Test deals 3 damage to target creature.",
    "• Barbed Lightning Test deals 3 damage to target player or planeswalker.",
    "Entwine {2} (Choose both if you pay the entwine cost.)"
  ]

private def entKayasGuileStyle : CardDef :=
  fromOracle [
    "Four Mode Entwine Test",
    "{1}{W}{B}",
    "Instant",
    "Choose two —",
    "• Target player gains 2 life.",
    "• Draw a card.",
    "• Create a 1/1 white Spirit creature token.",
    "• Each opponent loses 1 life.",
    "Entwine {1}{W}{B}"
  ]

private def entPayLife : CardDef :=
  fromOracle [
    "Blood Pact Entwine Test",
    "{1}{B}",
    "Sorcery",
    "Choose one —",
    "• Draw a card.",
    "• Each opponent loses 2 life.",
    "Entwine—Pay 3 life."
  ]

private def entMixedManaLife : CardDef :=
  fromOracle [
    "Dark Bargain Entwine Test",
    "{B}",
    "Instant",
    "Choose one —",
    "• Draw a card.",
    "• You gain 2 life.",
    "Entwine—{1}{B}, Pay 2 life."
  ]

private def entDiscardOne : CardDef :=
  fromOracle [
    "Discard Entwine Test",
    "{1}{R}",
    "Instant",
    "Choose one —",
    "• Draw a card.",
    "• Each opponent loses 2 life.",
    "Entwine—Discard a card."
  ]

private def entDiscardTwo : CardDef :=
  fromOracle [
    "Discard Two Entwine Test",
    "{R}",
    "Sorcery",
    "Choose one —",
    "• Draw a card.",
    "• Each opponent loses 3 life.",
    "Entwine—Discard two cards."
  ]

private def entDiscardHand : CardDef :=
  fromOracle [
    "Empty Mind Entwine Test",
    "{1}{U}",
    "Sorcery",
    "Choose one —",
    "• Draw two cards.",
    "• You gain 3 life.",
    "Entwine—Discard your hand."
  ]

private def entTapCreature : CardDef :=
  fromOracle [
    "Tap Entwine Test",
    "{1}{W}",
    "Instant",
    "Choose one —",
    "• You gain 3 life.",
    "• Draw a card.",
    "Entwine—Tap an untapped creature you control."
  ]

private def entExileGy : CardDef :=
  fromOracle [
    "Exile Graveyard Entwine Test",
    "{1}{B}",
    "Sorcery",
    "Choose one —",
    "• Draw a card.",
    "• Each opponent loses 2 life.",
    "Entwine—Exile two cards from your graveyard."
  ]

private def entReturnLand : CardDef :=
  fromOracle [
    "Bounce Land Entwine Test",
    "{1}{U}",
    "Instant",
    "Choose one —",
    "• Draw a card.",
    "• You gain 2 life.",
    "Entwine—Return a land you control to its owner's hand."
  ]

private def entRemoveCounter : CardDef :=
  fromOracle [
    "Remove Counter Entwine Test",
    "{1}{G}",
    "Sorcery",
    "Choose one —",
    "• Draw a card.",
    "• You gain 4 life.",
    "Entwine—Remove a +1/+1 counter from a creature you control."
  ]

private def entMillThree : CardDef :=
  fromOracle [
    "Mill Entwine Test",
    "{U}",
    "Sorcery",
    "Choose one —",
    "• Draw a card.",
    "• You gain 2 life.",
    "Entwine—Mill three cards."
  ]

private def entBlightTwo : CardDef :=
  fromOracle [
    "Blight Entwine Test",
    "{1}{B}",
    "Sorcery",
    "Choose one —",
    "• Draw a card.",
    "• Each opponent loses 2 life.",
    "Entwine—Blight 2."
  ]

private def entBeholdDragon : CardDef :=
  fromOracle [
    "Behold Entwine Test",
    "{1}{R}",
    "Sorcery",
    "Choose one —",
    "• Draw a card.",
    "• Each opponent loses 2 life.",
    "Entwine—Behold a Dragon."
  ]

private def entOppGainLife : CardDef :=
  { (fromOracle [
      "Generous Entwine Test",
      "{1}{G}",
      "Sorcery",
      "Choose one —",
      "• Draw a card.",
      "• Create a 1/1 green Elf creature token."
    ]) with
    keywords := #[Keyword.entwine (CostSpec.ofItem (.havePlayerGainLife (.matching .opponent .any) (.const 3)))] }

private def entPoisonCost : CardDef :=
  { (fromOracle [
      "Toxic Entwine Test",
      "{B}",
      "Sorcery",
      "Choose one —",
      "• Draw a card.",
      "• Each opponent loses 3 life."
    ]) with
    keywords := #[Keyword.entwine (CostSpec.ofItem (.putCounters (.const 2) .poison .payer))] }

private def entWaterbendTwo : CardDef :=
  fromOracle [
    "Waterbend Entwine Test",
    "{U}",
    "Sorcery",
    "Choose one —",
    "• Draw a card.",
    "• You gain 3 life.",
    "Entwine—Waterbend {2}."
  ]

private def entSacOtherArtCrea : CardDef :=
  { (fromOracle [
      "Sac Other Entwine Test",
      "{1}{B}",
      "Sorcery",
      "Choose one —",
      "• Draw a card.",
      "• Each opponent loses 2 life."
    ]) with
    keywords := #[Keyword.entwine (CostSpec.ofItem
      (.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))))] }

private def entPhyrexian : CardDef :=
  fromOracle [
    "Phyrexian Entwine Test",
    "{1}{B}",
    "Instant",
    "Choose one —",
    "• Draw a card.",
    "• Each opponent loses 2 life.",
    "Entwine {B/P}"
  ]

private def entHybrid : CardDef :=
  fromOracle [
    "Hybrid Entwine Test",
    "{1}",
    "Instant",
    "Choose one —",
    "• You gain 2 life.",
    "• Each opponent loses 2 life.",
    "Entwine {R/G}"
  ]

private def entZeroCost : CardDef :=
  fromOracle [
    "Zero Entwine Test",
    "{1}{W}",
    "Instant",
    "Choose one —",
    "• You gain 2 life.",
    "• Draw a card.",
    "Entwine {0}"
  ]

private def entXOnlyMana : CardDef :=
  fromOracle [
    "X Mana Entwine Test",
    "{1}{U}",
    "Sorcery",
    "Choose one —",
    "• Draw X cards.",
    "• You gain 2 life.",
    "Entwine {X}"
  ]

private def entXPayLife : CardDef :=
  fromOracle [
    "X Life Entwine Test",
    "{B}",
    "Sorcery",
    "Choose one —",
    "• Draw X cards.",
    "• Each opponent loses 1 life.",
    "Entwine—Pay X life."
  ]

private def entXSacLands : CardDef :=
  fromOracle [
    "X Sac Land Entwine Test",
    "{G}",
    "Sorcery",
    "Choose one —",
    "• Draw X cards.",
    "• You gain 3 life.",
    "Entwine—Sacrifice X lands."
  ]

private def entXBaseAndEntwine : CardDef :=
  fromOracle [
    "X Shared Entwine Test",
    "{X}{R}",
    "Sorcery",
    "Choose one —",
    "• Each opponent loses X life.",
    "• Draw a card.",
    "Entwine {X}"
  ]

private def entDuplicateSame : CardDef :=
  { entBarbedLightning with
    name := "Dup Same Entwine Test"
    keywords := #[Keyword.entwine (CostSpec.ofGeneric 2), Keyword.entwine (CostSpec.ofGeneric 2)] }

private def entDistinctDual : CardDef :=
  { (fromOracle [
      "Dual Distinct Entwine Test",
      "{1}{G}",
      "Sorcery",
      "Choose one —",
      "• Draw a card.",
      "• You gain 3 life."
    ]) with
    keywords := #[
      Keyword.entwine (CostSpec.ofGeneric 2),
      Keyword.entwine (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .land))))] }

private def entDualSacLand : CardDef :=
  { entDistinctDual with
    name := "Dual Sac Land Entwine Test"
    keywords := #[
      Keyword.entwine (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .land)))),
      Keyword.entwine (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .land))))] }

private def entDualMillTwo : CardDef :=
  { entDistinctDual with
    name := "Dual Mill Two Entwine Test"
    keywords := #[
      Keyword.entwine (CostSpec.ofItem (.mill (.const 2))),
      Keyword.entwine (CostSpec.ofItem (.mill (.const 2)))] }

private def entDualXMana : CardDef :=
  { entXOnlyMana with
    name := "Dual X Mana Entwine Test"
    keywords := #[
      Keyword.entwine (CostSpec.ofMana { symbols := #[.x] }),
      Keyword.entwine (CostSpec.ofMana { symbols := #[.x] })] }

private def entDualPayLife : CardDef :=
  { entDistinctDual with
    name := "Dual Life Entwine Test"
    keywords := #[
      Keyword.entwine (CostSpec.ofItem (.payLife (.const 2))),
      Keyword.entwine (CostSpec.ofItem (.payLife (.const 3)))] }

private def entMillCountCreaAndSac : CardDef :=
  { entDistinctDual with
    name := "Mill Count Sac Entwine Test"
    keywords := #[
      Keyword.entwine (CostSpec.ofItem (.mill (.aggregate .count .one
        (.inZones .battlefield (.all #[.controlledBy .you, .hasType .creature]))))),
      Keyword.entwine (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .creature))))] }

private def entMillTwoAndSacLand : CardDef :=
  { (fromOracle [
      "Mill Two Sac Land Entwine Test",
      "{1}{G}",
      "Sorcery",
      "Choose one —",
      "• You gain 2 life.",
      "• Each opponent loses 2 life."
    ]) with
    keywords := #[
      Keyword.entwine (CostSpec.ofItem (.mill (.const 2))),
      Keyword.entwine (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .land))))] }

private def entPlainModal : CardDef :=
  fromOracle [
    "Plain Modal Entwine Test",
    "{1}{R}",
    "Instant",
    "Choose one —",
    "• Draw a card.",
    "• Each opponent loses 2 life."
  ]

private def entNonModal : CardDef :=
  { (fromOracle [
      "Non-Modal Entwine Test",
      "{1}{U}",
      "Sorcery",
      "Draw a card."
    ]) with
    keywords := #[Keyword.entwine (CostSpec.ofGeneric 1)] }

private def entColorWordSac : CardDef :=
  fromOracle [
    "Color Word Entwine Test",
    "{X}{U}",
    "Sorcery",
    "Choose one —",
    "• Draw X cards.",
    "• You gain 2 life.",
    "Entwine—Discard a blue card."
  ]

private def entSubtypeWordSac : CardDef :=
  fromOracle [
    "Subtype Word Entwine Test",
    "{1}{R}",
    "Sorcery",
    "Choose one —",
    "• Draw a card.",
    "• Each opponent loses 2 life.",
    "Entwine—Sacrifice a Goblin."
  ]

private def entFlashbackEntwine : CardDef :=
  { entPayLife with
    name := "Flashback Entwine Test"
    keywords := entPayLife.keywords.push (.flashback (CostSpec.ofMana { symbols := #[.generic 2, .colored .black] })) }

private def entFreeZeroModal : CardDef :=
  fromOracle [
    "Zero Mana Modal Entwine Test",
    "{0}",
    "Sorcery",
    "Choose one —",
    "• Draw a card.",
    "• You gain 2 life.",
    "Entwine—Sacrifice two lands."
  ]

private def entAltLifeModal : CardDef :=
  { entPayLife with
    name := "Alt Life Entwine Test"
    keywords := entPayLife.keywords.push (.spectacle (CostSpec.ofItems #[.mana { symbols := #[.colored .black] }, .payLife (.const 2)])) }

private def entAltNonManaModal : CardDef :=
  { entExileGy with
    name := "Alt NonMana Entwine Test"
    keywords := entExileGy.keywords.push (.escape (CostSpec.ofItems #[
      .mana { symbols := #[.colored .black] },
      .exile (.exact 2) .yourGraveyard (.filter .anyObject) false])) }

private def entSwamp : CardDef :=
  fromOracle ["Swamp", "", "Basic Land — Swamp", "{T}: Add {B}."]

private def entShuffleSwamp : CardDef :=
  { entSwamp with
    name := "Nexus Swamp Entwine Test"
    staticAbilities := #[.replacement none (.shuffleIntoLibraryInsteadOfGraveyard .self true)] }

private def entOmniscience : CardDef :=
  { name := "Free Cast Entwine Test"
    manaCost := ManaCost.ofGeneric 7
    types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .you .anyObject) .alternativeFree] }

private def entIsland : CardDef :=
  fromOracle ["Island", "", "Basic Land — Island", "{T}: Add {U}."]

private def entMountain : CardDef :=
  fromOracle ["Mountain", "", "Basic Land — Mountain", "{T}: Add {R}."]

private def entBear : CardDef :=
  fromOracle ["Bear Entwine Test", "{1}{G}", "Creature — Bear", "2/2"]

private def entGoblin : CardDef :=
  fromOracle ["Goblin Entwine Test", "{R}", "Creature — Goblin", "1/1"]

private def entElf : CardDef :=
  fromOracle ["Elf Entwine Test", "{G}", "Creature — Elf", "1/1"]

private def entDragon : CardDef :=
  fromOracle ["Dragon Entwine Test", "{4}{R}", "Creature — Dragon", "4/4", "Flying"]

private def entArtifact : CardDef :=
  fromOracle ["Relic Entwine Test", "{1}", "Artifact"]

private def entLord22 : CardDef :=
  fromOracle [
    "Bear Lord Entwine Test",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/2",
    "Other creatures you control get +1/+1."
  ]

private def entBlueCard : CardDef :=
  fromOracle ["Blue Filler Entwine Test", "{U}", "Sorcery", "Draw a card."]

private def entRedCard : CardDef :=
  fromOracle ["Red Filler Entwine Test", "{R}", "Sorcery", "Draw a card."]

private def entElectromancer : CardDef :=
  fromOracle [
    "Reducer Entwine Test",
    "{U}{R}",
    "Creature — Goblin Wizard",
    "2/2",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]

private def entThalia : CardDef :=
  fromOracle [
    "Taxer Entwine Test",
    "{1}{W}",
    "Creature — Human Soldier",
    "2/1",
    "Noncreature spells your opponents cast cost {1} more to cast."
  ]

private def entRestInPeace : CardDef :=
  fromOracle [
    "RIP Entwine Test",
    "{1}{W}",
    "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

private def entCantGainLife : CardDef :=
  fromOracle [
    "No Life Gain Entwine Test",
    "{2}{R}",
    "Enchantment",
    "Players can't gain life."
  ]

private def entCantLoseLife : CardDef :=
  fromOracle [
    "No Life Loss Entwine Test",
    "{3}{W}",
    "Enchantment",
    "Your life total can't change."
  ]

private def entStaticGrantEntwine : CardDef :=
  { name := "Entwine Granter Test"
    manaCost := ManaCost.ofGeneric 3
    types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.play (.grantKeywordToSpells .you
        (.any #[.hasType .instant, .hasType .sorcery])
        (Keyword.entwine (CostSpec.ofGeneric 1))))] }

private def entStaticGrantSacEntwine : CardDef :=
  { name := "Sac Entwine Granter Test"
    manaCost := ManaCost.ofGeneric 3
    types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.play (.grantKeywordToSpells .you
        (.any #[.hasType .instant, .hasType .sorcery])
        (Keyword.entwine (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .land)))))))] }

private def entStackStripEntwine : CardDef :=
  { name := "Entwine Stripper Test"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none
        { zones := .stack, pred := .anyObject }
        (.loseKeywords #[Keyword.entwine {}])] }

private def entCopySpellCard : CardDef :=
  fromOracle [
    "Twincast Entwine Test",
    "{U}{U}",
    "Instant",
    "Copy target instant or sorcery spell. You may choose new targets for the copy."
  ]

private def entDiesTrigger : CardDef :=
  fromOracle [
    "Land Dies Watcher Test",
    "{2}{B}",
    "Enchantment",
    "Whenever a land you control is put into a graveyard from the battlefield, you gain 1 life."
  ]

private def entCantSacAura : CardDef :=
  { name := "No Sac Rule Test"
    manaCost := ManaCost.ofGeneric 2
    types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.player (.cantSacrifice .you .anyObject))] }

-- ============================================================================
-- 1. AST, Parser, Canonical ToOracle Round-Trip, TextChange, & Pure Expansion
-- ============================================================================

private def entParserCards : Array CardDef := #[
  entBetrayalOfFlesh, entSolarTide, entBarbedLightning, entKayasGuileStyle,
  entPayLife, entMixedManaLife, entDiscardOne, entDiscardTwo, entDiscardHand,
  entTapCreature, entExileGy, entReturnLand, entRemoveCounter, entMillThree,
  entBlightTwo, entBeholdDragon, entWaterbendTwo, entPhyrexian, entHybrid,
  entZeroCost, entXOnlyMana, entXPayLife, entXSacLands, entXBaseAndEntwine,
  entColorWordSac, entSubtypeWordSac
]

#guard entParserCards.all entRoundtripOk
#guard entParserCards.all CardDef.hasEntwine
#guard
  entBetrayalOfFlesh.entwineCosts == #[CostSpec.ofItem (.sacrifice (.exact 3) (.filter (.hasType .land)))] &&
  entSolarTide.entwineCosts == #[CostSpec.ofItem (.sacrifice (.exact 2) (.filter (.hasType .land)))] &&
  entBarbedLightning.entwineCosts == #[CostSpec.ofGeneric 2] &&
  entMixedManaLife.entwineCosts == #[CostSpec.ofItems #[
    .mana { symbols := #[.generic 1, .colored .black] },
    .payLife (.const 2)]]
#guard
  (entXOnlyMana.entwineCosts[0]?.any CostSpec.containsX) &&
  (entXPayLife.entwineCosts[0]?.any CostSpec.containsX) &&
  (entXSacLands.entwineCosts[0]?.any CostSpec.containsX) &&
  !(entBarbedLightning.entwineCosts[0]?.any CostSpec.containsX)
#guard
  let cs := CostSpec.ofItem (.sacrifice (.exact 3) (.filter (.hasType .land)))
  let exp := KeywordAbility.expand (Keyword.entwine cs)
  exp.additionalCosts == #[AdditionalCostSpec.opt cs (some .entwine)] &&
  exp.staticAbilities.isEmpty && exp.triggeredAbilities.isEmpty &&
  exp.activatedAbilities.isEmpty && exp.spellInstructions.isEmpty
#guard
  let entRedExpected :=
    fromOracle [
      "Color Word Red Expected",
      "{X}{U}",
      "Sorcery",
      "Choose one —",
      "• Draw X cards.",
      "• You gain 2 life.",
      "Entwine—Discard a red card."
    ]
  let tcColor := HasTextChange.applyTextChanges #[.replaceColorWord .blue .red] (entColorWordSac.keywords[0]!)
  tcColor != entColorWordSac.keywords[0]! && tcColor == entRedExpected.keywords[0]!
#guard
  let tcSub := HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf] (entSubtypeWordSac.keywords[0]!)
  tcSub == Keyword.entwine (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasSubtype (.literal .elf)))))
#guard
  let k1 := Keyword.entwine (CostSpec.ofGeneric 2)
  let k2 := Keyword.entwine (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .land))))
  k1.isCumulative &&
  KeywordAbility.merge #[k1] #[k1] == #[k1, k1] &&
  KeywordAbility.merge #[k1] #[k2] == #[k1, k2]

-- ============================================================================
-- 2. Core CR 702.42a–b: Decline vs. Accept, 4-Mode Choose-2, Strict Printed Order
-- ============================================================================

#guard
  -- (a) Barbed Lightning: decline chooses 1 mode (only 3 mana spent, wasEntwined = false);
  -- accept chooses both modes (5 mana spent, targets both creature and player, wasEntwined = true).
  let gBase := addPermanent entMain entBear ⟨1⟩ ⟨1⟩
  let bearId := (namedPermanent gBase "Bear Entwine Test").id
  let (gDecl0, spDecl) := entCastInHand gBase ⟨0⟩ entBarbedLightning 10
  let declPromptOk := entHasSinglePrompt gDecl0
  let gDecl1 := mustApply gDecl0 ⟨0⟩ .decline
  let gDecl2 := mustApply gDecl1 ⟨0⟩ (.chooseMode 1)
  let gDecl3 := mustApply gDecl2 ⟨0⟩ (.target (.player ⟨1⟩))
  let gDecl4 := Idle.settle (mustApply gDecl3 ⟨0⟩ .pay) 40
  let declOk :=
    declPromptOk &&
    (gDecl4.player ⟨1⟩).life == 17 &&
    onBattlefield gDecl4 "Bear Entwine Test" &&
    !GameEvent.wasEntwined gDecl4.events spDecl
  let (gAcc0, spAcc) := entCastInHand gBase ⟨0⟩ entBarbedLightning 10
  let gAcc1 := mustApply gAcc0 ⟨0⟩ .accept
  let gAcc2 := mustApply gAcc1 ⟨0⟩ (.target (.permanent bearId))
  let gAcc3 := mustApply gAcc2 ⟨0⟩ (.target (.player ⟨1⟩))
  let gAcc4 := Idle.settle (mustApply gAcc3 ⟨0⟩ .pay) 40
  let accOk :=
    (gAcc4.player ⟨1⟩).life == 17 &&
    !onBattlefield gAcc4 "Bear Entwine Test" &&
    GameEvent.wasEntwined gAcc4.events spAcc &&
    GameEvent.additionalCostPaid gAcc4.events spAcc
  -- (b) 4-mode choose-2 spell (Kaya's Guile style): decline picks 2 modes; accept picks all 4!
  let g4Base := addToLibraryTop (addToLibraryTop entMain entBear ⟨0⟩) entBear ⟨0⟩
  let (g4Decl0, _) := entCastInHand g4Base ⟨0⟩ entKayasGuileStyle 10
  let g4Decl1 := mustApply (mustApply (mustApply g4Decl0 ⟨0⟩ .decline) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 3)
  let g4Decl2 := Idle.settle (mustApply (mustApply g4Decl1 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 40
  let (g4Acc0, sp4Acc) := entCastInHand g4Base ⟨0⟩ entKayasGuileStyle 10
  let g4Acc1 := mustApply g4Acc0 ⟨0⟩ (.chooseMode 0) -- mode 0 also accepts .entwine
  let g4Acc2 := Idle.settle (mustApply (mustApply g4Acc1 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 40
  let fourModeOk :=
    (g4Decl2.player ⟨0⟩).life == 22 && (g4Decl2.player ⟨1⟩).life == 19 &&
    (g4Decl2.player ⟨0⟩).hand.size == 0 && !(g4Decl2.permanentsOf ⟨0⟩).any (·.printed.isToken) &&
    (g4Acc2.player ⟨0⟩).life == 22 && (g4Acc2.player ⟨1⟩).life == 19 &&
    (g4Acc2.player ⟨0⟩).hand.size == 1 && (g4Acc2.permanentsOf ⟨0⟩).any (·.printed.isToken) &&
    GameEvent.wasEntwined g4Acc2.events sp4Acc
  -- (c) CR 702.42b strict printed resolution order (Solar Tide):
  -- P0 controls a 2/2 Lord ("Other creatures you control get +1/+1") and a 2/2 Bear (currently 3/3).
  -- Mode 0 destroys power ≤ 2 (destroying the 2/2 Lord FIRST!); Layer 7 immediately drops Bear to 2/2,
  -- so Mode 1 (destroy power ≥ 3) does NOT destroy Bear!
  let gSt0 := addPermanent (addPermanent (addPermanent (addPermanent entMain entLord22 ⟨0⟩ ⟨0⟩) entBear ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩
  let stLands := (gSt0.permanentsOf ⟨0⟩).filter (fun o => gSt0.isLand o) |>.map (·.id)
  let (gSt1, spSt) := entCastInHand gSt0 ⟨0⟩ entSolarTide 10
  let gSt2 := mustApply gSt1 ⟨0⟩ .accept
  let gSt3 := mustApply gSt2 ⟨0⟩ .pay
  let gSt4 := Idle.settle (entChooseCostObjects gSt3 ⟨0⟩ stLands) 40
  let orderOk :=
    !onBattlefield gSt4 "Bear Lord Entwine Test" &&
    onBattlefield gSt4 "Bear Entwine Test" &&
    ((gSt4.permanentsOf ⟨0⟩).filter (fun o => gSt4.isLand o)).isEmpty &&
    GameEvent.wasEntwined gSt4.events spSt
  declOk && accOk && fourModeOk && orderOk

-- ============================================================================
-- 3. Multi-Land Sacrifice Entwine (*Betrayal of Flesh*) + Tap-Then-Sacrifice CR 601.2g->h
-- ============================================================================

#guard
  -- Betrayal of Flesh ({5}{B}, Entwine—Sacrifice three lands):
  -- P0 has 3 Swamps on battlefield + {3} in pool, taps all 3 Swamps for {B}{B}{B} in CR 601.2g,
  -- pays {5}{B}, then sacrifices those exact 3 tapped Swamps in CR 601.2h!
  -- Mode 0 destroys P1's Bear; Mode 1 returns P0's Dragon from graveyard to battlefield!
  -- Land-dies watcher triggers 3 times (gain 3 life).
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
    (addToGraveyard entMain entDragon ⟨0⟩) entBear ⟨1⟩ ⟨1⟩) entDiesTrigger ⟨0⟩ ⟨0⟩)
    entSwamp ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩
  let g0 := withMana g0 ⟨0⟩ .black 3
  let bearId := (namedPermanent g0 "Bear Entwine Test").id
  let gyDragId := (namedGraveyardCard g0 ⟨0⟩ "Dragon Entwine Test").id
  let swamps := (g0.permanentsOf ⟨0⟩).filter (fun o => g0.isLand o) |>.map (·.id)
  let (g1, spId) := entCastInHand g0 ⟨0⟩ entBetrayalOfFlesh 0
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bearId))
  let g4 := mustApply g3 ⟨0⟩ (.target (.card gyDragId))
  -- CR 601.2g: tap all 3 Swamps for mana during activateManaAbilities window
  let g5 := swamps.foldl (fun acc sid => mustApply acc ⟨0⟩ (.tapForMana sid (.colored .black))) g4
  let g6 := mustApply g5 ⟨0⟩ .pay
  -- CR 601.2h: sacrifice all 3 (now tapped!) Swamps
  let g7 := Idle.settle (entChooseCostObjects g6 ⟨0⟩ swamps) 40
  swamps.size == 3 &&
  !onBattlefield g7 "Bear Entwine Test" &&
  onBattlefield g7 "Dragon Entwine Test" &&
  ((g7.permanentsOf ⟨0⟩).filter (fun o => g7.isLand o)).isEmpty &&
  (g7.player ⟨0⟩).life == 23 &&
  GameEvent.wasEntwined g7.events spId

-- ============================================================================
-- 4. Non-Mana & Mixed Entwine Costs: Life, Discard, Tap, Exile GY, Return Land, Counter
-- ============================================================================

#guard
  let gDeck := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop entMain entBear ⟨0⟩) entBear ⟨0⟩) entBear ⟨0⟩) entBear ⟨0⟩
  -- (a) Pay 3 life
  let (gL0, _) := entCastInHand gDeck ⟨0⟩ entPayLife 5
  let gL1 := Idle.settle (mustApply (mustApply gL0 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let payLifeOk := (gL1.player ⟨0⟩).life == 17 && (gL1.player ⟨1⟩).life == 18 && (gL1.player ⟨0⟩).hand.size == 1
  -- (b) Mixed mana + pay 2 life ({1}{B} + {1}{B} = {2}{B}{B}, plus 2 life; resolves draw + gain 2 life -> net 20 life)
  let (gM0, _) := entCastInHand gDeck ⟨0⟩ entMixedManaLife 5
  let gM1 := Idle.settle (mustApply (mustApply gM0 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let mixedOk := (gM1.player ⟨0⟩).life == 20 && (gM1.player ⟨0⟩).hand.size == 1
  -- (c) Discard 1 card & Discard 2 cards
  let gD1Base := addToHand gDeck entRedCard ⟨0⟩
  let red1 := (handCardNamed gD1Base ⟨0⟩ "Red Filler Entwine Test").id
  let (gD10, _) := entCastInHand gD1Base ⟨0⟩ entDiscardOne 5
  let gD11 := mustApply (mustApply gD10 ⟨0⟩ .accept) ⟨0⟩ .pay
  let gD12 := Idle.settle (entChooseCostObjects gD11 ⟨0⟩ #[red1]) 40
  let disc1Ok := (gD12.player ⟨0⟩).graveyard.size == 2 && (gD12.player ⟨1⟩).life == 18 && (gD12.player ⟨0⟩).hand.size == 1
  let gD2Base := addToHand (addToHand gDeck entRedCard ⟨0⟩) entBlueCard ⟨0⟩
  let d2Ids := #[
    (handCardNamed gD2Base ⟨0⟩ "Red Filler Entwine Test").id,
    (handCardNamed gD2Base ⟨0⟩ "Blue Filler Entwine Test").id]
  let (gD20, _) := entCastInHand gD2Base ⟨0⟩ entDiscardTwo 5
  let gD21 := mustApply (mustApply gD20 ⟨0⟩ .accept) ⟨0⟩ .pay
  let gD22 := Idle.settle (entChooseCostObjects gD21 ⟨0⟩ d2Ids) 40
  let disc2Ok := (gD22.player ⟨0⟩).graveyard.size == 3 && (gD22.player ⟨1⟩).life == 17 && (gD22.player ⟨0⟩).hand.size == 1
  -- (d) Discard your hand (CR 701.9c): works both with 2 cards in hand AND with empty hand!
  let gDhFull0 := addToHand (addToHand gDeck entRedCard ⟨0⟩) entBlueCard ⟨0⟩
  let (gDhFull1, _) := entCastInHand gDhFull0 ⟨0⟩ entDiscardHand 5
  let gDhFull2 := Idle.settle (mustApply (mustApply gDhFull1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let (gDhEmpty1, _) := entCastInHand gDeck ⟨0⟩ entDiscardHand 5
  let gDhEmpty2 := Idle.settle (mustApply (mustApply gDhEmpty1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let discHandOk :=
    (gDhFull2.player ⟨0⟩).life == 23 && (gDhFull2.player ⟨0⟩).hand.size == 2 && (gDhFull2.player ⟨0⟩).graveyard.size == 3 &&
    (gDhEmpty2.player ⟨0⟩).life == 23 && (gDhEmpty2.player ⟨0⟩).hand.size == 2 && (gDhEmpty2.player ⟨0⟩).graveyard.size == 1
  -- (e) Tap an untapped creature you control
  let gTap0 := addPermanent gDeck entBear ⟨0⟩ ⟨0⟩
  let tapBear := (namedPermanent gTap0 "Bear Entwine Test").id
  let (gTap1, _) := entCastInHand gTap0 ⟨0⟩ entTapCreature 5
  let gTap2 := mustApply (mustApply gTap1 ⟨0⟩ .accept) ⟨0⟩ .pay
  let gTap3 := Idle.settle (entChooseCostObjects gTap2 ⟨0⟩ #[tapBear]) 40
  let tapOk := (gTap3.object! tapBear).status.tapped && (gTap3.player ⟨0⟩).life == 23 && (gTap3.player ⟨0⟩).hand.size == 1
  -- (f) Exile two cards from your graveyard
  let gEx0 := addToGraveyard (addToGraveyard gDeck entRedCard ⟨0⟩) entBlueCard ⟨0⟩
  let exIds := (gEx0.player ⟨0⟩).graveyard
  let (gEx1, _) := entCastInHand gEx0 ⟨0⟩ entExileGy 5
  let gEx2 := mustApply (mustApply gEx1 ⟨0⟩ .accept) ⟨0⟩ .pay
  let gEx3 := Idle.settle (entChooseCostObjects gEx2 ⟨0⟩ exIds) 40
  let exileGyOk :=
    (gEx3.objects.filter (·.zone == .exile)).size == 2 &&
    (gEx3.player ⟨1⟩).life == 18 && (gEx3.player ⟨0⟩).hand.size == 1
  -- (g) Return a land you control to its owner's hand
  let gRet0 := addPermanent gDeck entIsland ⟨0⟩ ⟨0⟩
  let islId := (namedPermanent gRet0 "Island").id
  let (gRet1, _) := entCastInHand gRet0 ⟨0⟩ entReturnLand 5
  let gRet2 := mustApply (mustApply gRet1 ⟨0⟩ .accept) ⟨0⟩ .pay
  let gRet3 := Idle.settle (entChooseCostObjects gRet2 ⟨0⟩ #[islId]) 40
  let retLandOk :=
    !onBattlefield gRet3 "Island" &&
    (gRet3.handObjects ⟨0⟩).any (·.name == "Island") &&
    (gRet3.player ⟨0⟩).life == 22 && (gRet3.player ⟨0⟩).hand.size == 2
  -- (h) Remove a +1/+1 counter from a creature you control
  let gCnt0 := addPermanent gDeck entBear ⟨0⟩ ⟨0⟩
  let cntBear := (namedPermanent gCnt0 "Bear Entwine Test").id
  let gCnt0 := gCnt0.recordPutCounters cntBear .plusOnePlusOne 2 (byPlayer := some ⟨0⟩)
  let (gCnt1, _) := entCastInHand gCnt0 ⟨0⟩ entRemoveCounter 5
  let gCnt2 := mustApply (mustApply gCnt1 ⟨0⟩ .accept) ⟨0⟩ .pay
  let gCnt3 := Idle.settle (entChooseCostObjects gCnt2 ⟨0⟩ #[cntBear]) 40
  let remCntOk :=
    (gCnt3.object! cntBear).status.plusOnePlusOne == 1 &&
    (gCnt3.player ⟨0⟩).life == 24 && (gCnt3.player ⟨0⟩).hand.size == 1
  payLifeOk && mixedOk && disc1Ok && disc2Ok && discHandOk && tapOk && exileGyOk && retLandOk && remCntOk

-- ============================================================================
-- 5. Mill, Blight, Behold, Opponent-Gain-Life, Poison, Waterbend, Sac-Other, Phyrexian/Hybrid/{0}
-- ============================================================================

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (a) Mill three cards
  let (gMil0, _) := entCastInHand gDeck ⟨0⟩ entMillThree 5
  let gMil1 := Idle.settle (mustApply (mustApply gMil0 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let millOk := (gMil1.player ⟨0⟩).graveyard.size == 4 && (gMil1.player ⟨0⟩).hand.size == 1 && (gMil1.player ⟨0⟩).life == 22
  -- (b) Blight 2
  let gBl0 := addPermanent gDeck entDragon ⟨0⟩ ⟨0⟩
  let blDrag := (namedPermanent gBl0 "Dragon Entwine Test").id
  let (gBl1, _) := entCastInHand gBl0 ⟨0⟩ entBlightTwo 5
  let gBl2 := mustApply (mustApply gBl1 ⟨0⟩ .accept) ⟨0⟩ .pay
  let gBl3 := Idle.settle (entChooseCostObjects gBl2 ⟨0⟩ #[blDrag]) 40
  let blightOk := (gBl3.object! blDrag).status.minusOneMinusOne == 2 && (gBl3.player ⟨1⟩).life == 18 && (gBl3.player ⟨0⟩).hand.size == 1
  -- (c) Behold a Dragon (from battlefield; and from hand when controlling none)
  let gBhBf0 := addPermanent gDeck entDragon ⟨0⟩ ⟨0⟩
  let (gBhBf1, _) := entCastInHand gBhBf0 ⟨0⟩ entBeholdDragon 5
  let gBhBf2 := Idle.settle (mustApply (mustApply gBhBf1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let gBhHand0 := addToHand gDeck entDragon ⟨0⟩
  let (gBhHand1, _) := entCastInHand gBhHand0 ⟨0⟩ entBeholdDragon 5
  let gBhHand2 := Idle.settle (mustApply (mustApply gBhHand1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let beholdOk :=
    (gBhBf2.player ⟨1⟩).life == 18 && (gBhBf2.player ⟨0⟩).hand.size == 1 &&
    (gBhHand2.player ⟨1⟩).life == 18 && (gBhHand2.player ⟨0⟩).hand.size == 2
  -- (d) Have an opponent gain 3 life (2-player auto-select + 3-player opponent choice + cantGainLife reversal)
  let (gGl0, _) := entCastInHand gDeck ⟨0⟩ entOppGainLife 5
  let gGl1 := Idle.settle (mustApply (mustApply gGl0 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let gGl3p0 := skipTo miniThreePlayer .precombatMain 40
  let p30 := gGl3p0.activePlayer
  let gGl3p1 := addToLibraryTop (addToLibraryTop gGl3p0 entBear p30) entBear p30
  let (gGl3p2, _) := entCastInHand gGl3p1 p30 entOppGainLife 5
  let gGl3p3 := mustApply (mustApply gGl3p2 p30 .accept) p30 .pay
  let gGl3p4 := Idle.settle (mustApply gGl3p3 p30 (.chooseMode 1)) 40
  let opp3_1 := (gGl3p0.livingOpponents p30)[1]!.id
  let gGlNo0 := addPermanent gDeck entCantGainLife ⟨1⟩ ⟨1⟩
  let (gGlNo1, _) := entCastInHand gGlNo0 ⟨0⟩ entOppGainLife 5
  let gGlNo2 := mustApply (mustApply gGlNo1 ⟨0⟩ .accept) ⟨0⟩ .pay
  let gainLifeOk :=
    (gGl1.player ⟨1⟩).life == 23 && (gGl1.permanentsOf ⟨0⟩).any (·.printed.isToken) &&
    (gGl3p4.player opp3_1).life == 23 && (gGl3p4.permanentsOf p30).any (·.printed.isToken) &&
    (gGlNo2.handObjects ⟨0⟩).any (·.name == "Generous Entwine Test") && gGlNo2.stack.isEmpty
  -- (e) Get 2 poison counters
  let (gPs0, _) := entCastInHand gDeck ⟨0⟩ entPoisonCost 5
  let gPs1 := Idle.settle (mustApply (mustApply gPs0 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let poisonOk := (gPs1.player ⟨0⟩).poison == 2 && (gPs1.player ⟨1⟩).life == 17 && (gPs1.player ⟨0⟩).hand.size == 1
  -- (f) Waterbend {2}: P0 has only {U} mana + 2 untapped artifacts, taps both artifacts to waterbend {2}!
  let gWb0 := withMana (addPermanent (addPermanent gDeck entArtifact ⟨0⟩ ⟨0⟩) entArtifact ⟨0⟩ ⟨0⟩) ⟨0⟩ .blue 1
  let wbArts := (gWb0.permanentsOf ⟨0⟩).filter (fun o => gWb0.isArtifact o) |>.map (·.id)
  let (gWb1, _) := entCastInHand gWb0 ⟨0⟩ entWaterbendTwo 0
  let gWb2 := mustApply gWb1 ⟨0⟩ .accept
  let gWb3 := mustApply gWb2 ⟨0⟩ (.choosePermanents wbArts)
  let gWb4 := Idle.settle (mustApply gWb3 ⟨0⟩ .pay) 40
  let wbOk :=
    wbArts.size == 2 && wbArts.all (fun id => (gWb4.object! id).status.tapped) &&
    (gWb4.player ⟨0⟩).life == 23 && (gWb4.player ⟨0⟩).hand.size == 1
  -- (g) Sacrifice another creature or artifact (`optionalCostPickOfItem?`)
  let gSo0 := addPermanent gDeck entArtifact ⟨0⟩ ⟨0⟩
  let soArt := (namedPermanent gSo0 "Relic Entwine Test").id
  let (gSo1, _) := entCastInHand gSo0 ⟨0⟩ entSacOtherArtCrea 5
  let gSo2 := mustApply (mustApply gSo1 ⟨0⟩ .accept) ⟨0⟩ .pay
  let gSo3 := Idle.settle (entChooseCostObjects gSo2 ⟨0⟩ #[soArt]) 40
  let sacOtherOk := !onBattlefield gSo3 "Relic Entwine Test" && (gSo3.player ⟨1⟩).life == 18 && (gSo3.player ⟨0⟩).hand.size == 1
  -- (h) Phyrexian {B/P} (pay 2 life vs pay {B}), Hybrid {R/G}, and {0}
  let (gPh0, _) := entCastInHand (withMana gDeck ⟨0⟩ .black 2) ⟨0⟩ entPhyrexian 0
  let gPh1 := mustApply gPh0 ⟨0⟩ .accept
  let gPhPayLife := Idle.settle (mustApply (mustApply gPh1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let (gPhM0, _) := entCastInHand (withMana gDeck ⟨0⟩ .black 3) ⟨0⟩ entPhyrexian 0
  let gPhM1 := mustApply gPhM0 ⟨0⟩ .accept
  let gPhPayMana := Idle.settle (mustApply (mustApply gPhM1 ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  let (gHy0, _) := entCastInHand (withMana gDeck ⟨0⟩ .green 2) ⟨0⟩ entHybrid 0
  let gHy1 := Idle.settle (mustApply (mustApply gHy0 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let (gZ0, _) := entCastInHand (withMana gDeck ⟨0⟩ .white 2) ⟨0⟩ entZeroCost 0
  let gZ1 := Idle.settle (mustApply (mustApply gZ0 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let specialManaOk :=
    (gPhPayLife.player ⟨0⟩).life == 18 && (gPhPayLife.player ⟨1⟩).life == 18 && (gPhPayLife.player ⟨0⟩).hand.size == 1 &&
    (gPhPayMana.player ⟨0⟩).life == 20 && (gPhPayMana.player ⟨1⟩).life == 18 && (gPhPayMana.player ⟨0⟩).hand.size == 1 &&
    (gHy1.player ⟨0⟩).life == 22 && (gHy1.player ⟨1⟩).life == 18 &&
    (gZ1.player ⟨0⟩).life == 22 && (gZ1.player ⟨0⟩).hand.size == 1
  millOk && blightOk && beholdOk && gainLifeOk && poisonOk && wbOk && sacOtherOk && specialManaOk

-- ============================================================================
-- 6. {X} in Entwine Costs & Multiple Entwine Abilities (CR 107.3a / 113.2c / 702.42a)
-- ============================================================================

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (a) Entwine {X} (X only in Entwine, not in base mana cost {1}{U}): X = 3 draws 3 + gains 2 life!
  let (gXm0, _) := entCastInHand gDeck ⟨0⟩ entXOnlyMana 10
  let gXm1 := mustApply gXm0 ⟨0⟩ .accept
  let gXm2 := mustApply gXm1 ⟨0⟩ (.chooseX 3)
  let gXm3 := Idle.settle (mustApply gXm2 ⟨0⟩ .pay) 40
  let xManaOk := (gXm3.player ⟨0⟩).hand.size == 3 && (gXm3.player ⟨0⟩).life == 22
  -- (b) Entwine—Pay X life (X = 4 pays 4 life, draws 4, opp loses 1 life)
  let (gXl0, _) := entCastInHand gDeck ⟨0⟩ entXPayLife 5
  let gXl1 := mustApply gXl0 ⟨0⟩ .accept
  let gXl2 := mustApply gXl1 ⟨0⟩ (.chooseX 4)
  let gXl3 := Idle.settle (mustApply gXl2 ⟨0⟩ .pay) 40
  let xLifeOk := (gXl3.player ⟨0⟩).life == 16 && (gXl3.player ⟨0⟩).hand.size == 4 && (gXl3.player ⟨1⟩).life == 19
  -- (c) Entwine—Sacrifice X lands: X = 2 sacrifices 2 lands and draws 2 + gains 3; X = 0 sacrifices 0!
  let gXsBase := addPermanent (addPermanent gDeck entSwamp ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩
  let xsLands := (gXsBase.permanentsOf ⟨0⟩).filter (fun o => gXsBase.isLand o) |>.map (·.id)
  let (gXs20, _) := entCastInHand gXsBase ⟨0⟩ entXSacLands 5
  let gXs21 := mustApply (mustApply (mustApply gXs20 ⟨0⟩ .accept) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gXs22 := Idle.settle (entChooseCostObjects gXs21 ⟨0⟩ xsLands) 40
  let (gXs00, _) := entCastInHand gXsBase ⟨0⟩ entXSacLands 5
  let gXs01 := Idle.settle (mustApply (mustApply (mustApply gXs00 ⟨0⟩ .accept) ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay) 40
  let xSacOk :=
    ((gXs22.permanentsOf ⟨0⟩).filter (fun o => gXs22.isLand o)).isEmpty &&
    (gXs22.player ⟨0⟩).hand.size == 2 && (gXs22.player ⟨0⟩).life == 23 &&
    ((gXs01.permanentsOf ⟨0⟩).filter (fun o => gXs01.isLand o)).size == 2 &&
    (gXs01.player ⟨0⟩).hand.size == 0 && (gXs01.player ⟨0⟩).life == 23
  -- (d) Shared {X} in BOTH base cost {X}{R} and Entwine {X}: X = 2 pays {4}{R} total!
  let (gXb0, _) := entCastInHand (withMana gDeck ⟨0⟩ .red 5) ⟨0⟩ entXBaseAndEntwine 0
  let gXb1 := mustApply gXb0 ⟨0⟩ (.chooseX 2)
  let gXb2 := mustApply gXb1 ⟨0⟩ .accept
  let gXb3 := Idle.settle (mustApply gXb2 ⟨0⟩ .pay) 40
  let xSharedOk :=
    (gXb3.player ⟨1⟩).life == 18 && (gXb3.player ⟨0⟩).hand.size == 1 &&
    (gXb3.player ⟨0⟩).manaPool.total == 0
  xManaOk && xLifeOk && xSacOk && xSharedOk

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (e1) Two identical `Entwine {2}` instances on Barbed Lightning ({2}{R}):
  --   decline+decline -> 1 mode, pays {2}{R} (3 mana), wasEntwined = false
  --   accept+decline  -> all modes ONCE, pays {4}{R} (5 mana), wasEntwined = true
  --   decline+accept  -> all modes ONCE, pays {4}{R} (5 mana), wasEntwined = true
  --   accept+accept   -> all modes ONCE, pays {6}{R} (7 mana total!), wasEntwined = true
  let gDupBase := addPermanent (withMana gDeck ⟨0⟩ .red 10) entBear ⟨1⟩ ⟨1⟩
  let dupBear := (namedPermanent gDupBase "Bear Entwine Test").id
  let (gDup0, spDup) := entCastInHand gDupBase ⟨0⟩ entDuplicateSame 0
  let gDupDecl1 := mustApply gDup0 ⟨0⟩ .decline
  let gDupDecl2 := mustApply gDupDecl1 ⟨0⟩ .decline
  let gDupDeclDone := Idle.settle (mustApply (mustApply (mustApply gDupDecl2 ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gDupAccDecl1 := mustApply gDup0 ⟨0⟩ .accept
  let gDupAccDecl2 := mustApply gDupAccDecl1 ⟨0⟩ .decline
  let gDupAccDeclDone := Idle.settle (mustApply (mustApply (mustApply gDupAccDecl2 ⟨0⟩ (.target (.permanent dupBear))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gDupDeclAcc2 := mustApply gDupDecl1 ⟨0⟩ .accept
  let gDupDeclAccDone := Idle.settle (mustApply (mustApply (mustApply gDupDeclAcc2 ⟨0⟩ (.target (.permanent dupBear))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gDupBoth2 := mustApply gDupAccDecl1 ⟨0⟩ .accept
  let gDupBothDone := Idle.settle (mustApply (mustApply (mustApply gDupBoth2 ⟨0⟩ (.target (.permanent dupBear))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  entPromptCost? gDup0 == some (CostSpec.ofGeneric 2) &&
  entPromptCost? gDupDecl1 == some (CostSpec.ofGeneric 2) &&
  entPromptCost? gDupAccDecl1 == some (CostSpec.ofGeneric 2) &&
  (gDupDeclDone.player ⟨0⟩).manaPool.total == 7 && onBattlefield gDupDeclDone "Bear Entwine Test" &&
  (gDupDeclDone.player ⟨1⟩).life == 17 && !GameEvent.wasEntwined gDupDeclDone.events spDup &&
  (gDupAccDeclDone.player ⟨0⟩).manaPool.total == 5 && !onBattlefield gDupAccDeclDone "Bear Entwine Test" &&
  (gDupAccDeclDone.player ⟨1⟩).life == 17 && GameEvent.wasEntwined gDupAccDeclDone.events spDup &&
  (gDupDeclAccDone.player ⟨0⟩).manaPool.total == 5 && !onBattlefield gDupDeclAccDone "Bear Entwine Test" &&
  (gDupDeclAccDone.player ⟨1⟩).life == 17 && GameEvent.wasEntwined gDupDeclAccDone.events spDup &&
  (gDupBothDone.player ⟨0⟩).manaPool.total == 3 && !onBattlefield gDupBothDone "Bear Entwine Test" &&
  (gDupBothDone.player ⟨1⟩).life == 17 && GameEvent.wasEntwined gDupBothDone.events spDup

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (e2) Two distinct instances (`Entwine {2}` + `Entwine—Sacrifice a land`) on {1}{G} modal spell:
  let gDualBase := addPermanent (withMana gDeck ⟨0⟩ .green 6) entSwamp ⟨0⟩ ⟨0⟩
  let dualLand := (namedPermanent gDualBase "Swamp").id
  let (gDual0, _) := entCastInHand gDualBase ⟨0⟩ entDistinctDual 0
  let gDualD1 := mustApply gDual0 ⟨0⟩ .decline
  let gDualA1 := mustApply gDual0 ⟨0⟩ .accept
  let gDualDD := Idle.settle (mustApply (mustApply (mustApply gDualD1 ⟨0⟩ .decline) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay) 40
  let gDualAD := Idle.settle (mustApply (mustApply gDualA1 ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  let gDualDA := Idle.settle (entChooseCostObjects (mustApply (mustApply gDualD1 ⟨0⟩ .accept) ⟨0⟩ .pay) ⟨0⟩ #[dualLand]) 40
  let gDualAA := Idle.settle (entChooseCostObjects (mustApply (mustApply gDualA1 ⟨0⟩ .accept) ⟨0⟩ .pay) ⟨0⟩ #[dualLand]) 40
  entPromptCost? gDual0 == some (CostSpec.ofGeneric 2) &&
  entPromptCost? gDualD1 == some (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .land)))) &&
  entPromptCost? gDualA1 == some (CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .land)))) &&
  (gDualDD.player ⟨0⟩).manaPool.total == 4 && onBattlefield gDualDD "Swamp" &&
  (gDualDD.player ⟨0⟩).hand.size == 0 && (gDualDD.player ⟨0⟩).life == 23 &&
  (gDualAD.player ⟨0⟩).manaPool.total == 2 && onBattlefield gDualAD "Swamp" &&
  (gDualAD.player ⟨0⟩).hand.size == 1 && (gDualAD.player ⟨0⟩).life == 23 &&
  (gDualDA.player ⟨0⟩).manaPool.total == 4 && !onBattlefield gDualDA "Swamp" &&
  (gDualDA.player ⟨0⟩).hand.size == 1 && (gDualDA.player ⟨0⟩).life == 23 &&
  (gDualAA.player ⟨0⟩).manaPool.total == 2 && !onBattlefield gDualAA "Swamp" &&
  (gDualAA.player ⟨0⟩).hand.size == 1 && (gDualAA.player ⟨0⟩).life == 23

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (e3a) Two identical `Entwine—Sacrifice a land` instances require 2 disjoint lands (CR 118.10)!
  let gSac2Ok0 := addPermanent (addPermanent gDeck entSwamp ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩
  let sac2Lands := (gSac2Ok0.permanentsOf ⟨0⟩).filter (fun o => gSac2Ok0.isLand o) |>.map (·.id)
  let (gSac2Ok1, _) := entCastInHand gSac2Ok0 ⟨0⟩ entDualSacLand 5
  let gSac2Ok2 := mustApply (mustApply (mustApply gSac2Ok1 ⟨0⟩ .accept) ⟨0⟩ .accept) ⟨0⟩ .pay
  let gSac2Ok3 := entChooseCostObjects gSac2Ok2 ⟨0⟩ #[sac2Lands[0]!]
  let gSac2Ok4 := Idle.settle (entChooseCostObjects gSac2Ok3 ⟨0⟩ #[sac2Lands[1]!]) 40
  let gSac2Short0 := addPermanent gDeck entSwamp ⟨0⟩ ⟨0⟩
  let (gSac2Short1, _) := entCastInHand gSac2Short0 ⟨0⟩ entDualSacLand 5
  let gSac2Short2 := mustApply (mustApply (mustApply gSac2Short1 ⟨0⟩ .accept) ⟨0⟩ .accept) ⟨0⟩ .pay
  ((gSac2Ok4.permanentsOf ⟨0⟩).filter (fun o => gSac2Ok4.isLand o)).isEmpty &&
  (gSac2Ok4.player ⟨0⟩).hand.size == 1 && (gSac2Ok4.player ⟨0⟩).life == 23 &&
  gSac2Short2.stack.isEmpty && (gSac2Short2.handObjects ⟨0⟩).any (·.name == "Dual Sac Land Entwine Test")

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (e3b) Two identical `Entwine—Mill two cards` instances mill 4 (or reverse cleanly with 3 in library)!
  let (gMill2Ok0, _) := entCastInHand gDeck ⟨0⟩ entDualMillTwo 5
  let gMill2Ok1 := Idle.settle (mustApply (mustApply (mustApply gMill2Ok0 ⟨0⟩ .accept) ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let gLib3 := [0, 1, 2].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) (entClearLibrary entMain ⟨0⟩)
  let (gMill2Short0, _) := entCastInHand gLib3 ⟨0⟩ entDualMillTwo 5
  let gMill2Short1 := mustApply (mustApply (mustApply gMill2Short0 ⟨0⟩ .accept) ⟨0⟩ .accept) ⟨0⟩ .pay
  (gMill2Ok1.player ⟨0⟩).graveyard.size == 5 && (gMill2Ok1.player ⟨0⟩).hand.size == 1 &&
  gMill2Short1.stack.isEmpty && (gMill2Short1.player ⟨0⟩).library.size == 3

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (e3c) Two identical `Entwine {X}` instances (X = 2 -> {1}{U} + {2} + {2} = 6 mana spent!)
  let (gDualX0, _) := entCastInHand (withMana gDeck ⟨0⟩ .blue 6) ⟨0⟩ entDualXMana 0
  let gDualX1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gDualX0 ⟨0⟩ .accept) ⟨0⟩ .accept) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  (gDualX1.player ⟨0⟩).manaPool.total == 0 && (gDualX1.player ⟨0⟩).hand.size == 2 && (gDualX1.player ⟨0⟩).life == 22

#guard
  let gDeck := [0, 1, 2, 3, 4].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (e3d) Two life-paying Entwine instances (`Pay 2 life` + `Pay 3 life` -> 5 life paid!)
  let (gDualL0, _) := entCastInHand gDeck ⟨0⟩ entDualPayLife 5
  let gDualL1 := Idle.settle (mustApply (mustApply (mustApply gDualL0 ⟨0⟩ .accept) ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  (gDualL1.player ⟨0⟩).life == 18 && (gDualL1.player ⟨0⟩).hand.size == 1

#guard
  -- (e4) CR 601.2h two-phase payment ordering: ALL non-library costs (sacrifice, etc.) MUST execute
  -- BEFORE library-move costs (mill)!
  -- (e4a) `Entwine—Mill (# of creatures you control)` + `Entwine—Sacrifice a creature`:
  -- With 2 creatures on bf and only 2 cards in library (1 to mill + 1 to draw):
  -- Sacrificing 1 creature runs FIRST (library still size 2 when prompted!), reducing creature count
  -- from 2 -> 1, so mill evaluates to 1 (succeeding and leaving 1 card in library to draw!).
  let gLib2 := [0, 1].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) (entClearLibrary entMain ⟨0⟩)
  let gMc0 := addPermanent (addPermanent gLib2 entBear ⟨0⟩ ⟨0⟩) entBear ⟨0⟩ ⟨0⟩
  let mcBears := (gMc0.permanentsOf ⟨0⟩).filter (fun o => gMc0.isCreature o) |>.map (·.id)
  let (gMc1, _) := entCastInHand gMc0 ⟨0⟩ entMillCountCreaAndSac 5
  let gMcPrompt := mustApply (mustApply (mustApply gMc1 ⟨0⟩ .accept) ⟨0⟩ .accept) ⟨0⟩ .pay
  let libUntouchedBeforeSac := (gMcPrompt.player ⟨0⟩).library.size == 2
  let gMcDone := Idle.settle (entChooseCostObjects gMcPrompt ⟨0⟩ #[mcBears[0]!]) 40
  let dynMillOk :=
    libUntouchedBeforeSac &&
    ((gMcDone.permanentsOf ⟨0⟩).filter (fun o => gMcDone.isCreature o)).size == 1 &&
    (gMcDone.player ⟨0⟩).library.size == 0 &&
    (gMcDone.player ⟨0⟩).hand.size == 1 &&
    (gMcDone.player ⟨0⟩).graveyard.size == 3 && -- 1 sacrificed Bear + 1 milled card + 1 resolved spell
    (gMcDone.player ⟨0⟩).life == 23
  -- (e4b) `Entwine—Mill 2` + `Entwine—Sacrifice a land` with 1 card in library + Nexus Swamp + Rest in Peace:
  -- Sacrifice runs FIRST and pauses at `.chooseReplacement` while library still has 1 card!
  -- Exile branch: library stays 1 < 2 -> reverses cleanly under CR 734.1 (spell back in hand, land on bf!).
  -- Shuffle branch: Nexus Swamp shuffles into library (growing 1 -> 2!) -> Mill 2 SUCCEEDS & spell resolves!
  let gLib1 := addToLibraryTop (entClearLibrary entMain ⟨0⟩) entBear ⟨0⟩
  let gMs0 := addPermanent (addPermanent gLib1 entRestInPeace ⟨1⟩ ⟨1⟩) entShuffleSwamp ⟨0⟩ ⟨0⟩
  let msLand := (namedPermanent gMs0 "Nexus Swamp Entwine Test").id
  let (gMs1, _) := entCastInHand gMs0 ⟨0⟩ entMillTwoAndSacLand 5
  let gMsSacPrompt := mustApply (mustApply (mustApply gMs1 ⟨0⟩ .accept) ⟨0⟩ .accept) ⟨0⟩ .pay
  let gMsReplPause := entChooseCostObjects gMsSacPrompt ⟨0⟩ #[msLand]
  let replOrderOk :=
    (gMsSacPrompt.player ⟨0⟩).library.size == 1 &&
    match gMsReplPause.pending with
    | .chooseReplacement p choices =>
      let exOpt? := choices.find? (fun c => c.kind == .exileAllGraveyard)
      let shOpt? := choices.find? (fun c => c.kind == .shuffleIntoLibraryInsteadOfGraveyard)
      match exOpt?, shOpt? with
      | some exId, some shId =>
        let gEx := Idle.settle (mustApply gMsReplPause p (.chooseReplacement exId)) 40
        let gSh := Idle.settle (mustApply gMsReplPause p (.chooseReplacement shId)) 40
        gEx.stack.isEmpty && (gEx.player ⟨0⟩).library.size == 1 &&
        onBattlefield gEx "Nexus Swamp Entwine Test" &&
        (gEx.handObjects ⟨0⟩).any (·.name == "Mill Two Sac Land Entwine Test") &&
        (gEx.player ⟨0⟩).life == 20 && (gEx.player ⟨1⟩).life == 20 &&
        gSh.stack.isEmpty && !onBattlefield gSh "Nexus Swamp Entwine Test" &&
        (gSh.player ⟨0⟩).life == 22 && (gSh.player ⟨1⟩).life == 18 && !gSh.over
      | _, _ => false
    | _ => false
  dynMillOk && replOrderOk

-- ============================================================================
-- 7. CR 601.2b/f, CR 118.9d, CR 608.2b, CR 734.1 Reversal, & Replacement Pauses
-- ============================================================================

#guard
  let gDeck := [0, 1, 2, 3].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (a) Illegal mode target skips Entwine (Betrayal of Flesh with empty graveyard -> opens chooseMode directly!)
  let gNoGy := addPermanent gDeck entBear ⟨1⟩ ⟨1⟩
  let (gNoGy1, _) := entCastInHand gNoGy ⟨0⟩ entBetrayalOfFlesh 10
  let skipIllegalModeOk :=
    match gNoGy1.pending with
    | .chooseMode ⟨0⟩ => true
    | _ => false
  -- (b) Non-modal spell ignores Entwine (no entwine prompt)
  let (gNm1, _) := entCastInHand gDeck ⟨0⟩ entNonModal 5
  let nonModalOk := !entHasSinglePrompt gNm1 && gNm1.pending == .activateManaAbilities ⟨0⟩
  -- (c) CR 608.2b partial target fizzle: Barbed Lightning entwined targeting Bear + P1; Bear leaves
  -- before resolution -> P1 STILL takes 3 damage!
  let gPf0 := addPermanent gDeck entBear ⟨1⟩ ⟨1⟩
  let pfBear := (namedPermanent gPf0 "Bear Entwine Test").id
  let (gPf1, _) := entCastInHand gPf0 ⟨0⟩ entBarbedLightning 10
  let gPf2 := mustApply (mustApply (mustApply (mustApply gPf1 ⟨0⟩ .accept) ⟨0⟩ (.target (.permanent pfBear))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let (gPf3, _) := gPf2.move pfBear .exile none
  let gPf4 := Idle.settle gPf3 40
  let partialFizzleOk := (gPf4.player ⟨1⟩).life == 17
  -- (d) CR 601.2f cost reduction & increase apply to mana Entwine (not non-mana):
  -- Barbed Lightning ({2}{R} + Entwine {2} = {4}{R}) with Electromancer (-{1}) -> {3}{R} (4 red mana suffices!).
  -- With Thalia (+{1}) -> {5}{R} (5 red mana fails/reverses, 6 red mana succeeds!).
  let gRed0 := addPermanent (addPermanent gDeck entElectromancer ⟨0⟩ ⟨0⟩) entBear ⟨1⟩ ⟨1⟩
  let redBear := (namedPermanent gRed0 "Bear Entwine Test").id
  let (gRed1, _) := entCastInHand (withMana gRed0 ⟨0⟩ .red 4) ⟨0⟩ entBarbedLightning 0
  let gRed2 := Idle.settle (mustApply (mustApply (mustApply (mustApply gRed1 ⟨0⟩ .accept) ⟨0⟩ (.target (.permanent redBear))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gTax0 := addPermanent (addPermanent gDeck entThalia ⟨1⟩ ⟨1⟩) entBear ⟨1⟩ ⟨1⟩
  let taxBear := (namedPermanent gTax0 "Bear Entwine Test").id
  let (gTaxFail1, _) := entCastInHand (withMana gTax0 ⟨0⟩ .red 5) ⟨0⟩ entBarbedLightning 0
  let gTaxFail2 := mustApply (mustApply (mustApply (mustApply gTaxFail1 ⟨0⟩ .accept) ⟨0⟩ (.target (.permanent taxBear))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let costModOk :=
    !onBattlefield gRed2 "Bear Entwine Test" && (gRed2.player ⟨1⟩).life == 17 &&
    (gTaxFail2.handObjects ⟨0⟩).any (·.name == "Barbed Lightning Test") && gTaxFail2.stack.isEmpty
  skipIllegalModeOk && nonModalOk && partialFizzleOk && costModOk

#guard
  let gDeck := [0, 1, 2, 3].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (e) CR 118.9d alternative costs + Entwine:
  -- (e1) Free `{0}` modal spell with non-mana Entwine (no mana window, goes straight to sacrifice 2 lands!)
  let gZero0 := addPermanent (addPermanent gDeck entSwamp ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩
  let zLands := (gZero0.permanentsOf ⟨0⟩).filter (fun o => gZero0.isLand o) |>.map (·.id)
  let (gZero1, _) := entCastInHand gZero0 ⟨0⟩ entFreeZeroModal 0
  let gZero2 := mustApply gZero1 ⟨0⟩ .accept
  let gZero3 := Idle.settle (entChooseCostObjects gZero2 ⟨0⟩ zLands) 40
  -- (e2) Flashback + Entwine (exiles on resolution, pays flashback mana + 3 life!)
  let gFb0 := addToGraveyard (entEveryColor gDeck ⟨0⟩ 6) entFlashbackEntwine ⟨0⟩
  let fbId := (namedGraveyardCard gFb0 ⟨0⟩ "Flashback Entwine Test").id
  let gFb1 := mustApply gFb0 ⟨0⟩ (.cast fbId)
  let gFb2 := Idle.settle (mustApply (mustApply gFb1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  -- (e3) Alternative cost with life payment (Spectacle {B}, Pay 2 life) + Entwine (Pay 3 life) = 5 total life!
  let gAltL0 := gDeck.record (GameEvent.life gDeck.turnNumber ⟨1⟩ 1 false false false (.gameRule .spellCast))
  let (gAltL1, _) := entCastInHand gAltL0 ⟨0⟩ entAltLifeModal 5
  let gAltL2 := mustApply gAltL1 ⟨0⟩ .accept -- Entwine: +3 life
  let gAltL3 := mustApply gAltL2 ⟨0⟩ (.announceAlternativeCast true) -- Spectacle: +2 life (must NOT clobber Entwine's 3 life!)
  let gAltL4 := Idle.settle (mustApply gAltL3 ⟨0⟩ .pay) 40
  -- (e4) Alternative cost with non-mana pick (Escape exile 2) + Entwine non-mana pick (exile 2) = 4 disjoint cards!
  let gEscBase := [0, 1, 2, 3].foldl (fun acc _ => addToGraveyard acc entRedCard ⟨0⟩) gDeck
  let gEsc3Base := [0, 1, 2].foldl (fun acc _ => addToGraveyard acc entRedCard ⟨0⟩) gDeck
  let gEsc0 := addToGraveyard (entEveryColor gEscBase ⟨0⟩ 6) entAltNonManaModal ⟨0⟩
  let escId := (namedGraveyardCard gEsc0 ⟨0⟩ "Alt NonMana Entwine Test").id
  let escPool := (gEsc0.player ⟨0⟩).graveyard.filter (· != escId)
  let gEsc1 := mustApply (mustApply (mustApply gEsc0 ⟨0⟩ (.cast escId)) ⟨0⟩ .accept) ⟨0⟩ .pay
  let gEsc2 := entChooseCostObjects gEsc1 ⟨0⟩ (escPool.extract 0 2)
  let gEsc3 := Idle.settle (entChooseCostObjects gEsc2 ⟨0⟩ (escPool.extract 2 4)) 40
  -- With only 3 other GY cards (not 4 disjoint), CR 118.10 / 734.1 reverses!
  let gEscShort0 := addToGraveyard (entEveryColor gEsc3Base ⟨0⟩ 6) entAltNonManaModal ⟨0⟩
  let escShortId := (namedGraveyardCard gEscShort0 ⟨0⟩ "Alt NonMana Entwine Test").id
  let gEscShort1 := mustApply (mustApply (mustApply gEscShort0 ⟨0⟩ (.cast escShortId)) ⟨0⟩ .accept) ⟨0⟩ .pay
  ((gZero3.permanentsOf ⟨0⟩).filter (fun o => gZero3.isLand o)).isEmpty &&
  (gZero3.player ⟨0⟩).hand.size == 1 && (gZero3.player ⟨0⟩).life == 22 &&
  (gFb2.objects.filter (fun o => o.zone == .exile && o.name == "Flashback Entwine Test")).size == 1 &&
  (gFb2.player ⟨0⟩).life == 17 && (gFb2.player ⟨1⟩).life == 18 &&
  (gAltL4.player ⟨0⟩).life == 15 && (gAltL4.player ⟨0⟩).hand.size == 1 &&
  (gEsc3.objects.filter (·.zone == .exile)).size == 4 && (gEsc3.player ⟨1⟩).life == 18 &&
  gEscShort1.stack.isEmpty && (gEscShort1.player ⟨0⟩).graveyard.contains escShortId

#guard
  let gDeck := [0, 1, 2, 3].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (f) CR 734.1 illegal-cast reversals:
  -- (f1) Betrayal of Flesh with only 2 lands (needs 3)
  let gRevL0 := addPermanent (addPermanent (addPermanent (addToGraveyard gDeck entDragon ⟨0⟩) entBear ⟨1⟩ ⟨1⟩) entSwamp ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩
  let (gRevL1, _) := entCastInHand gRevL0 ⟨0⟩ entBetrayalOfFlesh 10
  let gRevL2 := mustApply (mustApply (mustApply (mustApply gRevL1 ⟨0⟩ .accept)
    ⟨0⟩ (.target (.permanent (namedPermanent gRevL0 "Bear Entwine Test").id)))
    ⟨0⟩ (.target (.card (namedGraveyardCard gRevL0 ⟨0⟩ "Dragon Entwine Test").id))) ⟨0⟩ .pay
  (gRevL2.handObjects ⟨0⟩).any (·.name == "Betrayal of Flesh Test") && gRevL2.stack.isEmpty

#guard
  let gDeck := [0, 1, 2, 3].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (f2) cantSacrificeObject prevents sacrificing lands
  let gRevSac0 := addPermanent (addPermanent (addPermanent gDeck entCantSacAura ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩
  let (gRevSac1, _) := entCastInHand gRevSac0 ⟨0⟩ entSolarTide 10
  let gRevSac2 := mustApply (mustApply gRevSac1 ⟨0⟩ .accept) ⟨0⟩ .pay
  (gRevSac2.handObjects ⟨0⟩).any (·.name == "Solar Tide Test") && gRevSac2.stack.isEmpty

#guard
  let gDeck := [0, 1, 2, 3].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (f3) cantLoseLife / lifeTotalCantChange prevents paying 3 life
  let gRevLife0 := addPermanent gDeck entCantLoseLife ⟨0⟩ ⟨0⟩
  let (gRevLife1, _) := entCastInHand gRevLife0 ⟨0⟩ entPayLife 5
  let gRevLife2 := mustApply (mustApply gRevLife1 ⟨0⟩ .accept) ⟨0⟩ .pay
  (gRevLife2.handObjects ⟨0⟩).any (·.name == "Blood Pact Entwine Test") && gRevLife2.stack.isEmpty

#guard
  let gDeck := [0, 1, 2, 3].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (f4) Empty hand cannot pay Discard a card
  let (gRevDisc1, _) := entCastInHand gDeck ⟨0⟩ entDiscardOne 5
  let gRevDisc2 := mustApply (mustApply gRevDisc1 ⟨0⟩ .accept) ⟨0⟩ .pay
  (gRevDisc2.handObjects ⟨0⟩).any (·.name == "Discard Entwine Test") && gRevDisc2.stack.isEmpty

#guard
  -- (f5) 2-card library cannot pay Mill three cards (CR 118.3 / 701.17b)
  let gShortLib := addToLibraryTop (addToLibraryTop (entClearLibrary entMain ⟨0⟩) entBear ⟨0⟩) entBear ⟨0⟩
  let (gRevMill1, _) := entCastInHand gShortLib ⟨0⟩ entMillThree 5
  let gRevMill2 := mustApply (mustApply gRevMill1 ⟨0⟩ .accept) ⟨0⟩ .pay
  (gRevMill2.handObjects ⟨0⟩).any (·.name == "Mill Entwine Test") && gRevMill2.stack.isEmpty &&
  (gRevMill2.player ⟨0⟩).library.size == 2

#guard
  let gDeck := [0, 1, 2, 3].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (e5) CR 118.9d without-paying-mana-cost (Omniscience) + Entwine:
  -- Casting Barbed Lightning ({2}{R}, Entwine {2}) with only {2} mana in pool pays {0} + {2} = {2}!
  -- Casting Solar Tide ({4}{W}{W}, Entwine—Sacrifice two lands) with 0 mana pays {0} + sacrifices 2 lands!
  let gOmni0 := addPermanent (addPermanent gDeck entOmniscience ⟨0⟩ ⟨0⟩) entBear ⟨1⟩ ⟨1⟩
  let omniBear := (namedPermanent gOmni0 "Bear Entwine Test").id
  let (gOmni1, _) := entCastInHand (withMana gOmni0 ⟨0⟩ .red 2) ⟨0⟩ entBarbedLightning 0
  let gOmni2 := mustApply gOmni1 ⟨0⟩ .accept
  let gOmni3 := mustApply gOmni2 ⟨0⟩ (.announceAlternativeCast true)
  let gOmni4 := mustApply (mustApply gOmni3 ⟨0⟩ (.target (.permanent omniBear))) ⟨0⟩ (.target (.player ⟨1⟩))
  let gOmni5 := Idle.settle (mustApply gOmni4 ⟨0⟩ .pay) 40
  let gOmniSac0 := addPermanent (addPermanent (addPermanent gDeck entOmniscience ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩
  let omniLands := (gOmniSac0.permanentsOf ⟨0⟩).filter (fun o => gOmniSac0.isLand o) |>.map (·.id)
  let (gOmniSac1, _) := entCastInHand gOmniSac0 ⟨0⟩ entSolarTide 0
  let gOmniSac2 := mustApply (mustApply gOmniSac1 ⟨0⟩ .accept) ⟨0⟩ (.announceAlternativeCast true)
  let gOmniSac3 := Idle.settle (entChooseCostObjects gOmniSac2 ⟨0⟩ omniLands) 40
  !onBattlefield gOmni5 "Bear Entwine Test" && (gOmni5.player ⟨1⟩).life == 17 &&
  (gOmni5.player ⟨0⟩).manaPool.total == 0 &&
  ((gOmniSac3.permanentsOf ⟨0⟩).filter (fun o => gOmniSac3.isLand o)).isEmpty &&
  gOmniSac3.stack.isEmpty

#guard
  let gDeck := [0, 1, 2, 3].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (g) Rest in Peace replacement exiles sacrificed lands instead of graveyard while paying Entwine,
  -- AND non-commuting double replacement (Rest in Peace + Nexus Swamp shuffle-into-library) PAUSES
  -- mid-continueCostPicksWith at `.chooseReplacement` and resumes cleanly along BOTH branches!
  let gRip0 := addPermanent (addPermanent (addPermanent gDeck entRestInPeace ⟨1⟩ ⟨1⟩) entSwamp ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩
  let ripLands := (gRip0.permanentsOf ⟨0⟩).filter (fun o => gRip0.isLand o) |>.map (·.id)
  let (gRip1, _) := entCastInHand gRip0 ⟨0⟩ entSolarTide 10
  let gRip2 := mustApply (mustApply gRip1 ⟨0⟩ .accept) ⟨0⟩ .pay
  let gRip3 := Idle.settle (entChooseCostObjects gRip2 ⟨0⟩ ripLands) 40
  let ripOk :=
    (gRip3.objects.filter (fun o => o.zone == .exile && o.name == "Swamp")).size == 2 &&
    (gRip3.objects.filter (fun o => o.zone == .exile && o.name == "Solar Tide Test")).size == 1
  let gDbl0 := addPermanent (addPermanent (addPermanent gDeck entRestInPeace ⟨1⟩ ⟨1⟩) entSwamp ⟨0⟩ ⟨0⟩) entShuffleSwamp ⟨0⟩ ⟨0⟩
  let dblLands := (gDbl0.permanentsOf ⟨0⟩).filter (fun o => gDbl0.isLand o) |>.map (·.id)
  let (gDbl1, _) := entCastInHand gDbl0 ⟨0⟩ entSolarTide 10
  let gDbl2 := mustApply (mustApply gDbl1 ⟨0⟩ .accept) ⟨0⟩ .pay
  let gDblPause := entChooseCostObjects gDbl2 ⟨0⟩ dblLands
  let dblOk :=
    match gDblPause.pending with
    | .chooseReplacement p choices =>
      let exOpt? := choices.find? (fun c => c.kind == .exileAllGraveyard)
      let shOpt? := choices.find? (fun c => c.kind == .shuffleIntoLibraryInsteadOfGraveyard)
      match exOpt?, shOpt? with
      | some exId, some shId =>
        let gEx := Idle.settle (mustApply gDblPause p (.chooseReplacement exId)) 40
        let gSh := Idle.settle (mustApply gDblPause p (.chooseReplacement shId)) 40
        (gEx.objects.filter (fun o => o.zone == .exile && o.name == "Nexus Swamp Entwine Test")).size == 1 &&
        gEx.stack.isEmpty && gEx.proposedSpell.isNone &&
        (gSh.objects.filter (fun o => o.zone == .library ⟨0⟩ && o.name == "Nexus Swamp Entwine Test")).size == 1 &&
        gSh.stack.isEmpty && gSh.proposedSpell.isNone
      | _, _ => false
    | _ => false
  ripOk && dblOk

-- ============================================================================
-- 8. CR 707.10 Stack Copy, Layers 3 & 6, Multiplayer/2HG, & Replay Determinism
-- ============================================================================

#guard
  let gDeck := [0, 1, 2, 3].foldl (fun acc _ => addToLibraryTop acc entBear ⟨0⟩) entMain
  -- (a) CR 707.10 copying an entwined spell preserves ALL modes & wasEntwined without re-paying!
  let gCp0 := addPermanent (addPermanent gDeck entBear ⟨1⟩ ⟨1⟩) entDragon ⟨1⟩ ⟨1⟩
  let cpBear := (namedPermanent gCp0 "Bear Entwine Test").id
  let (gCp1, spOrig) := entCastInHand gCp0 ⟨0⟩ entBarbedLightning 10
  let gCp2 := mustApply (mustApply (mustApply (mustApply gCp1 ⟨0⟩ .accept) ⟨0⟩ (.target (.permanent cpBear))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gCp3 := addToHand (entEveryColor gCp2 ⟨0⟩ 4) entCopySpellCard ⟨0⟩
  let twId := (handCardNamed gCp3 ⟨0⟩ "Twincast Entwine Test").id
  let gCp4 := mustApply (mustApply (mustApply gCp3 ⟨0⟩ (.cast twId)) ⟨0⟩ (.target (.card spOrig))) ⟨0⟩ .pay
  -- Resolve Twincast (decline retarget -> copy deals 3 to Bear + 3 to P1, then original deals 3 to P1 -> P1 at 14!)
  let gCp5 := mustApply (mustApply gCp4 ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCp6 := Idle.settle (mustApply gCp5 ⟨0⟩ .decline) 40
  let copyOk := (gCp6.player ⟨1⟩).life == 14 && !onBattlefield gCp6 "Bear Entwine Test"
  -- (b) Layer 6 static spell-keyword grant + Layer 6 stack loseKeywords + printed+granted any-or-all!
  let gGr0 := addPermanent gDeck entStaticGrantEntwine ⟨0⟩ ⟨0⟩
  let (gGr1, spGr) := entCastInHand gGr0 ⟨0⟩ entPlainModal 5
  let gGr2 := Idle.settle (mustApply (mustApply gGr1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let gStp0 := addPermanent gDeck entStackStripEntwine ⟨1⟩ ⟨1⟩
  let (gStp1, _) := entCastInHand gStp0 ⟨0⟩ entPayLife 5
  let gDualGr0 := addPermanent (addPermanent gDeck entStaticGrantSacEntwine ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩
  let dgrLand := (namedPermanent gDualGr0 "Swamp").id
  let (gDualGr1, _) := entCastInHand gDualGr0 ⟨0⟩ entBarbedLightning 10
  let gDualGr0WithBear := addPermanent (withMana gDualGr0 ⟨0⟩ .red 10) entBear ⟨1⟩ ⟨1⟩
  let dgrBear := (namedPermanent gDualGr0WithBear "Bear Entwine Test").id
  let (gDualGr2, _) := entCastInHand gDualGr0WithBear ⟨0⟩ entBarbedLightning 0
  -- Decline printed `{2}`, accept granted `Sacrifice a land` -> pays {2}{R} (3 mana) + sacrifices land!
  let gDualGrDeclAcc := mustApply (mustApply (mustApply (mustApply (mustApply gDualGr2 ⟨0⟩ .decline) ⟨0⟩ .accept)
    ⟨0⟩ (.target (.permanent dgrBear))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gDualGrDeclAccDone := Idle.settle (entChooseCostObjects gDualGrDeclAcc ⟨0⟩ #[dgrLand]) 40
  -- Accept BOTH printed `{2}` AND granted `Sacrifice a land` -> pays {4}{R} (5 mana) AND sacrifices land!
  let gDualGrBoth := mustApply (mustApply (mustApply (mustApply (mustApply gDualGr2 ⟨0⟩ .accept) ⟨0⟩ .accept)
    ⟨0⟩ (.target (.permanent dgrBear))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gDualGrBothDone := Idle.settle (entChooseCostObjects gDualGrBoth ⟨0⟩ #[dgrLand]) 40
  -- Two identical Layer-6 grants of `Entwine {1}` on a plain modal spell -> paying both adds `{2}`!
  let gDblGrant0 := addPermanent (addPermanent (withMana gDeck ⟨0⟩ .red 6) entStaticGrantEntwine ⟨0⟩ ⟨0⟩) entStaticGrantEntwine ⟨0⟩ ⟨0⟩
  let (gDblGrant1, _) := entCastInHand gDblGrant0 ⟨0⟩ entPlainModal 0
  let gDblGrant2 := Idle.settle (mustApply (mustApply (mustApply gDblGrant1 ⟨0⟩ .accept) ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  -- (b2) One-shot next-spell Entwine grant (`PlayerRule.nextSpellHasKeyword`) grants Entwine to the
  -- first instant cast and is consumed before the second!
  let gNxt0 := gDeck.createEffect (.playerRule ⟨0⟩
    (.nextSpellHasKeyword (.hasType .instant) (Keyword.entwine (CostSpec.ofGeneric 1))) .untilEndOfTurn)
  let (gNxt1, spNxt) := entCastInHand gNxt0 ⟨0⟩ entPlainModal 5
  let gNxt2 := Idle.settle (mustApply (mustApply gNxt1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let (gNxtSecond, _) := entCastInHand gNxt2 ⟨0⟩ entPlainModal 5
  let nextGrantOk :=
    entHasSinglePrompt gNxt1 && GameEvent.wasEntwined gNxt2.events spNxt &&
    (gNxt2.player ⟨0⟩).hand.size == 1 && (gNxt2.player ⟨1⟩).life == 18 &&
    !entHasSinglePrompt gNxtSecond && (match gNxtSecond.pending with | .chooseMode ⟨0⟩ => true | _ => false)
  let layer6Ok :=
    entHasSinglePrompt gGr1 && (gGr2.player ⟨0⟩).hand.size == 1 && (gGr2.player ⟨1⟩).life == 18 &&
    GameEvent.wasEntwined gGr2.events spGr &&
    nextGrantOk &&
    !entHasSinglePrompt gStp1 && (match gStp1.pending with | .chooseMode ⟨0⟩ => true | _ => false) &&
    !entHasSinglePrompt gDualGr1 && -- no creature on bf so mode 0 unchoosable -> skips entwine!
    entPromptCost? gDualGr2 == some (CostSpec.ofGeneric 2) &&
    (gDualGrDeclAccDone.player ⟨0⟩).manaPool.total == 7 &&
    !onBattlefield gDualGrDeclAccDone "Swamp" && !onBattlefield gDualGrDeclAccDone "Bear Entwine Test" &&
    (gDualGrDeclAccDone.player ⟨1⟩).life == 17 &&
    (gDualGrBothDone.player ⟨0⟩).manaPool.total == 5 &&
    !onBattlefield gDualGrBothDone "Swamp" && !onBattlefield gDualGrBothDone "Bear Entwine Test" &&
    (gDualGrBothDone.player ⟨1⟩).life == 17 &&
    (gDblGrant2.player ⟨0⟩).manaPool.total == 2 && (gDblGrant2.player ⟨0⟩).hand.size == 1 &&
    (gDblGrant2.player ⟨1⟩).life == 18
  -- (c) Layer 3 TextChange on Entwine cost ("Discard a blue card" -> "Discard a red card")!
  let gTc0 := addToHand gDeck entRedCard ⟨0⟩
  let tcRedId := (handCardNamed gTc0 ⟨0⟩ "Red Filler Entwine Test").id
  let (gTc1, tcSpId) := entCastInHand gTc0 ⟨0⟩ entColorWordSac 5
  -- Cast pauses at `.chooseX` with `tcSpId` on stack; apply Layer 3 text change to `tcSpId` before `.entwine` opens!
  let gTc2 := gTc1.createEffect (.layered (.objects #[tcSpId]) (.text (.replaceColorWord .blue .red)) .indefinite)
  let gTc3 := mustApply (mustApply (mustApply gTc2 ⟨0⟩ (.chooseX 1)) ⟨0⟩ .accept) ⟨0⟩ .pay
  let gTc4 := Idle.settle (entChooseCostObjects gTc3 ⟨0⟩ #[tcRedId]) 40
  let textChangeOk := (gTc4.player ⟨0⟩).life == 22 && (gTc4.player ⟨0⟩).hand.size == 1 &&
    (gTc4.player ⟨0⟩).graveyard.size == 2
  -- (d) 3-player FFA CR 800.4a departure mid-first & mid-second `.entwine` prompt!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p30 := g3p0.activePlayer
  let (g3pSingle, _) := entCastInHand g3p0 p30 entPayLife 5
  let g3pSingleDep := mustApply g3pSingle p30 .concede
  let (g3pMulti1, _) := entCastInHand g3p0 p30 entDistinctDual 5
  let g3pMulti2 := mustApply g3pMulti1 p30 .accept
  let g3pMultiDep := mustApply g3pMulti2 p30 .concede
  let ffaOk :=
    entHasSinglePrompt g3pSingle && g3pSingleDep.proposedSpell.isNone && g3pSingleDep.pending == .none &&
    entHasSinglePrompt g3pMulti2 && g3pMultiDep.proposedSpell.isNone && g3pMultiDep.pending == .none
  -- (e) Two-Headed Giant (CR 810.5): teammate cannot answer Entwine prompt or sacrifice caster's lands
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let pA := g2h0.activePlayer
  let pMate := (g2h0.livingPlayers.find? fun pl => pl.id != pA && g2h0.areTeammates pA pl.id).get!.id
  let g2h1 := addPermanent (addPermanent (addToLibraryTop g2h0 entBear pA) entSwamp pA pA) entSwamp pMate pMate
  let (g2h2, _) := entCastInHand g2h1 pA entSolarTide 10
  let mateRejected := entIsErr (g2h2.applyAction pMate .accept)
  -- P0 only controls 1 Swamp (teammate controls the other), so trying to pay Entwine—Sacrifice two lands reverses!
  let g2h3 := mustApply (mustApply g2h2 pA .accept) pA .pay
  let twoHgOk :=
    mateRejected && (g2h3.handObjects pA).any (·.name == "Solar Tide Test") && g2h3.stack.isEmpty
  -- (f) Deterministic Game.replayEvents across Entwine casting, land sacrifice, and resolution!
  let gRp0 := addPermanent (addPermanent (addToLibraryTop gDeck entBear ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩) entSwamp ⟨0⟩ ⟨0⟩
  let rpLands := (gRp0.permanentsOf ⟨0⟩).filter (fun o => gRp0.isLand o) |>.map (·.id)
  let (gRp1, _) := entCastInHand gRp0 ⟨0⟩ entSolarTide 10
  let gRp2 := Idle.settle (entChooseCostObjects (mustApply (mustApply gRp1 ⟨0⟩ .accept) ⟨0⟩ .pay) ⟨0⟩ rpLands) 40
  let replayed := gRp0.replayEvents (gRp2.events.extract gRp0.events.size gRp2.events.size)
  let replayOk :=
    replayed.events.size == gRp2.events.size &&
    ((replayed.permanentsOf ⟨0⟩).filter (fun o => replayed.isLand o)).isEmpty &&
    (replayed.player ⟨0⟩).graveyard.size == (gRp2.player ⟨0⟩).graveyard.size &&
    replayed.stack.isEmpty
  copyOk && layer6Ok && textChangeOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Entwine
end

/-! ## Consolidated from `Bolster.lean` -/

section
/-!
# Bolster (CR 701.39)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 701.39 (`701.39a`), CR 101.4 (APNAP multi-player),
and related rules interactions:
- Parser, AST (`PlayerOp.bolster`), `HasTextChange` functoriality (CR 612.2 / 613.1c),
  negative parse guards, verbatim official Gatherer fixtures (*Cached Defenses*,
  *Dromoka's Gift*, *Honor's Reward*, *Abzan Advantage*, *Map the Wastes*,
  *Scale Blessing*, *Abzan Skycaptain*, *Anafenza, Kin-Tree Spirit*,
  *Dromoka, the Eternal*, *Elite Scaleguard*, *Dragonscale General*,
  *Gleam of Authority*), reminder-text stripping, `{X}` / optional / subject forms
  (`Each player bolsters N`, `Each opponent bolsters N`, `Target player bolsters N`),
  and `renderFullOracle` structural `BEq CardDef` round-trips
- Core CR 701.39a least-toughness selection:
  - Single creature auto-selected without prompt; strict least toughness among multiple
    creatures (power ignored when toughness is strictly smaller)
  - Zero creatures controlled: no prompt, no counters, remaining spell clauses still resolve
  - Interactive tie-breaking (`ObjectChoiceAction.chooseBolsterTarget`): rejects decline,
    multi-creature splitting, strictly higher-toughness creatures, opponent creatures,
    and wrong-player answers; accepts any tied creature and puts all `N` `+1/+1` counters
    on that single creature
  - Sequential Bolster (`"Bolster 2. Bolster 2."`, multiple *Dromoka, the Eternal* attack
    triggers, and *Scale Blessing* `", then "` chaining) re-evaluating live toughness
- Non-targeting (CR 115.10a: Shroud, Hexproof, Protection from color/everything, no Ward,
  no crime), marked damage invariance (CR 120.3e / 208.2 / 613.4), mid-resolution negative toughness before
  SBAs (CR 107.1b / 704.3), `Bolster 0` / *Dragonscale General* (`X = 0` vs. `X > 0`
  evaluated at resolution, bolstered creature need not be tapped, no `"one or more"`
  counter events/replacements/triggers when `X = 0`), and spell `{X}` (incl. CR 107.3b
  free cast forcing `X = 0`)
- Layer 1a–7d interactions: noncreature exclusion & crewed Vehicle inclusion (Layer 4),
  phased-out exclusion (CR 702.26b), Morph face-down `2/2` & face-up response (CR 708.2a),
  Layer 7a CDA, Layer 7b base P/T setting, Layer 7c anthems/pumps/counters & CR 704.5q
  `-1 / -1` annihilation, Layer 7d P/T switching, Layer 6 *Gleam of Authority* activated grant,
  Layer 3 text changes on dynamic `where X is ...` bolster counts, mid-stack responses
  (removal, pump, *Dress Down* CR 113.7a), *Abzan Skycaptain* dies trigger, *Abzan Advantage*
  target-fizzle (CR 608.2b) vs. 0-enchantment resolution, *Anafenza, Kin-Tree Spirit* ETB
  watcher, *Elite Scaleguard* ETB + attack tap, and *Map the Wastes* tutor + bolster
- CR 616.1 counter replacements (*Doubling Season*, *Hardened Scales*, non-commuting
  interactive ordering, pause-safe *Scale Blessing* continuation), CR 101.2 *Solemnity*
  (mandatory least-toughness choice even when prevented vs. tied choice with one prevented),
  CR 122.6 counter-placement triggers, and CR 603.2d *Panharmonicon* trigger doubling
- CR 101.4 two-phase APNAP multi-player `"Each player bolsters N"` (simultaneous single
  batch, pause-safe across non-commuting CR 616.1 replacements), `"Target player bolsters N"`,
  `"Each opponent bolsters N"`, `"You may bolster N"`, 3-player FFA CR 800.4a departure
  mid-choice (both choosing-player departure and non-choosing-player departure breaking a tie),
  Two-Headed Giant per-head control isolation (CR 810.5), CR 724 controlling another player,
  and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Bolster
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def bolMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def bolEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def bolRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def bolIsErr {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def bolGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def bolEventBatch? : GameEvent → Option BatchId
  | .rules _ _ _ b => b
  | .engine _ _ b => b

private def bolPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def bolPassAll (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.pending != .none || g.over || g.stack.isEmpty then g
      else
        let preStack := g.stack.size
        let actor := (g.controllingPlayerOf? g.priority).getD g.priority
        let g1 := mustApply g actor .pass
        if g1.stack.size < preStack || g1.pending != .none then g1
        else go g1 n
  go g 12

private def bolCastToStack (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := bolPassTo g p
  let g1 := addToHand (bolEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  match g2.pending with
  | .activateManaAbilities _ => mustApply g2 p .pay
  | _ => g2

private def bolCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  Idle.settle (bolCastToStack g p card) 60

private def bolCastXToStack (g : Game) (p : PlayerId) (card : CardDef) (x : Nat) : Game :=
  let g0 := bolPassTo g p
  let g1 := addToHand (bolEveryColor g0 p (x + 12)) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := mustApply g2 p (.chooseX x)
  mustApply g3 p .pay

private def bolCastTargetPlayer (g : Game) (p : PlayerId) (card : CardDef) (tgt : PlayerId) : Game :=
  let g0 := bolPassTo g p
  let g1 := addToHand (bolEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := mustApply g2 p (.target (.player tgt))
  mustApply g3 p .pay

private def bolCastTargetPerm (g : Game) (p : PlayerId) (card : CardDef) (tgt : ObjectId) : Game :=
  let g0 := bolPassTo g p
  let g1 := addToHand (bolEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := mustApply g2 p (.target (.permanent tgt))
  mustApply g3 p .pay

private def bolAdvanceToStep (g : Game) (targetStep : Step) (owner : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if g.step == targetStep && g.activePlayer == owner && g.stack.isEmpty && g.pending == .none then g
      else
        let g' :=
          if g.pending == .none then mustApply g g.priority .pass
          else if g.step == targetStep && g.activePlayer == owner then g
          else Idle.settle g 20
        if g' == g then g else go g' n
  go g 160

private def bolAdvanceToNextTurnMain (g : Game) (owner : PlayerId) : Game :=
  let startTurn := g.turnNumber
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if g.turnNumber > startTurn && g.activePlayer == owner && g.step == .precombatMain &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let g' :=
          if g.pending == .none then
            let actor := (g.controllingPlayerOf? g.priority).getD g.priority
            mustApply g actor .pass
          else Idle.settle g 20
        go g' n
  go g 160

/-! ### Official Gatherer & Synthetic Bolster Fixtures -/

private def bolCachedDefenses : CardDef :=
  fromOracle [
    "Cached Defenses", "{2}{G}", "Sorcery",
    "Bolster 3. (Choose a creature with the least toughness among creatures you control and put three +1/+1 counters on it.)"
  ]

private def bolDromokasGift : CardDef :=
  fromOracle [
    "Dromoka's Gift", "{4}{G}", "Instant",
    "Bolster 4. (Choose a creature with the least toughness among creatures you control and put four +1/+1 counters on it.)"
  ]

private def bolHonorsReward : CardDef :=
  fromOracle [
    "Honor's Reward", "{2}{W}", "Instant",
    "You gain 4 life. Bolster 2. (Choose a creature with the least toughness among creatures you control and put two +1/+1 counters on it.)"
  ]

private def bolAbzanAdvantage : CardDef :=
  fromOracle [
    "Abzan Advantage", "{1}{W}", "Instant",
    "Target player sacrifices an enchantment.",
    "Bolster 1. (Choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)"
  ]

private def bolMapTheWastes : CardDef :=
  fromOracle [
    "Map the Wastes", "{2}{G}", "Sorcery",
    "Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "Bolster 1. (Choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)"
  ]

private def bolScaleBlessing : CardDef :=
  fromOracle [
    "Scale Blessing", "{3}{W}", "Instant",
    "Bolster 1, then put a +1/+1 counter on each creature you control with a +1/+1 counter on it. (To bolster 1, choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)"
  ]

private def bolAbzanSkycaptain : CardDef :=
  fromOracle [
    "Abzan Skycaptain", "{3}{W}", "Creature — Bird Soldier", "2/2",
    "Flying",
    "When Abzan Skycaptain dies, bolster 2. (Choose a creature with the least toughness among creatures you control and put two +1/+1 counters on it.)"
  ]

private def bolAnafenza : CardDef :=
  fromOracle [
    "Anafenza, Kin-Tree Spirit", "{W}{W}", "Legendary Creature — Spirit Soldier", "2/2",
    "Whenever another nontoken creature you control enters, bolster 1. (Choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)"
  ]

private def bolDromokaEternal : CardDef :=
  fromOracle [
    "Dromoka, the Eternal", "{3}{G}{W}", "Legendary Creature — Dragon", "5/5",
    "Flying",
    "Whenever a Dragon you control attacks, bolster 2. (Choose a creature with the least toughness among creatures you control and put two +1/+1 counters on it.)"
  ]

private def bolEliteScaleguard : CardDef :=
  fromOracle [
    "Elite Scaleguard", "{4}{W}", "Creature — Human Soldier", "2/3",
    "When Elite Scaleguard enters, bolster 2. (Choose a creature with the least toughness among creatures you control and put two +1/+1 counters on it.)",
    "Whenever a creature you control with a +1/+1 counter on it attacks, tap target creature defending player controls."
  ]

private def bolDragonscaleGeneral : CardDef :=
  fromOracle [
    "Dragonscale General", "{3}{W}", "Creature — Human Warrior", "2/3",
    "At the beginning of your end step, bolster X, where X is the number of tapped creatures you control. (Choose a creature with the least toughness among creatures you control and put X +1/+1 counters on it.)"
  ]

private def bolGleamOfAuthority : CardDef :=
  fromOracle [
    "Gleam of Authority", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 for each +1/+1 counter on other creatures you control.",
    "Enchanted creature has vigilance and \"{W}, {T}: Bolster 1.\" (To bolster 1, choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)"
  ]

private def bolOptimusPrime : CardDef :=
  fromOracle [
    "Optimus Prime, Autobot Leader", "{3}{U}{R}{W}", "Legendary Artifact — Vehicle", "6/8",
    "Living metal (During your turn, this Vehicle is also a creature.)",
    "Trample",
    "Whenever you attack, bolster 2. The chosen creature gains trample until end of turn. When that creature deals combat damage to a player this turn, convert Optimus Prime.",
    "//",
    "Optimus Prime, Hero", "Legendary Artifact Creature — Robot", "4/8",
    "At the beginning of each end step, bolster 1."
  ]

private def bolThenChosenTrample : CardDef :=
  fromOracle [
    "Then Chosen Trample Bol Test", "{1}{W}", "Instant",
    "Bolster 2, then the chosen creature gains trample until end of turn."
  ]

private def bolDrawThenBolsterDelayed : CardDef :=
  fromOracle [
    "Draw Bolster Delayed Test", "{2}{W}", "Artifact",
    "Whenever you attack, draw a card. Bolster 2. The chosen creature gains trample until end of turn. When that creature deals combat damage to a player this turn, transform this artifact.",
    "//",
    "Draw Bolster Delayed Back", "Artifact Creature — Construct", "4/4"
  ]

private def bolSpellX : CardDef :=
  fromOracle ["Bolster X Test", "{X}{W}", "Instant", "Bolster X."]

private def bolZeroSpell : CardDef :=
  fromOracle ["Bolster Zero Test", "{W}", "Instant", "Bolster 0."]

private def bolDoubleSpell : CardDef :=
  fromOracle ["Double Bolster Test", "{2}{W}", "Instant", "Bolster 2. Bolster 2."]

private def bolMaySpell : CardDef :=
  fromOracle ["May Bolster Test", "{W}", "Instant", "You may bolster 2."]

private def bolEachPlayerSpell : CardDef :=
  fromOracle ["Each Player Bolsters Test", "{2}{W}", "Sorcery", "Each player bolsters 2."]

private def bolEachOpponentSpell : CardDef :=
  fromOracle ["Each Opponent Bolsters Test", "{1}{W}", "Sorcery", "Each opponent bolsters 1."]

private def bolTargetPlayerSpell : CardDef :=
  fromOracle ["Target Player Bolsters Test", "{1}{W}", "Instant", "Target player bolsters 2."]

private def bolShrinkThenBolster : CardDef :=
  fromOracle [
    "Shrink Then Bolster Test", "{1}{B}{W}", "Instant",
    "Target creature gets -2/-2 until end of turn. Bolster 2."
  ]

private def bolSoldierWhereX : CardDef :=
  fromOracle [
    "Soldier Bolster X Test", "{2}{W}", "Instant",
    "Bolster X, where X is the number of tapped Soldiers you control."
  ]

private def bolFreeCastSpell : CardDef :=
  fromOracle [
    "Free Cast Bolster X Test", "{W}", "Instant",
    "You may cast an instant or sorcery card from your hand without paying its mana cost."
  ]

private def bolCreature (name : String) (pt : String) (text : List String := [])
    (subtypes : String := "Human") (mana : String := "{1}{W}") : CardDef :=
  fromOracle ([name, mana, s!"Creature — {subtypes}", pt] ++ text)

private def bolBearA : CardDef := bolCreature "Bolster Bear A" "2/2"
private def bolBearB : CardDef := bolCreature "Bolster Bear B" "2/2"
private def bolGlassCannon : CardDef := bolCreature "Glass Cannon Bol Test" "3/1"
private def bolWall : CardDef := bolCreature "Tough Wall Bol Test" "1/4"
private def bolOneOne : CardDef := bolCreature "Tiny One Bol Test" "1/1"
private def bolThreeThree : CardDef := bolCreature "Mid Three Bol Test" "3/3"
private def bolFiveFive : CardDef := bolCreature "Big Five Bol Test" "5/5"
private def bolDoubleStrikeOne : CardDef := bolCreature "Double Strike One Bol Test" "1/1" ["Double strike"]
private def bolStifle : CardDef :=
  fromOracle ["Stifle Bol Test", "{U}", "Instant", "Counter target triggered ability."]
private def bolDragonMate : CardDef := bolCreature "Winged Dragon Bol Test" "4/4" ["Flying"] "Dragon" "{3}{R}"
private def bolShroudOne : CardDef := bolCreature "Shroud One Bol Test" "1/1" ["Shroud"]
private def bolHexproofOne : CardDef := bolCreature "Hexproof One Bol Test" "1/1" ["Hexproof"]
private def bolProtAllOne : CardDef := bolCreature "Pro All One Bol Test" "1/1" ["Protection from everything"]
private def bolWardOne : CardDef := bolCreature "Ward One Bol Test" "1/1" ["Ward {2}"]
private def bolTokenMaker : CardDef :=
  fromOracle ["Token Maker Bol Test", "{W}", "Sorcery", "Create a 1/1 white Soldier creature token."]

private def bolVehicle : CardDef :=
  fromOracle ["Bolster Cruiser Test", "{2}", "Artifact — Vehicle", "3/1", "Crew 1"]

private def bolMorphCard : CardDef :=
  fromOracle ["Morph Giant Bol Test", "{4}{G}", "Creature — Giant", "5/5", "Morph {1}{G}"]

private def bolCdaCreature : CardDef :=
  fromOracle [
    "Land Cda Bol Test", "{2}{G}", "Creature — Elemental", "*/*",
    "This creature's power and toughness are each equal to the number of lands you control."
  ]

private def bolPlains : CardDef :=
  fromOracle ["Plains", "", "Basic Land — Plains"]

private def bolSetBaseOneOne : CardDef :=
  fromOracle [
    "Humble Bol Test", "{1}{W}", "Instant",
    "Target creature has base power and toughness 1/1 until end of turn."
  ]

private def bolSwitchPT : CardDef :=
  fromOracle [
    "Inside Out Bol Test", "{1}{U}", "Instant",
    "Switch target creature's power and toughness until end of turn."
  ]

private def bolGiantGrowth : CardDef :=
  fromOracle ["Growth Bol Test", "{G}", "Instant", "Target creature gets +3/+3 until end of turn."]

private def bolPing2 : CardDef :=
  fromOracle ["Shock Bol Test", "{R}", "Instant", "This spell deals 2 damage to target creature."]

private def bolMurder : CardDef :=
  fromOracle ["Murder Bol Test", "{1}{B}{B}", "Instant", "Destroy target creature."]

private def bolPhaseOutSpell : CardDef :=
  fromOracle ["Phase Out Bol Test", "{U}", "Instant", "Target creature phases out."]

private def bolDressDown : CardDef :=
  fromOracle ["Dress Down Bol Test", "{1}{U}", "Enchantment", "Flash", "Creatures lose all abilities."]

private def bolDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Season Bol Test", "{4}{G}", "Enchantment",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

private def bolHardenedScales : CardDef :=
  fromOracle [
    "Hardened Scales Bol Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def bolSolemnity : CardDef :=
  fromOracle [
    "Solemnity Bol Test", "{2}{W}", "Enchantment",
    "Creatures can't have counters put on them."
  ]

private def bolNoCountersAura : CardDef :=
  fromOracle [
    "Lock Counters Aura Bol Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't have counters put on it."
  ]

private def bolCounterWatcher : CardDef :=
  fromOracle [
    "Counter Watcher Bol Test", "{1}{W}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 3 life."
  ]

private def bolGlobalCounterWatcher : CardDef :=
  fromOracle [
    "Global Counter Watcher Bol Test", "{2}{W}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature, you gain 2 life."
  ]

private def bolPanharmonicon : CardDef :=
  fromOracle [
    "Panharmonicon Bol Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def bolDummyEnchantment : CardDef :=
  fromOracle ["Dummy Enchantment Bol Test", "{W}", "Enchantment"]

private def bolPlayerHexproof : CardDef :=
  fromOracle ["Leyline Hex Bol Test", "{2}{W}{W}", "Enchantment", "You have hexproof."]

private def bolMindslaver : CardDef :=
  fromOracle ["Control Turn Bol Test", "{4}", "Sorcery", "You control target player during their next turn."]

private def bolGrantFlyingSpell : CardDef :=
  fromOracle [
    "Bolster Grant Fly Test", "{2}{W}", "Instant",
    "Bolster 2. That creature gains flying until end of turn."
  ]

private def bolEachPlayerFlyingSpell : CardDef :=
  fromOracle [
    "Each Player Bolsters Fly Test", "{2}{W}", "Instant",
    "Each player bolsters 2. Those creatures gain flying until end of turn."
  ]

private def bolStealSpell : CardDef :=
  fromOracle [
    "Steal Creature Bol Test", "{2}{U}{U}", "Sorcery",
    "Gain control of target creature."
  ]

private def bolToughnessAura : CardDef :=
  fromOracle [
    "Toughness Aura Bol Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +0/+2."
  ]

private def bolRedTwoThree : CardDef :=
  fromOracle ["Red Hill Bol Test", "{2}{R}", "Creature — Giant", "2/3"]

private def bolRedMinusToughnessAnthem : CardDef :=
  fromOracle ["Red Shrink Anthem Bol Test", "{1}{B}", "Enchantment", "Red creatures get -0/-1."]

private def bolNegativeXPowerSpell : CardDef :=
  fromOracle [
    "Negative X Bolster Test", "{1}{W}", "Instant",
    "Bolster X, where X is the greatest power among creatures you control."
  ]

private def bolChillPowerSpell : CardDef :=
  fromOracle ["Chill Power Bol Test", "{U}", "Instant", "Target creature gets -3/-0 until end of turn."]

/-! ### Section 1: Parser, AST, `HasTextChange`, Negative Guards, & Canonical `ToOracle` Round-Trips -/

#guard
  let allOfficial := #[
    bolCachedDefenses, bolDromokasGift, bolHonorsReward, bolAbzanAdvantage,
    bolMapTheWastes, bolScaleBlessing, bolAbzanSkycaptain, bolAnafenza,
    bolDromokaEternal, bolEliteScaleguard, bolDragonscaleGeneral, bolGleamOfAuthority,
    bolOptimusPrime
  ]
  let allExtra := #[
    bolSpellX, bolZeroSpell, bolDoubleSpell, bolMaySpell,
    bolEachPlayerSpell, bolEachOpponentSpell, bolTargetPlayerSpell,
    bolShrinkThenBolster, bolSoldierWhereX, bolThenChosenTrample,
    bolDrawThenBolsterDelayed
  ]
  let roundtripsOk := (allOfficial ++ allExtra).all bolRoundtripOk
  -- Exact AST checks
  let cachedAstOk :=
    bolCachedDefenses.spellAbility.any fun sa =>
      sa.effect.body == .player (.bolster .you (.const 3))
  let eachAstOk :=
    bolEachPlayerSpell.spellAbility.any fun sa =>
      sa.effect.body == .player (.bolster .eachPlayer (.const 2))
  let oppAstOk :=
    bolEachOpponentSpell.spellAbility.any fun sa =>
      sa.effect.body == .player (.bolster .opponents (.const 1))
  let tgtAstOk :=
    bolTargetPlayerSpell.spellAbility.any fun sa =>
      sa.effect.body == .player (.bolster (.target 0) (.const 2)) &&
      sa.effect.targetSpec.slots.size == 1
  let generalAstOk :=
    bolDragonscaleGeneral.triggeredAbilities.any fun ta =>
      match ta.effect.body with
      | .player (.bolster .you (.aggregate .count .one _)) => true
      | _ => false
  -- Layer-3 HasTextChange: creature-type change transforms dynamic bolster count while leaving fixed bolster invariant
  let tc : Array TextChange := #[.replaceCreatureType .soldier .goblin]
  let soldierBefore := (bolSoldierWhereX.spellAbility.map (·.effect.body)).getD .noop
  let soldierAfter := HasTextChange.applyTextChanges tc soldierBefore
  let cachedBefore := (bolCachedDefenses.spellAbility.map (·.effect.body)).getD .noop
  let cachedAfter := HasTextChange.applyTextChanges tc cachedBefore
  let textChangeOk :=
    soldierAfter != soldierBefore &&
    (toOracleStr soldierAfter {}).contains "Goblin" &&
    cachedAfter == cachedBefore
  -- Negative parse guard: bare `"Bolster."` with no amount must fail modelling
  let negGuardOk :=
    match parseOracleCard "Bad Bare Bolster\n{W}\nSorcery\nBolster." with
    | .error _ => true
    | .ok c => c.modellingError?.isSome
  roundtripsOk && cachedAstOk && eachAstOk && oppAstOk && tgtAstOk &&
    generalAstOk && textChangeOk && negGuardOk

/-! ### Section 2: Core CR 701.39a Semantics — Least Toughness, Ties, Validation, Zero Creatures, & Sequential Bolster -/

#guard
  -- (a) Single creature auto-chosen without prompt
  let g0 := addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩
  let g1 := bolCastToBf g0 ⟨0⟩ bolCachedDefenses
  let singleOk :=
    g1.pending == .none &&
    (namedPermanent g1 "Bolster Bear A").status.plusOnePlusOne == 3 &&
    g1.power (namedPermanent g1 "Bolster Bear A") == 5 &&
    g1.toughness (namedPermanent g1 "Bolster Bear A") == 5
  -- (b) Strict least toughness among 3/1, 2/2, 1/4 chooses 3/1 (toughness 1, ignoring higher power 3)
  let gStrict0 := addPermanent (addPermanent (addPermanent bolMain bolGlassCannon ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) bolWall ⟨0⟩ ⟨0⟩
  let gStrict1 := bolCastToBf gStrict0 ⟨0⟩ bolCachedDefenses
  let strictOk :=
    (namedPermanent gStrict1 "Glass Cannon Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gStrict1 "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gStrict1 "Tough Wall Bol Test").status.plusOnePlusOne == 0
  -- (c) Zero creatures controlled: no prompt, no counters, other clauses (Honor's Reward +4 life) still happen!
  let life0 := (bolMain.player ⟨0⟩).life
  let gEmpty := bolCastToBf bolMain ⟨0⟩ bolHonorsReward
  let emptyOk :=
    gEmpty.pending == .none &&
    (gEmpty.player ⟨0⟩).life == life0 + 4 &&
    gEmpty.battlefield.isEmpty
  -- (d) Tie-breaking interactive choice & strict validation
  let gTie0 := addPermanent (addPermanent (addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩) bolThreeThree ⟨0⟩ ⟨0⟩) bolOneOne ⟨1⟩ ⟨1⟩
  let idA := (namedPermanent gTie0 "Bolster Bear A").id
  let idB := (namedPermanent gTie0 "Bolster Bear B").id
  let idBig := (namedPermanent gTie0 "Mid Three Bol Test").id
  let idOpp := (namedPermanent gTie0 "Tiny One Bol Test").id
  let gTiePrompt := bolPassAll (bolCastToStack gTie0 ⟨0⟩ bolDromokasGift)
  let promptOk :=
    match gTiePrompt.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      p == ⟨0⟩ &&
      spec.candidates.size == 2 &&
      spec.candidates.contains idA &&
      spec.candidates.contains idB &&
      !spec.candidates.contains idBig &&
      !spec.candidates.contains idOpp &&
      (match spec.action with | .chooseBolsterTarget .. => true | _ => false)
    | _ => false
  let rejDecline := bolIsErr (gTiePrompt.apply ⟨0⟩ .decline)
  let rejSplit := bolIsErr (gTiePrompt.apply ⟨0⟩ (.choosePermanents #[idA, idB]))
  let rejHigher := bolIsErr (gTiePrompt.apply ⟨0⟩ (.choosePermanents #[idBig]))
  let rejOpp := bolIsErr (gTiePrompt.apply ⟨0⟩ (.choosePermanents #[idOpp]))
  let rejWrongPlayer := bolIsErr (gTiePrompt.apply ⟨1⟩ (.choosePermanents #[idA]))
  let gPickA := Idle.settle (mustApply gTiePrompt ⟨0⟩ (.choosePermanents #[idA])) 40
  let gPickB := Idle.settle (mustApply gTiePrompt ⟨0⟩ (.choosePermanents #[idB])) 40
  let tieOk :=
    promptOk && rejDecline && rejSplit && rejHigher && rejOpp && rejWrongPlayer &&
    (namedPermanent gPickA "Bolster Bear A").status.plusOnePlusOne == 4 &&
    (namedPermanent gPickA "Bolster Bear B").status.plusOnePlusOne == 0 &&
    (namedPermanent gPickB "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gPickB "Bolster Bear B").status.plusOnePlusOne == 4
  -- (e) Sequential Bolster (`"Bolster 2. Bolster 2."`): 1/1 -> 3/3 on first, then 2/2 -> 4/4 on second!
  let gSeq0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gSeq1 := bolCastToBf gSeq0 ⟨0⟩ bolDoubleSpell
  let seqOk :=
    (namedPermanent gSeq1 "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gSeq1 "Bolster Bear A").status.plusOnePlusOne == 2
  -- (f) Scale Blessing: Bolster 1 puts a +1/+1 counter on 1/1, then second clause puts ANOTHER +1/+1 counter
  -- on every creature you control with a +1/+1 counter (both the newly bolstered 1/1 AND a pre-countered 3/3, not 2/2)!
  let gSb0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) bolThreeThree ⟨0⟩ ⟨0⟩
  let gSb1 := gSb0.addPlusOnePlusOneTo (namedPermanent gSb0 "Mid Three Bol Test") 1
  let gSb2 := bolCastToBf gSb1 ⟨0⟩ bolScaleBlessing
  let scaleBlessingOk :=
    (namedPermanent gSb2 "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gSb2 "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gSb2 "Mid Three Bol Test").status.plusOnePlusOne == 2
  singleOk && strictOk && emptyOk && tieOk && seqOk && scaleBlessingOk

/-! ### Section 3: Non-Targeting (CR 115.10a), Marked Damage (CR 120.3e / 208.2 / 613.4), Negative Toughness (CR 107.1b / 704.3), `Bolster 0`, & Dynamic `X` -/

#guard
  -- (a) Shroud, Hexproof, Protection from everything, and Ward: Bolster does NOT target!
  let gShr := bolCastToBf (addPermanent (addPermanent bolMain bolShroudOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) ⟨0⟩ bolCachedDefenses
  let gHex := bolCastToBf (addPermanent (addPermanent bolMain bolHexproofOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) ⟨0⟩ bolCachedDefenses
  let gPro := bolCastToBf (addPermanent (addPermanent bolMain bolProtAllOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) ⟨0⟩ bolCachedDefenses
  let gWrd := bolCastToBf (addPermanent (addPermanent bolMain bolWardOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) ⟨0⟩ bolCachedDefenses
  let nonTargetOk :=
    (namedPermanent gShr "Shroud One Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gHex "Hexproof One Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gPro "Pro All One Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gWrd "Ward One Bol Test").status.plusOnePlusOne == 3
  -- (b) Marked damage does NOT reduce toughness (CR 120.3e / 208.2 / 613.4): 3/3 with 2 damage still has toughness 3 > 2!
  let gDmg0 := addPermanent (addPermanent bolMain bolThreeThree ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gDmg1 := Idle.settle (bolCastTargetPerm gDmg0 ⟨0⟩ bolPing2 (namedPermanent gDmg0 "Mid Three Bol Test").id) 40
  let gDmg2 := bolCastToBf gDmg1 ⟨0⟩ bolCachedDefenses
  let dmgOk :=
    (namedPermanent gDmg1 "Mid Three Bol Test").status.damage == 2 &&
    (namedPermanent gDmg2 "Bolster Bear A").status.plusOnePlusOne == 3 &&
    (namedPermanent gDmg2 "Mid Three Bol Test").status.plusOnePlusOne == 0
  -- (c) Mid-resolution negative toughness before SBA (CR 107.1b / 704.3):
  -- 1/1 gets -2/-2 (toughness -1 < 2), then Bolster 2 gives it two +1/+1 counters -> 1/1 and SURVIVES!
  let gNeg0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let idOne := (namedPermanent gNeg0 "Tiny One Bol Test").id
  let gNeg1 := Idle.settle (bolCastTargetPerm gNeg0 ⟨0⟩ bolShrinkThenBolster idOne) 40
  let negSurviveOk :=
    (gNeg1.findObject? idOne).any (·.isOnBattlefield) &&
    (namedPermanent gNeg1 "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gNeg1 "Bolster Bear A").status.plusOnePlusOne == 0
  -- (d) `Bolster 0`: with 1 creature + Hardened Scales + Counter Watcher, emits ZERO counters and ZERO triggers!
  let gZ0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩) bolCounterWatcher ⟨0⟩ ⟨0⟩
  let zLife0 := (gZ0.player ⟨0⟩).life
  let gZ1 := bolCastToBf gZ0 ⟨0⟩ bolZeroSpell
  let zeroSingleOk :=
    (namedPermanent gZ1 "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (gZ1.player ⟨0⟩).life == zLife0
  -- (e) `Bolster 0` with two tied creatures still prompts per CR 701.39a, then puts 0 counters with no replacement/trigger!
  let gZT0 := addPermanent (addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let gZTPrompt := bolPassAll (bolCastToStack gZT0 ⟨0⟩ bolZeroSpell)
  let zeroTiePromptOk := match gZTPrompt.pending with | .resolutionChoice _ (.chooseObjects _) => true | _ => false
  let gZTDone := Idle.settle (mustApply gZTPrompt ⟨0⟩ (.choosePermanents #[(namedPermanent gZT0 "Bolster Bear B").id])) 40
  let zeroTieOk :=
    zeroTiePromptOk &&
    (namedPermanent gZTDone "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gZTDone "Bolster Bear B").status.plusOnePlusOne == 0
  -- (f) Spell `{X}` (`Bolster X`) with X = 3, X = 0, and free cast forcing X = 0 (CR 107.3b)
  let gX3 := Idle.settle (bolCastXToStack (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) ⟨0⟩ bolSpellX 3) 40
  let gX0 := Idle.settle (bolCastXToStack (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩) ⟨0⟩ bolSpellX 0) 40
  let gFree0 := addToHand (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩) bolSpellX ⟨0⟩
  let gFree1 := bolCastToBf gFree0 ⟨0⟩ bolFreeCastSpell
  let spellXOk :=
    (namedPermanent gX3 "Tiny One Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gX0 "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gFree1 "Tiny One Bol Test").status.plusOnePlusOne == 0
  -- (g) Dragonscale General: end-step trigger evaluates tapped creatures at resolution;
  -- bolstered creature need NOT be tapped! Also X = 0 when none tapped!
  let gDg0 := addPermanent (addPermanent (addPermanent bolMain bolDragonscaleGeneral ⟨0⟩ ⟨0⟩) bolOneOne ⟨0⟩ ⟨0⟩) bolWall ⟨0⟩ ⟨0⟩
  let gDgTapped :=
    let g1 := setTapped gDg0 (namedPermanent gDg0 "Dragonscale General").id true
    setTapped g1 (namedPermanent g1 "Tough Wall Bol Test").id true
  let gDgEnd := Idle.settle (bolAdvanceToStep gDgTapped .end ⟨0⟩) 60
  let dgTappedOk :=
    (namedPermanent gDgEnd "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gDgEnd "Dragonscale General").status.plusOnePlusOne == 0 &&
    (namedPermanent gDgEnd "Tough Wall Bol Test").status.plusOnePlusOne == 0
  let gDgZero0 := addPermanent (addPermanent (addPermanent bolMain bolDragonscaleGeneral ⟨0⟩ ⟨0⟩) bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let gDgZeroEnd := Idle.settle (bolAdvanceToStep gDgZero0 .end ⟨0⟩) 60
  let dgZeroOk :=
    (namedPermanent gDgZeroEnd "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gDgZeroEnd "Dragonscale General").status.plusOnePlusOne == 0
  -- (h) Negative X clamped to 0 (CR 107.1b): 1/1 with -3/-0 has power -2 -> Bolster X puts 0 counters!
  let gNegX0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let negXId := (namedPermanent gNegX0 "Tiny One Bol Test").id
  let gNegX1 := Idle.settle (bolCastTargetPerm gNegX0 ⟨0⟩ bolChillPowerSpell negXId) 40
  let gNegX2 := bolCastToBf gNegX1 ⟨0⟩ bolNegativeXPowerSpell
  let negXOk :=
    gNegX1.power (namedPermanent gNegX1 "Tiny One Bol Test") == -2 &&
    (namedPermanent gNegX2 "Tiny One Bol Test").status.plusOnePlusOne == 0
  nonTargetOk && dmgOk && negSurviveOk && zeroSingleOk && zeroTieOk && spellXOk && dgTappedOk && dgZeroOk && negXOk

/-! ### Section 4: Layers 1a–7d, Morph, Phasing, Mid-Stack Responses, & Official Card Interactions -/

#guard
  -- (a) Noncreature exclusion (uncrewed Vehicle 3/1 ignored -> Bear 2/2 bolstered) vs. crewed Vehicle (3/1 bolstered!)
  let gVeh0 := addPermanent (addPermanent bolMain bolVehicle ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gVehUncrewed := bolCastToBf gVeh0 ⟨0⟩ bolCachedDefenses
  let vehUncrewedOk :=
    (namedPermanent gVehUncrewed "Bolster Bear A").status.plusOnePlusOne == 3 &&
    (namedPermanent gVehUncrewed "Bolster Cruiser Test").status.plusOnePlusOne == 0
  let gVehCrew0 := bolPassTo gVeh0 ⟨0⟩
  let vehId := (namedPermanent gVehCrew0 "Bolster Cruiser Test").id
  let bearId := (namedPermanent gVehCrew0 "Bolster Bear A").id
  let gVehCrew1 := mustApply gVehCrew0 ⟨0⟩ (.activate vehId 0)
  let gVehCrew2 := Idle.settle (mustApply gVehCrew1 ⟨0⟩ (.choosePermanents #[bearId])) 40
  let gVehCrewed := bolCastToBf gVehCrew2 ⟨0⟩ bolCachedDefenses
  let vehCrewedOk :=
    (namedPermanent gVehCrewed "Bolster Cruiser Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gVehCrewed "Bolster Bear A").status.plusOnePlusOne == 0
  -- (b) Phased-out creature excluded (CR 702.26b): 1/1 phased out -> 2/2 bolstered!
  let gPh0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gPh1 := Idle.settle (bolCastTargetPerm gPh0 ⟨0⟩ bolPhaseOutSpell (namedPermanent gPh0 "Tiny One Bol Test").id) 40
  let gPh2 := bolCastToBf gPh1 ⟨0⟩ bolCachedDefenses
  let phasedOk :=
    (namedPermanent gPh2 "Bolster Bear A").status.plusOnePlusOne == 3 &&
    (gPh2.objects.find? (·.printed.name == "Tiny One Bol Test")).any (fun o => o.status.phasedOut && o.status.plusOnePlusOne == 0)
  -- (c) Face-down Morph 2/2 participates at toughness 2; turning face up to 5/5 in response shifts Bolster to 3/3!
  let gM0 := addToHand (bolEveryColor (addPermanent bolMain bolThreeThree ⟨0⟩ ⟨0⟩) ⟨0⟩ 10) bolMorphCard ⟨0⟩
  let mCid := (handCardNamed gM0 ⟨0⟩ "Morph Giant Bol Test").id
  let gMFaceDown := Idle.settle (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 60
  let morphId := ((gMFaceDown.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!.id
  let gMBolFD := bolCastToBf gMFaceDown ⟨0⟩ bolCachedDefenses
  let gMOnStack := bolCastToStack gMFaceDown ⟨0⟩ bolCachedDefenses
  let gMFlipped := mustApply (mustApply (bolEveryColor gMOnStack ⟨0⟩ 6) ⟨0⟩ (.activate morphId 0)) ⟨0⟩ .pay
  let gMFlippedDone := Idle.settle gMFlipped 60
  let morphOk :=
    (gMBolFD.findObject? morphId).any (fun o => o.status.faceDown && o.status.plusOnePlusOne == 3) &&
    (namedPermanent gMBolFD "Mid Three Bol Test").status.plusOnePlusOne == 0 &&
    (gMFlippedDone.findObject? morphId).any (fun o => !o.status.faceDown && o.status.plusOnePlusOne == 0) &&
    (namedPermanent gMFlippedDone "Mid Three Bol Test").status.plusOnePlusOne == 3
  -- (d) Layer 7a CDA (1 land -> 1/1 < 2/2), Layer 7b base P/T 1/1 (3/3 -> 1/1 < 2/2),
  -- Layer 7c -1/-1 counter + CR 704.5q annihilation (2/2 with -1/-1 is 1/1 < 2/2, bolster 2 -> net +1/+1),
  -- Layer 7d P/T switch (1/4 switched to 4/1 has toughness 1 < 2/2)!
  let gCda0 := addPermanent (addPermanent (addPermanent bolMain bolCdaCreature ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) bolPlains ⟨0⟩ ⟨0⟩
  let gCda1 := bolCastToBf gCda0 ⟨0⟩ bolCachedDefenses
  let gL7b0 := addPermanent (addPermanent bolMain bolThreeThree ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gL7b1 := Idle.settle (bolCastTargetPerm gL7b0 ⟨0⟩ bolSetBaseOneOne (namedPermanent gL7b0 "Mid Three Bol Test").id) 40
  let gL7b2 := bolCastToBf gL7b1 ⟨0⟩ bolCachedDefenses
  let gL7c0 := addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩
  let gL7c1 := gL7c0.putCountersCore (namedPermanent gL7c0 "Bolster Bear A").id .minusOneMinusOne 1
  let gL7c2 := bolCastToBf gL7c1 ⟨0⟩ bolHonorsReward
  let gL7d0 := addPermanent (addPermanent bolMain bolWall ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gL7d1 := Idle.settle (bolCastTargetPerm gL7d0 ⟨0⟩ bolSwitchPT (namedPermanent gL7d0 "Tough Wall Bol Test").id) 40
  let gL7d2 := bolCastToBf gL7d1 ⟨0⟩ bolCachedDefenses
  -- Layer 7c static Aura pump (+0/+2 on 1/1 -> 1/3 > 2/2, so 2/2 now has strictly least toughness!)
  let gAuraT0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gAuraT1 := Idle.settle (bolCastTargetPerm gAuraT0 ⟨0⟩ bolToughnessAura (namedPermanent gAuraT0 "Tiny One Bol Test").id) 40
  let gAuraT2 := bolCastToBf gAuraT1 ⟨0⟩ bolCachedDefenses
  let layers7Ok :=
    (namedPermanent gCda1 "Land Cda Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gL7b2 "Mid Three Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gL7c2 "Bolster Bear A").status.plusOnePlusOne == 1 &&
    (namedPermanent gL7c2 "Bolster Bear A").status.minusOneMinusOne == 0 &&
    (namedPermanent gL7c2 "Bolster Bear B").status.plusOnePlusOne == 0 &&
    (namedPermanent gL7d2 "Tough Wall Bol Test").status.plusOnePlusOne == 3 &&
    (namedPermanent gL7d2 "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gAuraT2 "Bolster Bear A").status.plusOnePlusOne == 3 &&
    (namedPermanent gAuraT2 "Tiny One Bol Test").status.plusOnePlusOne == 0
  -- (e) Mid-stack response: pumping 1/1 (+3/+3 -> 4/4) in response shifts Bolster to 2/2!
  let gResp0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gResp1 := bolCastToStack gResp0 ⟨0⟩ bolCachedDefenses
  let gResp2 := Idle.settle (bolCastTargetPerm gResp1 ⟨0⟩ bolGiantGrowth (namedPermanent gResp1 "Tiny One Bol Test").id) 60
  let respPumpOk :=
    (namedPermanent gResp2 "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gResp2 "Bolster Bear A").status.plusOnePlusOne == 3
  -- Split Section 4 into two guards for crisp diagnostics
  vehUncrewedOk && vehCrewedOk && phasedOk && morphOk && layers7Ok && respPumpOk

#guard
  -- (f) Gleam of Authority: grants vigilance + `"{W}, {T}: Bolster 1."` activated ability in Layer 6!
  let gGl0 := addPermanent (addPermanent bolMain bolWall ⟨0⟩ ⟨0⟩) bolOneOne ⟨0⟩ ⟨0⟩
  let wallId := (namedPermanent gGl0 "Tough Wall Bol Test").id
  let gGl1 := Idle.settle (bolCastTargetPerm gGl0 ⟨0⟩ bolGleamOfAuthority wallId) 40
  let gGl2 := bolEveryColor gGl1 ⟨0⟩ 4
  let gGl3 := Idle.settle (mustApply (mustApply gGl2 ⟨0⟩ (.activate wallId 0)) ⟨0⟩ .pay) 40
  let gleamOk :=
    gGl1.hasVigilance (namedPermanent gGl1 "Tough Wall Bol Test") &&
    (namedPermanent gGl3 "Tough Wall Bol Test").status.tapped &&
    (namedPermanent gGl3 "Tiny One Bol Test").status.plusOnePlusOne == 1 &&
    (namedPermanent gGl3 "Tough Wall Bol Test").status.plusOnePlusOne == 0
  gleamOk
#guard
  -- (g) Abzan Skycaptain dies trigger: Skycaptain is in graveyard, bolsters surviving Bear!
  let gSky0 := addPermanent (addPermanent bolMain bolAbzanSkycaptain ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gSky1 := Idle.settle (bolCastTargetPerm gSky0 ⟨0⟩ bolMurder (namedPermanent gSky0 "Abzan Skycaptain").id) 60
  bolGyHas gSky1 ⟨0⟩ "Abzan Skycaptain" &&
    (namedPermanent gSky1 "Bolster Bear A").status.plusOnePlusOne == 2
#guard
  -- (h) Abzan Advantage: legal target with 0 enchantments STILL bolsters 1; illegal target fizzles (CR 608.2b)!
  let gAdv0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolDummyEnchantment ⟨1⟩ ⟨1⟩
  let gAdvSac := Idle.settle (bolCastTargetPlayer gAdv0 ⟨0⟩ bolAbzanAdvantage ⟨1⟩) 40
  let gAdvNoEnch := Idle.settle (bolCastTargetPlayer (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) ⟨0⟩ bolAbzanAdvantage ⟨1⟩) 40
  let gAdvFizz0 := addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩
  let gAdvFizz1 := bolCastTargetPlayer gAdvFizz0 ⟨0⟩ bolAbzanAdvantage ⟨1⟩
  let gAdvFizz2 := Idle.settle (addPermanent gAdvFizz1 bolPlayerHexproof ⟨1⟩ ⟨1⟩) 60
  bolGyHas gAdvSac ⟨1⟩ "Dummy Enchantment Bol Test" &&
    (namedPermanent gAdvSac "Tiny One Bol Test").status.plusOnePlusOne == 1 &&
    (namedPermanent gAdvNoEnch "Tiny One Bol Test").status.plusOnePlusOne == 1 &&
    (namedPermanent gAdvFizz2 "Tiny One Bol Test").status.plusOnePlusOne == 0
#guard
  -- (i) Anafenza, Kin-Tree Spirit: triggers on another nontoken creature (can bolster it!), NOT on tokens!
  let gAna0 := addPermanent bolMain bolAnafenza ⟨0⟩ ⟨0⟩
  let gAnaTok := bolCastToBf gAna0 ⟨0⟩ bolTokenMaker
  let gAnaCrea := bolCastToBf gAna0 ⟨0⟩ bolOneOne
  (namedPermanent gAnaTok "Anafenza, Kin-Tree Spirit").status.plusOnePlusOne == 0 &&
    (namedPermanent gAnaCrea "Tiny One Bol Test").status.plusOnePlusOne == 1 &&
    (namedPermanent gAnaCrea "Anafenza, Kin-Tree Spirit").status.plusOnePlusOne == 0
#guard
  -- (j) Elite Scaleguard ETB bolsters 2 (even if Dress Down strips abilities while trigger is on stack, CR 113.7a)
  let gEs0 := addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩
  let gEs1 := bolCastToStack gEs0 ⟨0⟩ bolEliteScaleguard
  let gEsTrig := bolPassAll gEs1
  let gEsDd := Idle.settle (bolCastToStack gEsTrig ⟨1⟩ bolDressDown) 60
  let eliteOk :=
    (namedPermanent gEsDd "Bolster Bear A").status.plusOnePlusOne == 2 &&
    (namedPermanent gEsDd "Elite Scaleguard").status.plusOnePlusOne == 0
  eliteOk
#guard
  -- (k) Dromoka, the Eternal: two Dragons attacking triggers Bolster 2 TWICE sequentially!
  let gDr0 := addPermanent (addPermanent (addPermanent (addPermanent bolMain bolDromokaEternal ⟨0⟩ ⟨0⟩) bolDragonMate ⟨0⟩ ⟨0⟩) bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gDrAtk := skipToPending gDr0 .declareAttackers 40
  let dromId := (namedPermanent gDrAtk "Dromoka, the Eternal").id
  let mateId := (namedPermanent gDrAtk "Winged Dragon Bol Test").id
  let gDrDecl := Idle.settle (mustApply gDrAtk ⟨0⟩ (.declareAttackers #[dromId, mateId])) 60
  let dromokaOk :=
    (namedPermanent gDrDecl "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gDrDecl "Bolster Bear A").status.plusOnePlusOne == 2
  dromokaOk
#guard
  -- (l) Map the Wastes: searches basic land tapped, shuffles, then bolsters 1!
  let gMap0 := addToLibraryTop (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolPlains ⟨0⟩
  let gMapP := bolPassAll (bolCastToStack gMap0 ⟨0⟩ bolMapTheWastes)
  let gMap1 :=
    match gMapP.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      match spec.candidates[0]? with
      | some lid => Idle.settle (mustApply gMapP p (.choosePermanents #[lid])) 60
      | none => Idle.settle gMapP 60
    | _ => Idle.settle gMapP 60
  let mapOk :=
    (namedPermanent gMap1 "Tiny One Bol Test").status.plusOnePlusOne == 1 &&
    (gMap1.permanentsOf ⟨0⟩).any (fun o => gMap1.isLand o && o.status.tapped)
  mapOk

/-! ### Section 5: CR 616.1 Counter Replacements, *Solemnity*, CR 122.6 Triggers, & CR 603.2d Trigger Doubling -/

#guard
  -- (a) Doubling Season (2 -> 4) and Hardened Scales (2 -> 3)
  let gDs := bolCastToBf (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolDoublingSeason ⟨0⟩ ⟨0⟩) ⟨0⟩ bolHonorsReward
  let gHs := bolCastToBf (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩) ⟨0⟩ bolHonorsReward
  let simpleReplOk :=
    (namedPermanent gDs "Tiny One Bol Test").status.plusOnePlusOne == 4 &&
    (namedPermanent gHs "Tiny One Bol Test").status.plusOnePlusOne == 3
  -- (b) Non-commuting Doubling Season + Hardened Scales interactive CR 616.1 ordering (`2*(2+1)=6` vs `(2*2)+1=5`)
  let gNc0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolDoublingSeason ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let gNcPrompt := bolPassAll (bolCastToStack gNc0 ⟨0⟩ bolHonorsReward)
  let ncChoices := match gNcPrompt.pending with | .chooseReplacement ⟨0⟩ cs => cs | _ => #[]
  let nonCommuteOk :=
    match ncChoices[0]?, ncChoices[1]? with
    | some r0, some r1 =>
      let ncOpt0 := Idle.settle (mustApply gNcPrompt ⟨0⟩ (.chooseReplacement r0)) 40
      let ncOpt1 := Idle.settle (mustApply gNcPrompt ⟨0⟩ (.chooseReplacement r1)) 40
      let c0 := (namedPermanent ncOpt0 "Tiny One Bol Test").status.plusOnePlusOne
      let c1 := (namedPermanent ncOpt1 "Tiny One Bol Test").status.plusOnePlusOne
      ncChoices.size == 2 && ((c0 == 5 && c1 == 6) || (c0 == 6 && c1 == 5))
    | _, _ => false
  -- (c) Pause-safe Scale Blessing continuation across non-commuting CR 616.1 counter replacement!
  let gSbNc0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolDoublingSeason ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let gSbNcP1 := bolPassAll (bolCastToStack gSbNc0 ⟨0⟩ bolScaleBlessing)
  let scalePauseOk :=
    match gSbNcP1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs[0]? with
      | some r0 =>
        let gSbNcDone := Idle.settle (mustApply gSbNcP1 ⟨0⟩ (.chooseReplacement r0)) 60
        cs.size == 2 && (namedPermanent gSbNcDone "Tiny One Bol Test").status.plusOnePlusOne >= 6
      | none => false
    | _ => false
  -- (d) Solemnity (CR 101.2): MUST still choose strict least-toughness 1/1 (cannot skip to 2/2!), 0 counters placed!
  let gSol0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) bolSolemnity ⟨0⟩ ⟨0⟩
  let gSol1 := bolCastToBf gSol0 ⟨0⟩ bolCachedDefenses
  let gLock0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩
  let gLock1 := Idle.settle (bolCastTargetPerm gLock0 ⟨0⟩ bolNoCountersAura (namedPermanent gLock0 "Tiny One Bol Test").id) 40
  let gLock2 := bolCastToBf gLock1 ⟨0⟩ bolCachedDefenses
  let gTieLock0 := addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩
  let gTieLock1 := Idle.settle (bolCastTargetPerm gTieLock0 ⟨0⟩ bolNoCountersAura (namedPermanent gTieLock0 "Bolster Bear A").id) 40
  let gTieLockP := bolPassAll (bolCastToStack gTieLock1 ⟨0⟩ bolCachedDefenses)
  let gTiePickLocked := Idle.settle (mustApply gTieLockP ⟨0⟩ (.choosePermanents #[(namedPermanent gTieLock1 "Bolster Bear A").id])) 40
  let gTiePickFree := Idle.settle (mustApply gTieLockP ⟨0⟩ (.choosePermanents #[(namedPermanent gTieLock1 "Bolster Bear B").id])) 40
  let solemnityOk :=
    (namedPermanent gSol1 "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gSol1 "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gLock2 "Tiny One Bol Test").status.plusOnePlusOne == 0 &&
    (namedPermanent gLock2 "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gTiePickLocked "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gTiePickLocked "Bolster Bear B").status.plusOnePlusOne == 0 &&
    (namedPermanent gTiePickFree "Bolster Bear A").status.plusOnePlusOne == 0 &&
    (namedPermanent gTiePickFree "Bolster Bear B").status.plusOnePlusOne == 3
  -- (e) CR 122.6 counter trigger fires on Bolster N > 0, does NOT fire under Solemnity!
  let gW0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolCounterWatcher ⟨0⟩ ⟨0⟩
  let wLife0 := (gW0.player ⟨0⟩).life
  let gW1 := bolCastToBf gW0 ⟨0⟩ bolCachedDefenses
  let gWSol := bolCastToBf (addPermanent gW0 bolSolemnity ⟨0⟩ ⟨0⟩) ⟨0⟩ bolCachedDefenses
  let watcherOk :=
    (gW1.player ⟨0⟩).life == wLife0 + 3 &&
    (gWSol.player ⟨0⟩).life == wLife0
  -- (f) CR 603.2d Panharmonicon doubles Elite Scaleguard's ETB Bolster 2 -> sequentially bolsters 1/1 then 2/2!
  let gPan0 := addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolBearA ⟨0⟩ ⟨0⟩) bolPanharmonicon ⟨0⟩ ⟨0⟩
  let gPan1 := bolCastToBf gPan0 ⟨0⟩ bolEliteScaleguard
  let panOk :=
    (namedPermanent gPan1 "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gPan1 "Bolster Bear A").status.plusOnePlusOne == 2 &&
    (namedPermanent gPan1 "Elite Scaleguard").status.plusOnePlusOne == 0
  simpleReplOk && nonCommuteOk && scalePauseOk && solemnityOk && watcherOk && panOk

/-! ### Section 6: Multi-Player APNAP (CR 101.4), Optional, FFA Departure (CR 800.4a), 2HG (CR 810.5), CR 724, & Replay -/

#guard
  -- (a) CR 101.4 Two-Phase APNAP `"Each player bolsters 2."`:
  -- P0 (AP) has tied Bear A & Bear B; P1 (NAP) has tied Bear A & Bear B.
  -- P0 chooses FIRST; during P1's choice, P0's chosen Bear STILL has 0 counters; then BOTH get 2 counters simultaneously in ONE batch!
  let gAp0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩) bolBearA ⟨1⟩ ⟨1⟩) bolBearB ⟨1⟩ ⟨1⟩) bolGlobalCounterWatcher ⟨0⟩ ⟨0⟩
  let p0A := ((gAp0.permanentsOf ⟨0⟩).find? (·.printed.name == "Bolster Bear A")).get!.id
  let p1B := ((gAp0.permanentsOf ⟨1⟩).find? (·.printed.name == "Bolster Bear B")).get!.id
  let gApP0 := bolPassAll (bolCastToStack gAp0 ⟨0⟩ bolEachPlayerSpell)
  let apP0PromptOk := match gApP0.pending with | .resolutionChoice ⟨0⟩ (.chooseObjects _) => true | _ => false
  let gApP1 := mustApply gApP0 ⟨0⟩ (.choosePermanents #[p0A])
  let apP1PromptOk :=
    (match gApP1.pending with | .resolutionChoice ⟨1⟩ (.chooseObjects _) => true | _ => false) &&
    (gApP1.object! p0A).status.plusOnePlusOne == 0
  let gApDone := Idle.settle (mustApply gApP1 ⟨1⟩ (.choosePermanents #[p1B])) 60
  let counterEvents := (gApDone.events.extract gAp0.events.size gApDone.events.size).filter fun ev =>
    !ev.countersPutInEvent.isEmpty
  let sameBatchOk :=
    counterEvents.size == 2 &&
    (match counterEvents[0]?, counterEvents[1]? with
     | some e0, some e1 => (bolEventBatch? e0).isSome && bolEventBatch? e0 == bolEventBatch? e1
     | _, _ => false)
  let apnapOk :=
    apP0PromptOk && apP1PromptOk && sameBatchOk &&
    (gApDone.object! p0A).status.plusOnePlusOne == 2 &&
    (gApDone.object! p1B).status.plusOnePlusOne == 2 &&
    (gApDone.player ⟨0⟩).life == (gAp0.player ⟨0⟩).life + 4
  -- (b) Multi-player `"Each player bolsters 2."` with non-commuting CR 616.1 replacement on P0:
  -- pauses on P0's replacement choice, then places BOTH P0's and P1's counters in the SAME batch!
  let gApNc0 := addPermanent (addPermanent (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolOneOne ⟨1⟩ ⟨1⟩) bolDoublingSeason ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let gApNcP := bolPassAll (bolCastToStack gApNc0 ⟨0⟩ bolEachPlayerSpell)
  let apnapReplOk :=
    match gApNcP.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs[0]? with
      | some r0 =>
        let gApNcDone := Idle.settle (mustApply gApNcP ⟨0⟩ (.chooseReplacement r0)) 60
        let ncCevs := (gApNcDone.events.extract gApNc0.events.size gApNcDone.events.size).filter fun ev =>
          !ev.countersPutInEvent.isEmpty
        cs.size == 2 &&
        ((gApNcDone.permanentsOf ⟨0⟩).find? (·.printed.name == "Tiny One Bol Test")).any (fun o => o.status.plusOnePlusOne == 5 || o.status.plusOnePlusOne == 6) &&
        ((gApNcDone.permanentsOf ⟨1⟩).find? (·.printed.name == "Tiny One Bol Test")).any (·.status.plusOnePlusOne == 2) &&
        ncCevs.size == 2 &&
        (match ncCevs[0]?, ncCevs[1]? with
         | some e0, some e1 => (bolEventBatch? e0).isSome && bolEventBatch? e0 == bolEventBatch? e1
         | _, _ => false)
      | none => false
    | _ => false
  -- (c) `"Target player bolsters 2."`, `"Each opponent bolsters 1."`, and `"You may bolster 2."` (accept vs. decline)
  let gTp := Idle.settle (bolCastTargetPlayer (addPermanent bolMain bolOneOne ⟨1⟩ ⟨1⟩) ⟨0⟩ bolTargetPlayerSpell ⟨1⟩) 40
  let gEo := bolCastToBf (addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolOneOne ⟨1⟩ ⟨1⟩) ⟨0⟩ bolEachOpponentSpell
  let gMayP := bolPassAll (bolCastToStack (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) ⟨0⟩ bolMaySpell)
  let gMayYes := Idle.settle (mustApply gMayP ⟨0⟩ .accept) 40
  let gMayNo := Idle.settle (mustApply gMayP ⟨0⟩ .decline) 40
  let variantsOk :=
    (namedPermanent gTp "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    ((gEo.permanentsOf ⟨0⟩).find? (·.printed.name == "Tiny One Bol Test")).any (·.status.plusOnePlusOne == 0) &&
    ((gEo.permanentsOf ⟨1⟩).find? (·.printed.name == "Tiny One Bol Test")).any (·.status.plusOnePlusOne == 1) &&
    (namedPermanent gMayYes "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    (namedPermanent gMayNo "Tiny One Bol Test").status.plusOnePlusOne == 0
  -- (d) 3-player FFA CR 800.4a departure mid-choice:
  -- Case 1: P0 chose Bear A, P1 (choosing between tied Bears) concedes -> P2 still chooses & P0 + P2 both get counters!
  let g3pBase := skipTo miniThreePlayer .precombatMain 40
  let p0 := g3pBase.activePlayer
  let others := g3pBase.apnapOrder.filter (· != p0)
  let p1 := others[0]!
  let p2 := others[1]!
  let g3p0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent g3pBase bolBearA p0 p0)
            bolBearB p0 p0)
          bolBearA p1 p1)
        bolBearB p1 p1)
      bolOneOne p2 p2
  let p0BearA := ((g3p0.permanentsOf p0).find? (·.printed.name == "Bolster Bear A")).get!.id
  let p2One := ((g3p0.permanentsOf p2).find? (·.printed.name == "Tiny One Bol Test")).get!.id
  let g3pP0 := bolPassAll (bolCastToStack g3p0 p0 bolEachPlayerSpell)
  let g3pP1 := mustApply g3pP0 p0 (.choosePermanents #[p0BearA])
  let g3pP1Gone := Idle.settle (mustApply g3pP1 p1 .concede) 60
  let ffaCase1Ok :=
    (match g3pP1.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (g3pP1Gone.findPlayer? p1).any (·.leftTheGame) &&
    (g3pP1Gone.object! p0BearA).status.plusOnePlusOne == 2 &&
    (g3pP1Gone.object! p2One).status.plusOnePlusOne == 2
  -- Case 2: P2 owns one of P1's tied Bears; P2 concedes while P1 is choosing -> tie breaks, P1 auto-bolsters own Bear!
  let g3pB0 := addPermanent (addPermanent g3pBase bolBearA p1 p1) bolBearB p2 p1
  let p1OwnBear := ((g3pB0.permanentsOf p1).find? (·.printed.name == "Bolster Bear A")).get!.id
  let g3pBP1 := bolPassAll (bolCastToStack g3pB0 p0 bolEachPlayerSpell)
  let g3pBP2Gone := Idle.settle (mustApply g3pBP1 p2 .concede) 60
  let ffaCase2Ok :=
    (match g3pBP1.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (g3pBP2Gone.findPlayer? p2).any (·.leftTheGame) &&
    (g3pBP2Gone.object! p1OwnBear).status.plusOnePlusOne == 2
  -- Case 3: P2 controls `"Red creatures get -0/-1"` tying P1's red 2/3 (2/2) with P1's white 2/2;
  -- when P2 concedes mid-choice, anthem leaves -> red 2/3 reverts to toughness 3 -> P1 auto-bolsters white 2/2!
  let g3pC0 := addPermanent (addPermanent (addPermanent g3pBase bolBearA p1 p1) bolRedTwoThree p1 p1) bolRedMinusToughnessAnthem p2 p2
  let p1WhiteBear := ((g3pC0.permanentsOf p1).find? (·.printed.name == "Bolster Bear A")).get!.id
  let p1RedHill := ((g3pC0.permanentsOf p1).find? (·.printed.name == "Red Hill Bol Test")).get!.id
  let g3pCP1 := bolPassAll (bolCastToStack g3pC0 p0 bolEachPlayerSpell)
  let g3pCP2Gone := Idle.settle (mustApply g3pCP1 p2 .concede) 60
  let ffaCase3Ok :=
    (match g3pCP1.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (g3pCP2Gone.findPlayer? p2).any (·.leftTheGame) &&
    (g3pCP2Gone.object! p1WhiteBear).status.plusOnePlusOne == 2 &&
    (g3pCP2Gone.object! p1RedHill).status.plusOnePlusOne == 0
  -- Case 4 (CR 800.4a / 800.4d / 701.39a / 608.2c / 609.3):
  -- P0 controls a 3/3 owned by P2 via P0's `"Gain control of target creature."` effect; P1 controls two tied 2/2s; P2 controls a 1/1.
  -- P2 casts `"Each player bolsters 2. Those creatures gain flying until end of turn."` on P0's main phase.
  -- P0 auto-chooses the stolen 3/3, then P1 is prompted for its tie. Before P1 chooses, P0 concedes:
  -- P0's control-changing effect ends and the 3/3 returns to P2 on the battlefield. When P1 picks Bear A,
  -- P2 auto-chooses its 1/1, and ALL THREE creatures (including the returned 3/3!) still receive
  -- two +1/+1 counters in one batch, with the returned 3/3's counter event attributed to P2
  -- (`Game.counterPutter`, NOT departed P0), and all three gain flying from `StepOutcome.objects`!
  let g3pD0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent g3pBase bolThreeThree p2 p2)
          bolBearA p1 p1)
        bolBearB p1 p1)
      bolOneOne p2 p2
  let stolenId := ((g3pD0.permanentsOf p2).find? (·.printed.name == "Mid Three Bol Test")).get!.id
  let p1BearA := ((g3pD0.permanentsOf p1).find? (·.printed.name == "Bolster Bear A")).get!.id
  let p2TinyId := ((g3pD0.permanentsOf p2).find? (·.printed.name == "Tiny One Bol Test")).get!.id
  let g3pD1 := Idle.settle (bolCastTargetPerm g3pD0 p0 bolStealSpell stolenId) 60
  let g3pD2 := mustApply (mustApply g3pD1 p0 .pass) p1 .pass
  let g3pDP1 := bolPassAll (bolCastToStack g3pD2 p2 bolEachPlayerFlyingSpell)
  let g3pDP0Gone := mustApply g3pDP1 p0 .concede
  let g3pDDone := Idle.settle (mustApply g3pDP0Gone p1 (.choosePermanents #[p1BearA])) 60
  let stolenCounterActor? :=
    (g3pDDone.events.extract g3pD2.events.size g3pDDone.events.size).findSome? fun ev =>
      match ev with
      | .rules _ (.permanent (.counters (.object eo) .plusOnePlusOne (.put _) actor)) _ _ =>
        if eo.id == some stolenId then some actor else none
      | _ => none
  let dCevs := (g3pDDone.events.extract g3pD2.events.size g3pDDone.events.size).filter fun ev =>
    !ev.countersPutInEvent.isEmpty
  let dSameBatchOk :=
    dCevs.size == 3 &&
    (match dCevs[0]?, dCevs[1]?, dCevs[2]? with
     | some e0, some e1, some e2 =>
       (bolEventBatch? e0).isSome &&
       bolEventBatch? e0 == bolEventBatch? e1 &&
       bolEventBatch? e1 == bolEventBatch? e2
     | _, _, _ => false)
  let dReplayed := g3pD2.replayEvents (g3pDDone.events.extract g3pD2.events.size g3pDDone.events.size)
  let ffaCase4Ok :=
    g3pD1.controlledBy (g3pD1.object! stolenId) p0 &&
    (match g3pDP1.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (g3pDP0Gone.findPlayer? p0).any (·.leftTheGame) &&
    g3pDP0Gone.controlledBy (g3pDP0Gone.object! stolenId) p2 &&
    (match g3pDP0Gone.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (g3pDDone.object! stolenId).status.plusOnePlusOne == 2 &&
    (g3pDDone.object! p1BearA).status.plusOnePlusOne == 2 &&
    (g3pDDone.object! p2TinyId).status.plusOnePlusOne == 2 &&
    stolenCounterActor? == some (some p2) &&
    dSameBatchOk &&
    g3pDDone.hasFlying (g3pDDone.object! stolenId) &&
    g3pDDone.hasFlying (g3pDDone.object! p1BearA) &&
    g3pDDone.hasFlying (g3pDDone.object! p2TinyId) &&
    (dReplayed.object! stolenId).status.plusOnePlusOne == 2 &&
    dReplayed.hasFlying (dReplayed.object! stolenId)
  -- (d2) StepOutcome `"That creature"` delivery across interactive tie-break AND CR 616.1 replacement pause!
  let gBind0 := addPermanent (addPermanent (addPermanent (addPermanent bolMain bolBearA ⟨0⟩ ⟨0⟩) bolBearB ⟨0⟩ ⟨0⟩) bolDoublingSeason ⟨0⟩ ⟨0⟩) bolHardenedScales ⟨0⟩ ⟨0⟩
  let bindB := (namedPermanent gBind0 "Bolster Bear B").id
  let gBindP1 := bolPassAll (bolCastToStack gBind0 ⟨0⟩ bolGrantFlyingSpell)
  let gBindP2 := mustApply gBindP1 ⟨0⟩ (.choosePermanents #[bindB])
  let bindFollowUpOk :=
    match gBindP2.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs[0]? with
      | some r0 =>
        let gBindDone := Idle.settle (mustApply gBindP2 ⟨0⟩ (.chooseReplacement r0)) 60
        cs.size == 2 &&
        ((namedPermanent gBindDone "Bolster Bear B").status.plusOnePlusOne == 5 ||
          (namedPermanent gBindDone "Bolster Bear B").status.plusOnePlusOne == 6) &&
        gBindDone.hasFlying (namedPermanent gBindDone "Bolster Bear B") &&
        !gBindDone.hasFlying (namedPermanent gBindDone "Bolster Bear A")
      | none => false
    | _ => false
  -- (e) Two-Headed Giant (CR 810.5): Head 0 bolsters ONLY its own 2/2, ignoring teammate Head 1's smaller 1/1!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let h0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != h0 && g2h0.areTeammates h0 pl.id).get!.id
  let g2h1 := addPermanent (addPermanent g2h0 bolBearA h0 h0) bolOneOne mate mate
  let g2hDone := bolCastToBf g2h1 h0 bolCachedDefenses
  let twoHgOk :=
    ((g2hDone.permanentsOf h0).find? (·.printed.name == "Bolster Bear A")).any (·.status.plusOnePlusOne == 3) &&
    ((g2hDone.permanentsOf mate).find? (·.printed.name == "Tiny One Bol Test")).any (·.status.plusOnePlusOne == 0)
  -- (f) CR 724 Controlling another player: controller makes the Bolster tie-break choice for the controlled player!
  let gCtrl0 := addPermanent (addPermanent bolMain bolBearA ⟨1⟩ ⟨1⟩) bolBearB ⟨1⟩ ⟨1⟩
  let gCtrl1 := Idle.settle (bolCastTargetPlayer gCtrl0 ⟨0⟩ bolMindslaver ⟨1⟩) 60
  let gCtrlP1Turn := bolAdvanceToNextTurnMain gCtrl1 ⟨1⟩
  let p1BearB := ((gCtrlP1Turn.permanentsOf ⟨1⟩).find? (·.printed.name == "Bolster Bear B")).get!.id
  let gCtrlCast0 := addToHand (bolEveryColor gCtrlP1Turn ⟨1⟩ 8) bolCachedDefenses ⟨1⟩
  let gCtrlCast1 := mustApply gCtrlCast0 ⟨0⟩ (.cast (handCardNamed gCtrlCast0 ⟨1⟩ "Cached Defenses").id)
  let gCtrlCast2 := bolPassAll (mustApply gCtrlCast1 ⟨0⟩ .pay)
  let gCtrlDone := Idle.settle (mustApply gCtrlCast2 ⟨0⟩ (.choosePermanents #[p1BearB])) 40
  let ctrlOtherOk :=
    (gCtrlDone.object! p1BearB).status.plusOnePlusOne == 3
  -- (g) Deterministic `Game.replayEvents` across tie-break choice + simultaneous APNAP counter batch!
  let replayed := gAp0.replayEvents (gApDone.events.extract gAp0.events.size gApDone.events.size)
  let replayOk :=
    (replayed.object! p0A).status.plusOnePlusOne == 2 &&
    (replayed.object! p1B).status.plusOnePlusOne == 2 &&
    (replayed.player ⟨0⟩).life == (gApDone.player ⟨0⟩).life &&
    replayed.events.size == gApDone.events.size
  apnapOk && apnapReplOk && variantsOk && ffaCase1Ok && ffaCase2Ok && ffaCase3Ok && ffaCase4Ok && bindFollowUpOk && twoHgOk && ctrlOtherOk && replayOk

/-! ### Section 7: *Optimus Prime, Autobot Leader* Follow-Up Linking (`"The chosen creature"` & `"When that creature ... this turn"`, CR 608.2c / 603.7) -/

#guard
  -- (a) Unique least-toughness creature (`1/1`) vs. larger creature (`3/3`) alongside Optimus Prime (`6/8`):
  -- Attack with `1/1` and `3/3`: Bolster 2 chooses `1/1` -> `1/1` gets +2/+2 and gains trample, `3/3` gets neither.
  let gOpt0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent bolMain bolOptimusPrime ⟨0⟩ ⟨0⟩)
          bolOneOne ⟨0⟩ ⟨0⟩)
        bolThreeThree ⟨0⟩ ⟨0⟩)
      bolFiveFive ⟨1⟩ ⟨1⟩
  let optId := (namedPermanent gOpt0 "Optimus Prime, Autobot Leader").id
  let oneId := (namedPermanent gOpt0 "Tiny One Bol Test").id
  let threeId := (namedPermanent gOpt0 "Mid Three Bol Test").id
  let wallId := (namedPermanent gOpt0 "Big Five Bol Test").id
  let gOptAtk := skipToPending gOpt0 .declareAttackers 40
  let gOptDec := mustApply gOptAtk ⟨0⟩ (.declareAttackers #[oneId, threeId])
  let gOptPostTrig := Idle.settle gOptDec 40
  let optTrampleOk :=
    (gOptPostTrig.object! oneId).status.plusOnePlusOne == 2 &&
    (gOptPostTrig.object! threeId).status.plusOnePlusOne == 0 &&
    gOptPostTrig.hasTrample (gOptPostTrig.object! oneId) &&
    !gOptPostTrig.hasTrample (gOptPostTrig.object! threeId) &&
    !(gOptPostTrig.object! optId).status.transformed
  -- Branch A: opponent blocks the bolstered `1/1` (now 3/3 trample) with a 5/5 (0 combat damage to player),
  -- leaving the non-bolstered `3/3` unblocked (deals 3 combat damage to player) -> Optimus does NOT convert!
  let gOptBlkA := skipToPending gOptPostTrig .declareBlockers 40
  let gOptDoneA := skipTo (mustApply gOptBlkA ⟨1⟩ (.declareBlockers #[(wallId, oneId)])) .postcombatMain 60
  let optNonBolsteredNoConvertOk :=
    !(gOptDoneA.object! optId).status.transformed &&
    gOptDoneA.name (gOptDoneA.object! optId) == "Optimus Prime, Autobot Leader" &&
    (gOptDoneA.player ⟨1⟩).life == (gOpt0.player ⟨1⟩).life - 3
  -- Branch B: opponent blocks the non-bolstered `3/3` with the 5/5, leaving the bolstered `1/1` (now 3/3)
  -- unblocked (deals 3 combat damage to player) -> delayed trigger fires and converts Optimus to Hero!
  let gOptDoneB := skipTo (mustApply gOptBlkA ⟨1⟩ (.declareBlockers #[(wallId, threeId)])) .postcombatMain 60
  let optBolsteredConvertsOk :=
    (gOptDoneB.object! optId).status.transformed &&
    gOptDoneB.name (gOptDoneB.object! optId) == "Optimus Prime, Hero" &&
    (gOptDoneB.player ⟨1⟩).life == (gOpt0.player ⟨1⟩).life - 3
  -- (b) Tie-break path (`2/2` Bear A & `2/2` Bear B tied): player picks Bear B ->
  -- ONLY Bear B gets +2/+2 and trample; Bear A dealing combat damage does NOT convert Optimus,
  -- while Bear B dealing combat damage DOES convert Optimus!
  let gTieOpt0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent bolMain bolOptimusPrime ⟨0⟩ ⟨0⟩)
          bolBearA ⟨0⟩ ⟨0⟩)
        bolBearB ⟨0⟩ ⟨0⟩)
      bolFiveFive ⟨1⟩ ⟨1⟩
  let tOptId := (namedPermanent gTieOpt0 "Optimus Prime, Autobot Leader").id
  let tAId := (namedPermanent gTieOpt0 "Bolster Bear A").id
  let tBId := (namedPermanent gTieOpt0 "Bolster Bear B").id
  let tWallId := (namedPermanent gTieOpt0 "Big Five Bol Test").id
  let gTieOptAtk := skipToPending gTieOpt0 .declareAttackers 40
  let gTieOptDec := bolPassAll (mustApply gTieOptAtk ⟨0⟩ (.declareAttackers #[tAId, tBId]))
  let gTieOptPost := Idle.settle (mustApply gTieOptDec ⟨0⟩ (.choosePermanents #[tBId])) 40
  let tieTrampleOk :=
    (gTieOptPost.object! tBId).status.plusOnePlusOne == 2 &&
    (gTieOptPost.object! tAId).status.plusOnePlusOne == 0 &&
    gTieOptPost.hasTrample (gTieOptPost.object! tBId) &&
    !gTieOptPost.hasTrample (gTieOptPost.object! tAId)
  let gTieOptBlk := skipToPending gTieOptPost .declareBlockers 40
  let gTieOptNoConv := skipTo (mustApply gTieOptBlk ⟨1⟩ (.declareBlockers #[(tWallId, tBId)])) .postcombatMain 60
  let gTieOptConv := skipTo (mustApply gTieOptBlk ⟨1⟩ (.declareBlockers #[(tWallId, tAId)])) .postcombatMain 60
  let tieReplay := gTieOpt0.replayEvents (gTieOptConv.events.extract gTieOpt0.events.size gTieOptConv.events.size)
  let tieConvertOk :=
    !(gTieOptNoConv.object! tOptId).status.transformed &&
    (gTieOptConv.object! tOptId).status.transformed &&
    gTieOptConv.name (gTieOptConv.object! tOptId) == "Optimus Prime, Hero" &&
    (tieReplay.object! tOptId).status.transformed
  -- (c) CR 603.7b stated duration (`"this turn"`): `oneShot := false` so the delayed trigger fires
  -- on EVERY matching combat-damage event that turn! Give the bolstered creature double strike,
  -- counter the first-strike convert trigger with Stifle -> Optimus stays front-face -> regular
  -- combat damage fires the delayed trigger a SECOND time and converts Optimus to Hero!
  let gDs0 :=
    addPermanent
      (addPermanent
        (addPermanent bolMain bolOptimusPrime ⟨0⟩ ⟨0⟩)
        bolDoubleStrikeOne ⟨0⟩ ⟨0⟩)
      bolThreeThree ⟨0⟩ ⟨0⟩
  let dsOptId := (namedPermanent gDs0 "Optimus Prime, Autobot Leader").id
  let dsOneId := (namedPermanent gDs0 "Double Strike One Bol Test").id
  let gDsAtk := skipToPending gDs0 .declareAttackers 40
  let gDsPostTrig := Idle.settle (mustApply gDsAtk ⟨0⟩ (.declareAttackers #[dsOneId])) 40
  let gDsBlk := skipToPending gDsPostTrig .declareBlockers 40
  let gDsNoBlk := mustApply gDsBlk ⟨1⟩ (.declareBlockers #[])
  -- Pass priority in Declare Blockers to enter first-strike combat damage step where the trigger stacks!
  let gDsFirstTrig := mustApply (mustApply gDsNoBlk ⟨0⟩ .pass) ⟨1⟩ .pass
  let dsTrigOk :=
    gDsFirstTrig.step == .combatDamage &&
    gDsFirstTrig.stack.size == 1 &&
    !(gDsFirstTrig.object! dsOptId).status.transformed
  -- Player 1 casts Stifle targeting the first-strike convert trigger!
  let dsTrigId := gDsFirstTrig.stack.back!.objectId
  let gDsP1 := bolPassTo gDsFirstTrig ⟨1⟩
  let gDsHand := addToHand (bolEveryColor gDsP1 ⟨1⟩ 6) bolStifle ⟨1⟩
  let gDsCast := mustApply gDsHand ⟨1⟩ (.cast (handCardNamed gDsHand ⟨1⟩ "Stifle Bol Test").id)
  let gDsTgt := mustApply gDsCast ⟨1⟩ (.target (.card dsTrigId))
  let gDsPaid := mustApply gDsTgt ⟨1⟩ .pay
  let gDsAfterStifle := Idle.settle gDsPaid 40
  let dsStifledOk :=
    gDsAfterStifle.stack.isEmpty &&
    !(gDsAfterStifle.object! dsOptId).status.transformed &&
    gDsAfterStifle.name (gDsAfterStifle.object! dsOptId) == "Optimus Prime, Autobot Leader"
  -- Advance through regular combat damage step to postcombat main: second hit fires trigger again and converts Optimus!
  let gDsDone := skipTo gDsAfterStifle .postcombatMain 60
  let dsReplay := gDs0.replayEvents (gDsDone.events.extract gDs0.events.size gDsDone.events.size)
  let dsSecondHitConvertsOk :=
    dsTrigOk && dsStifledOk &&
    (gDsDone.object! dsOptId).status.transformed &&
    gDsDone.name (gDsDone.object! dsOptId) == "Optimus Prime, Hero" &&
    (gDsDone.player ⟨1⟩).life == (gDs0.player ⟨1⟩).life - 6 &&
    (dsReplay.object! dsOptId).status.transformed
  -- (d) `", then "` form (`"Bolster 2, then the chosen creature gains trample until end of turn."`)
  let gThen0 := addPermanent (addPermanent bolMain bolOneOne ⟨0⟩ ⟨0⟩) bolThreeThree ⟨0⟩ ⟨0⟩
  let gThen1 := bolCastToBf gThen0 ⟨0⟩ bolThenChosenTrample
  let thenFormOk :=
    (namedPermanent gThen1 "Tiny One Bol Test").status.plusOnePlusOne == 2 &&
    gThen1.hasTrample (namedPermanent gThen1 "Tiny One Bol Test") &&
    !gThen1.hasTrample (namedPermanent gThen1 "Mid Three Bol Test")
  optTrampleOk && optNonBolsteredNoConvertOk && optBolsteredConvertsOk &&
    tieTrampleOk && tieConvertOk && dsSecondHitConvertsOk && thenFormOk

end Mtg.Engine.Tests.Bolster
end

/-! ## Consolidated from `MaxSpeed.lean` -/

section
/-!
# Max speed (CR 702.178)

End-to-end parser, `ToOracle` round-trip, and runtime gameplay tests covering
CR 702.178 (`702.178a–b`) and official Gatherer rulings 1904 and 1905:
- `Max speed — [Ability]` parses strictly as a static ability granting `[Ability]`
  while your speed is 4 (CR 702.178a), never as a printed keyword, activated
  ability, or triggered ability
- Speed thresholds (`none` / 0, 1, 2, 3 vs. 4) including natural progression via
  `Start your engines!` (CR 702.179) and per-player speed isolation (CR 702.178a)
- Battlefield `Max speed —` keywords (bare keywords, Ward, Equip, Prowess),
  activated abilities (regular, mana with `ManaSolver`, Exhaust, Equip with cost
  reduction, modal, linked mana-spent triggers), triggered abilities (cast,
  look-back dies LKI, state triggers, triggered mana abilities, modal), and static
  abilities (Layer 7c buffs, Layer 6 peer keywords & Chromatic Lantern, cost
  modifiers, draw replacement, player rules, `cantHaveKeywords`, and *Tsagan,
  Raider Warlord*)
- CR 702.178b non-battlefield zone enforcement:
  - Battlefield-only abilities granted by `Max speed —` do NOT exist on objects
    in the hand, graveyard, exile, or stack even at speed 4
  - Abilities stating non-battlefield zones function from those zones at speed 4
    (graveyard activated abilities, hand activated abilities, self-graveyard &
    self-exile cast permissions, face-down exile guard, spell cost reductions,
    spell uncounterability, Flash, Cycling, Unearth, Flashback, stack cast
    triggers, graveyard upkeep triggers, cycle triggers, and graveyard-active
    continuous statics)
- Explicit CR 702.178a / Ruling 1905 equivalence (`"As long as your speed is 4,
  this object has ..."` and `"As long as you have max speed, this object has ..."`),
  canonical `ToOracle` round-trips, distinct non-grant statics, control change,
  phasing, Layer 6 ability removal, CR 613.7a timestamps, copy effects, and
  quoted `Max speed —` grants on Equipment
-/

namespace Mtg.Engine.Tests.MaxSpeed
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def msMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def msNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "msNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def msSetSpeed (g : Game) (p : PlayerId) (spd : Nat) : Game :=
  g.record (GameEvent.speedSet g.turnNumber p spd (cause := .gameRule .speedIncrease))

private def msRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-! ### 1. Parser, Structural CR 702.178a AST & Canonical `ToOracle` Round-Trip -/

private def msKeywordCard : CardDef :=
  fromOracle [
    "Sky Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "Max speed — Flying, lifelink"
  ]

private def msKeywordExplicitCard : CardDef :=
  fromOracle [
    "Sky Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "As long as your speed is 4, this object has flying and lifelink."
  ]

private def msWardCard : CardDef :=
  fromOracle [
    "Aegis Racer", "{2}", "Artifact",
    "Max speed — Ward {2}"
  ]

private def msEquipCard : CardDef :=
  fromOracle [
    "Blade Racer", "{2}", "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Max speed — Equip {2}"
  ]

private def msProwessCard : CardDef :=
  fromOracle [
    "Spark Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "Max speed — Prowess"
  ]

private def msActivatedDrawCard : CardDef :=
  fromOracle [
    "Tome Racer", "{2}", "Artifact",
    "Max speed — {1}: Draw a card."
  ]

private def msActivatedDrawExplicitCard : CardDef :=
  fromOracle [
    "Tome Racer", "{2}", "Artifact",
    "As long as you have max speed, this object has \"{1}: Draw a card.\""
  ]

private def msActivatedManaCard : CardDef :=
  fromOracle [
    "Raceway Spire", "{2}", "Artifact",
    "Max speed — {T}: Add {W}."
  ]

private def msActivatedExhaustCard : CardDef :=
  fromOracle [
    "Turbo Engine", "{2}", "Artifact",
    "Max speed — Exhaust — {1}: Draw a card."
  ]

private def msActivatedEquipReductionCard : CardDef :=
  fromOracle [
    "Forge Racer", "{2}", "Artifact — Equipment",
    "Equipped creature gets +2/+2.",
    "Max speed — Equip {3}. This ability costs {1} less to activate for each Equipment you control."
  ]

private def msTriggeredCastCard : CardDef :=
  fromOracle [
    "Echo Racer", "{2}", "Artifact",
    "Max speed — Whenever you cast an instant or sorcery spell, draw a card."
  ]

private def msTriggeredCastExplicitCard : CardDef :=
  fromOracle [
    "Echo Racer", "{2}", "Artifact",
    "As long as your speed is 4, this object has \"Whenever you cast an instant or sorcery spell, draw a card.\""
  ]

private def msTriggeredDiesCard : CardDef :=
  fromOracle [
    "Legacy Racer", "{2}", "Artifact",
    "Max speed — When Legacy Racer dies, draw two cards."
  ]

private def msStateTriggerCard : CardDef :=
  fromOracle [
    "Fragile Racer", "{2}", "Artifact",
    "Max speed — When you control no creatures, sacrifice Fragile Racer."
  ]

private def msStateCounterCard : CardDef :=
  fromOracle [
    "Charged Racer", "{2}", "Artifact",
    "Max speed — When there are two or more charge counters on this artifact, exile it."
  ]

private def msTriggeredManaCard : CardDef :=
  fromOracle [
    "Bloom Racer", "{2}", "Artifact",
    "Max speed — Whenever you tap a land for mana, add an additional {G}."
  ]

private def msStaticLordCard : CardDef :=
  fromOracle [
    "Banner Racer", "{2}", "Artifact",
    "Max speed — Creatures you control get +1/+1."
  ]

private def msStaticPeerFlyCard : CardDef :=
  fromOracle [
    "Gale Racer", "{2}", "Artifact",
    "Max speed — Creatures you control have flying."
  ]

private def msStaticLanternCard : CardDef :=
  fromOracle [
    "Rainbow Racer", "{2}", "Artifact",
    "Max speed — Lands you control have \"{T}: Add one mana of any color.\""
  ]

private def msStaticCostCard : CardDef :=
  fromOracle [
    "Focus Racer", "{2}", "Artifact",
    "Max speed — Instant and sorcery spells you cast cost {1} less to cast."
  ]

private def msStaticDrawReplCard : CardDef :=
  fromOracle [
    "Verbose Racer", "{1}{U}", "Creature — Homunculus", "0/4",
    "Max speed — If you would draw a card, draw two cards instead."
  ]

private def msStaticPlayerHexproofCard : CardDef :=
  fromOracle [
    "Sanctuary Racer", "{2}", "Artifact",
    "Max speed — You have hexproof."
  ]

private def msStaticCantHaveHexproofCard : CardDef :=
  fromOracle [
    "Beacon Racer", "{2}", "Artifact",
    "Max speed — Creatures your opponents control can't have hexproof."
  ]

private def msNonGrantStaticCard : CardDef :=
  fromOracle [
    "Golem Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "As long as you have max speed, this creature gets +2/+2."
  ]

private def msGrantSelfBuffCard : CardDef :=
  fromOracle [
    "Golem Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "Max speed — This creature gets +2/+2."
  ]

private def msModalActivatedCard : CardDef :=
  fromOracle [
    "Oracle Racer", "{2}", "Artifact",
    "Max speed — {T}: Choose one —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def msModalTriggeredCard : CardDef :=
  fromOracle [
    "Prophet Racer", "{2}", "Artifact",
    "Max speed — At the beginning of your end step, choose one —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def msCompoundExplicitCard : CardDef :=
  fromOracle [
    "Dual Racer", "{2}", "Artifact Creature — Construct", "2/2",
    "As long as your speed is 4, this creature has flying and \"{1}: Draw a card.\""
  ]

private def msManaSpentPrintedCard : CardDef :=
  fromOracle [
    "Wellspring Racer", "{2}", "Artifact",
    "Max speed — {T}: Add {G}. When that mana is spent to cast a spell, draw a card."
  ]

private def msQuotedGrantEquipCard : CardDef :=
  fromOracle [
    "Speed Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"Max speed — Flying.\"",
    "Equip {1}"
  ]

private def msQuotedCantHaveEquipCard : CardDef :=
  fromOracle [
    "Beacon Speed Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"Max speed — Creatures your opponents control can't have hexproof.\"",
    "Equip {1}"
  ]

private def msQuotedManaSpentEquipCard : CardDef :=
  fromOracle [
    "Wellspring Speed Harness", "{2}", "Artifact — Equipment",
    "Equipped creature has \"Max speed — {T}: Add {G}. When that mana is spent to cast a spell, draw a card.\"",
    "Equip {1}"
  ]

-- CR 702.178b non-battlefield cards
private def msGyActivatedCard : CardDef :=
  fromOracle [
    "Goblin Surveyor Test", "{2}{R}", "Creature — Goblin Scout", "3/2",
    "Start your engines!",
    "Max speed — {3}, Exile this card from your graveyard: Draw a card."
  ]

private def msGyActivatedExplicitCard : CardDef :=
  fromOracle [
    "Goblin Surveyor Test", "{2}{R}", "Creature — Goblin Scout", "3/2",
    "Start your engines!",
    "As long as you have max speed, this object has \"{3}, Exile this card from your graveyard: Draw a card.\""
  ]

private def msHandActivatedCard : CardDef :=
  fromOracle [
    "Hand Spark Racer", "{2}{R}", "Creature — Goblin", "2/2",
    "Max speed — {1}, Discard this card: Draw a card."
  ]

private def msGyCastCard : CardDef :=
  fromOracle [
    "Lightwheel Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Start your engines!",
    "Enchanted creature gets +1/+1 and has vigilance.",
    "Max speed — You may cast this card from your graveyard."
  ]

private def msGyCastExplicitCard : CardDef :=
  fromOracle [
    "Lightwheel Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Start your engines!",
    "Enchanted creature gets +1/+1 and has vigilance.",
    "As long as your speed is 4, this object has \"You may cast this card from your graveyard.\""
  ]

private def msExileCastCard : CardDef :=
  fromOracle [
    "Eternal Racer", "{1}{R}", "Creature — Goblin", "2/1",
    "Max speed — You may cast this card from exile."
  ]

private def msSpellCostReductionCard : CardDef :=
  fromOracle [
    "Boost Bolt", "{1}{R}", "Instant",
    "Max speed — This spell costs {1} less to cast.",
    "You gain 2 life."
  ]

private def msSpellUncounterableCard : CardDef :=
  fromOracle [
    "Unstoppable Sprint", "{R}", "Instant",
    "Max speed — This spell can't be countered.",
    "You gain 3 life."
  ]

private def msFlashCard : CardDef :=
  fromOracle [
    "Quick Racer", "{1}{G}", "Creature — Elf", "2/2",
    "Max speed — Flash"
  ]

private def msCyclingCard : CardDef :=
  fromOracle [
    "Drift Racer", "{2}{U}", "Creature — Merfolk", "2/2",
    "Max speed — Cycling {2}"
  ]

private def msUnearthCard : CardDef :=
  fromOracle [
    "Scrap Racer", "{2}{B}", "Creature — Zombie", "2/2",
    "Max speed — Unearth {1}"
  ]

private def msFlashbackCard : CardDef :=
  fromOracle [
    "Replay Spark", "{1}{R}", "Sorcery",
    "Max speed — Flashback {R}",
    "You gain 2 life."
  ]

private def msCastTriggerSpellCard : CardDef :=
  fromOracle [
    "Overdrive Pulse", "{1}{R}", "Sorcery",
    "Max speed — When you cast this spell, draw a card.",
    "You gain 1 life."
  ]

private def msGyUpkeepTriggerCard : CardDef :=
  fromOracle [
    "Revenant Racer", "{2}{B}", "Creature — Skeleton", "2/1",
    "Max speed — At the beginning of your upkeep, if this card is in your graveyard, return this card to your hand."
  ]

private def msCycleTriggerCard : CardDef :=
  fromOracle [
    "Slipstream Racer", "{2}{U}", "Creature — Pilot", "2/2",
    "Cycling {1}",
    "Max speed — When you cycle this card, draw a card."
  ]

private def msGyHasteCard : CardDef :=
  fromOracle [
    "Fury Racer", "{3}{R}", "Creature — Incarnation", "2/2",
    "Max speed — As long as this card is in your graveyard, creatures you control have haste."
  ]

-- Structural CR 702.178a checks: `Max speed — [Ability]` lives strictly on `staticAbilities`,
-- never on `keywords`, `activatedAbilities`, or `triggeredAbilities`; direct activated/triggered
-- parsers reject `Max speed —`.
#guard
  tsaganRaiderWarlord.staticAbilities.size == 1 &&
    msRoundtripOk tsaganRaiderWarlord &&
    tsaganRaiderWarlord.renderFullOracle.contains "Max speed — " &&
    msKeywordCard.keywords.isEmpty && msKeywordCard.staticAbilities.size == 1 &&
    msWardCard.keywords.isEmpty && msWardCard.staticAbilities.size == 1 &&
    msEquipCard.keywords.isEmpty && msEquipCard.activatedAbilities.isEmpty &&
    msProwessCard.keywords.isEmpty && msProwessCard.staticAbilities.size == 1 &&
    msActivatedDrawCard.activatedAbilities.isEmpty && msActivatedDrawCard.staticAbilities.size == 1 &&
    msActivatedManaCard.activatedAbilities.isEmpty && msActivatedManaCard.staticAbilities.size == 1 &&
    msActivatedExhaustCard.activatedAbilities.isEmpty && msActivatedExhaustCard.staticAbilities.size == 1 &&
    msActivatedEquipReductionCard.activatedAbilities.isEmpty && msActivatedEquipReductionCard.staticAbilities.size == 2 &&
    msTriggeredCastCard.triggeredAbilities.isEmpty && msTriggeredCastCard.staticAbilities.size == 1 &&
    msTriggeredDiesCard.triggeredAbilities.isEmpty && msTriggeredDiesCard.staticAbilities.size == 1 &&
    msStateTriggerCard.triggeredAbilities.isEmpty && msStateTriggerCard.staticAbilities.size == 1 &&
    msTriggeredManaCard.triggeredAbilities.isEmpty && msTriggeredManaCard.staticAbilities.size == 1 &&
    msStaticLordCard.staticAbilities.size == 1 &&
    msStaticPeerFlyCard.staticAbilities.size == 1 &&
    msStaticLanternCard.staticAbilities.size == 1 &&
    msStaticCostCard.staticAbilities.size == 1 &&
    msStaticDrawReplCard.staticAbilities.size == 1 &&
    msStaticPlayerHexproofCard.staticAbilities.size == 1 &&
    msStaticCantHaveHexproofCard.staticAbilities.size == 1 &&
    msManaSpentPrintedCard.staticAbilities.size == 1 &&
    msManaSpentPrintedCard.activatedAbilities.isEmpty &&
    msManaSpentPrintedCard.triggeredAbilities.isEmpty &&
    msGyActivatedCard.activatedAbilities.isEmpty && msGyActivatedCard.staticAbilities.size == 1 &&
    msHandActivatedCard.activatedAbilities.isEmpty && msHandActivatedCard.staticAbilities.size == 1 &&
    msGyCastCard.staticAbilities.size == 2 &&
    msExileCastCard.staticAbilities.size == 1 &&
    msSpellCostReductionCard.staticAbilities.size == 1 &&
    msSpellUncounterableCard.staticAbilities.size == 1 &&
    msFlashCard.keywords.isEmpty && msFlashCard.staticAbilities.size == 1 &&
    msCyclingCard.keywords.isEmpty && msCyclingCard.staticAbilities.size == 1 &&
    msUnearthCard.keywords.isEmpty && msUnearthCard.staticAbilities.size == 1 &&
    msFlashbackCard.keywords.isEmpty && msFlashbackCard.staticAbilities.size == 1 &&
    msCastTriggerSpellCard.triggeredAbilities.isEmpty && msCastTriggerSpellCard.staticAbilities.size == 1 &&
    msGyUpkeepTriggerCard.triggeredAbilities.isEmpty && msGyUpkeepTriggerCard.staticAbilities.size == 1 &&
    msCycleTriggerCard.triggeredAbilities.isEmpty && msCycleTriggerCard.staticAbilities.size == 1 &&
    msGyHasteCard.staticAbilities.size == 1 &&
    (Parser.parseActivatedAbilityComp "Max speed — {T}: Draw a card.").isNone &&
    (Parser.parseTriggeredAbilityComp "Max speed — At the beginning of your end step, draw a card.").isNone

-- Canonical `ToOracle` round-trip across all `Max speed —` forms and explicit CR 702.178a equivalence.
#guard msRoundtripOk msKeywordCard
#guard msRoundtripOk msWardCard
#guard msRoundtripOk msEquipCard
#guard msRoundtripOk msProwessCard
#guard msRoundtripOk msActivatedDrawCard
#guard msRoundtripOk msActivatedManaCard
#guard msRoundtripOk msActivatedExhaustCard
#guard msRoundtripOk msActivatedEquipReductionCard
#guard msRoundtripOk msTriggeredCastCard
#guard msRoundtripOk msTriggeredDiesCard
#guard msRoundtripOk msStateCounterCard
#guard msRoundtripOk msTriggeredManaCard
#guard msRoundtripOk msStaticLordCard
#guard msRoundtripOk msStaticPeerFlyCard
#guard msRoundtripOk msStaticLanternCard
#guard msRoundtripOk msStaticCostCard
#guard msRoundtripOk msStaticDrawReplCard
#guard msRoundtripOk msStaticPlayerHexproofCard
#guard msRoundtripOk msStaticCantHaveHexproofCard
#guard msRoundtripOk msNonGrantStaticCard
#guard msRoundtripOk msGrantSelfBuffCard
#guard msRoundtripOk msModalActivatedCard
#guard msRoundtripOk msModalTriggeredCard
#guard msRoundtripOk msCompoundExplicitCard
#guard msRoundtripOk msManaSpentPrintedCard
#guard msRoundtripOk msQuotedGrantEquipCard
#guard msRoundtripOk msQuotedCantHaveEquipCard
#guard msRoundtripOk msQuotedManaSpentEquipCard
#guard msRoundtripOk msGyActivatedCard
#guard msRoundtripOk msHandActivatedCard
#guard msRoundtripOk msGyCastCard
#guard msRoundtripOk msExileCastCard
#guard msRoundtripOk msSpellCostReductionCard
#guard msRoundtripOk msSpellUncounterableCard
#guard msRoundtripOk msFlashCard
#guard msRoundtripOk msCyclingCard
#guard msRoundtripOk msUnearthCard
#guard msRoundtripOk msFlashbackCard
#guard msRoundtripOk msCastTriggerSpellCard
#guard msRoundtripOk msGyUpkeepTriggerCard
#guard msRoundtripOk msCycleTriggerCard
#guard msRoundtripOk msGyHasteCard

-- CR 702.178a & Ruling 1905 equivalence: explicit `"As long as your speed is 4 / you have max speed,
-- this object has ..."` parses to the exact same canonical AST as `"Max speed — [Ability]"`,
-- while non-grant `"As long as you have max speed, this creature gets +2/+2."` stays distinct.
#guard
  msKeywordCard == msKeywordExplicitCard &&
    msActivatedDrawCard == msActivatedDrawExplicitCard &&
    msTriggeredCastCard == msTriggeredCastExplicitCard &&
    msGyActivatedCard == msGyActivatedExplicitCard &&
    msGyCastCard == msGyCastExplicitCard &&
    msNonGrantStaticCard != msGrantSelfBuffCard &&
    msNonGrantStaticCard.renderFullOracle.contains "As long as you have max speed, this creature gets +2/+2." &&
    msGrantSelfBuffCard.renderFullOracle.contains "Max speed — This creature gets +2/+2." &&
    msKeywordCard.renderFullOracle.contains "Max speed — Flying, lifelink" &&
    msActivatedDrawCard.renderFullOracle.contains "Max speed — {1}: Draw a card." &&
    msGyActivatedCard.renderFullOracle.contains "Max speed — {3}, Exile this card from your graveyard: Draw a card." &&
    msGyCastCard.renderFullOracle.contains "Max speed — You may cast this card from your graveyard."

/-! ### 2. CR 702.178a: Speed Thresholds (0–3 vs. 4) & Battlefield `Max speed — [Keyword]` -/

#guard
  -- Speed 0 (none), 1, 2, 3 all leave Max speed abilities inactive; speed 4 enables them.
  let g0 := addPermanent msMain msKeywordCard ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g0 "Sky Racer").id
  let s0 := !g0.hasFlying (g0.object! id) && !g0.hasLifelink (g0.object! id)
  let g1 := msSetSpeed g0 ⟨0⟩ 1
  let s1 := !g1.hasFlying (g1.object! id)
  let g2 := msSetSpeed g1 ⟨0⟩ 2
  let s2 := !g2.hasFlying (g2.object! id)
  let g3 := msSetSpeed g2 ⟨0⟩ 3
  let s3 := !g3.hasFlying (g3.object! id) && !g3.hasLifelink (g3.object! id)
  -- Opponent having speed 4 does NOT enable player 0's Max speed ability!
  let gOpp4 := msSetSpeed g3 ⟨1⟩ 4
  let opp4NoEffect := !gOpp4.hasFlying (gOpp4.object! id)
  let g4 := msSetSpeed g3 ⟨0⟩ 4
  let s4 := g4.hasFlying (g4.object! id) && g4.hasLifelink (g4.object! id)
  -- Ward {2}
  let gW3 := msSetSpeed (addPermanent msMain msWardCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let wid := (namedPermanent gW3 "Aegis Racer").id
  let wardOff := (gW3.wardCostsOn (gW3.object! wid)).isEmpty
  let gW4 := msSetSpeed gW3 ⟨0⟩ 4
  let wardOn := (gW4.wardCostsOn (gW4.object! wid)).size == 1
  -- Equip {2}
  let gE3 := withWhiteMana (msSetSpeed (addPermanent (addPermanent msMain msEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 4
  let eqId := (namedPermanent gE3 "Blade Racer").id
  let bearId := (namedPermanent gE3 "Grizzly Bears").id
  let equipOff := (gE3.activatedAbilitiesOf (gE3.object! eqId)).isEmpty
  let gE4 := msSetSpeed gE3 ⟨0⟩ 4
  let equipOn := (gE4.activatedAbilitiesOf (gE4.object! eqId)).size == 1
  let gEq := Idle.settle (mustApply (mustApply (mustApply gE4 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 20
  let equipWorked := (gEq.object! eqId).attachedTo == some bearId && gEq.power (gEq.object! bearId) == 4
  -- Prowess
  let heal := fromOracle ["Test Heal", "{W}", "Instant", "You gain 1 life."]
  let gP3 := addToHand (withWhiteMana (msSetSpeed (addPermanent msMain msProwessCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2) heal ⟨0⟩
  let pid := (namedPermanent gP3 "Spark Racer").id
  let gP3Cast := Idle.settle (mustApply (mustApply gP3 ⟨0⟩ (.cast (handCardNamed gP3 ⟨0⟩ "Test Heal").id)) ⟨0⟩ .pay) 20
  let prowessOff := gP3Cast.power (gP3Cast.object! pid) == 2 && gP3Cast.toughness (gP3Cast.object! pid) == 2
  let gP4 := msSetSpeed gP3 ⟨0⟩ 4
  let gP4Cast := Idle.settle (mustApply (mustApply gP4 ⟨0⟩ (.cast (handCardNamed gP4 ⟨0⟩ "Test Heal").id)) ⟨0⟩ .pay) 20
  let prowessOn := gP4Cast.power (gP4Cast.object! pid) == 3 && gP4Cast.toughness (gP4Cast.object! pid) == 3
  s0 && s1 && s2 && s3 && opp4NoEffect && s4 &&
    wardOff && wardOn && equipOff && equipOn && equipWorked && prowessOff && prowessOn

/-! ### 3. CR 702.178a: Battlefield `Max speed — [Activated]` (Regular, Mana, Exhaust, Equip Reduction) -/

#guard
  -- (a) Regular activated ability
  let g0 := withWhiteMana (msSetSpeed (addPermanent msMain msActivatedDrawCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2
  let tid := (namedPermanent g0 "Tome Racer").id
  let actOff := (g0.activatedAbilitiesOf (g0.object! tid)).isEmpty && !(g0.activateAbility ⟨0⟩ tid 0).isOk
  let g4 := msSetSpeed g0 ⟨0⟩ 4
  let gRes := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.activate tid 0)) ⟨0⟩ .pay) 20
  let actOn := (g4.activatedAbilitiesOf (g4.object! tid)).size == 1 && (gRes.player ⟨0⟩).hand.size == 1
  -- (b) Activated mana ability (CR 605.1a + ManaSolver)
  let wSpell := fromOracle ["White Ping", "{W}", "Instant", "You gain 1 life."]
  let gM3 := addToHand (msSetSpeed (addPermanent msMain msActivatedManaCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) wSpell ⟨0⟩
  let mid := (namedPermanent gM3 "Raceway Spire").id
  let spId := (handCardNamed gM3 ⟨0⟩ "White Ping").id
  let manaOff := (gM3.manaAbilityDefs (gM3.object! mid)).isEmpty &&
    !gM3.canPaySpellCostFromSources ⟨0⟩ (gM3.object! spId) (gM3.object! spId).printed.manaCost
  let gM4 := msSetSpeed gM3 ⟨0⟩ 4
  let manaSolverOk := (gM4.manaAbilityDefs (gM4.object! mid)).size == 1 &&
    gM4.canPaySpellCostFromSources ⟨0⟩ (gM4.object! spId) (gM4.object! spId).printed.manaCost
  let gMTap := mustApply gM4 ⟨0⟩ (.activateManaAbility mid 0 #[.colored .white])
  let manaProduced := (gMTap.player ⟨0⟩).manaPool.white == 1 && (gMTap.object! mid).status.tapped
  -- (c) Exhaust activated ability
  let gX4 := withWhiteMana (msSetSpeed (addPermanent msMain msActivatedExhaustCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 4
  let xid := (namedPermanent gX4 "Turbo Engine").id
  let gX1 := Idle.settle (mustApply (mustApply gX4 ⟨0⟩ (.activate xid 0)) ⟨0⟩ .pay) 20
  let exhaustOnceOk := (gX1.player ⟨0⟩).hand.size == 1 && !(gX1.activateAbility ⟨0⟩ xid 0).isOk
  -- (d) Equip with cost reduction (`Equip {3}`, minus `{1}` per Equipment = `{2}` for itself)
  let gEq4 := withWhiteMana (msSetSpeed (addPermanent (addPermanent msMain msActivatedEquipReductionCard ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 2
  let fId := (namedPermanent gEq4 "Forge Racer").id
  let fbId := (namedPermanent gEq4 "Grizzly Bears").id
  let gEqDone := Idle.settle (mustApply (mustApply (mustApply gEq4 ⟨0⟩ (.activate fId 0)) ⟨0⟩ (.target (.permanent fbId))) ⟨0⟩ .pay) 20
  let equipRedOk := (gEqDone.object! fId).attachedTo == some fbId && gEqDone.power (gEqDone.object! fbId) == 4
  actOff && actOn && manaOff && manaSolverOk && manaProduced && exhaustOnceOk && equipRedOk

/-! ### 4. CR 702.178a: Battlefield `Max speed — [Triggered]` (Cast, Dies LKI, State, Triggered Mana) -/

#guard
  let heal := fromOracle ["Test Heal", "{W}", "Instant", "You gain 1 life."]
  let shatter := fromOracle ["Shatter Test", "{R}", "Instant", "Destroy target artifact."]
  let doom := fromOracle ["Doom Test", "{B}", "Instant", "Destroy target creature."]
  -- (a) Cast trigger: does not fire at speed 3; fires at speed 4 and resolves even if destroyed in response (CR 113.7a)
  let gC3 := addToHand (withWhiteMana (msSetSpeed (addPermanent msMain msTriggeredCastCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2) heal ⟨0⟩
  let cid := (namedPermanent gC3 "Echo Racer").id
  let gC3Res := Idle.settle (mustApply (mustApply gC3 ⟨0⟩ (.cast (handCardNamed gC3 ⟨0⟩ "Test Heal").id)) ⟨0⟩ .pay) 20
  let castOff := (gC3Res.player ⟨0⟩).hand.isEmpty
  let gC4 := addToHand (withRedMana (msSetSpeed gC3 ⟨0⟩ 4) ⟨1⟩ 2) shatter ⟨1⟩
  let cHand0 := (gC4.player ⟨0⟩).hand.size
  let gC4Cast := mustApply (mustApply gC4 ⟨0⟩ (.cast (handCardNamed gC4 ⟨0⟩ "Test Heal").id)) ⟨0⟩ .pay
  let castTrigStacked := gC4Cast.stack.size == 2
  let gC4Pass := mustApply gC4Cast ⟨0⟩ .pass
  let gC4Resp := proposeTargeted gC4Pass ⟨1⟩ (handCardNamed gC4Pass ⟨1⟩ "Shatter Test").id (.permanent cid)
  let gC4Res := Idle.settle (mustApply gC4Resp ⟨1⟩ .pay) 20
  let castOn := !onBattlefield gC4Res "Echo Racer" && (gC4Res.player ⟨0⟩).hand.size == cHand0 - 1 + 1
  -- (b) Look-back dies trigger (CR 603.10a)
  let gD3 := addToHand (withRedMana (msSetSpeed (addPermanent msMain msTriggeredDiesCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2) shatter ⟨0⟩
  let did := (namedPermanent gD3 "Legacy Racer").id
  let dHand0 := (gD3.player ⟨0⟩).hand.size
  let gD3Dead := Idle.settle (mustApply (proposeTargeted gD3 ⟨0⟩ (handCardNamed gD3 ⟨0⟩ "Shatter Test").id (.permanent did)) ⟨0⟩ .pay) 20
  let diesOff := !onBattlefield gD3Dead "Legacy Racer" && (gD3Dead.player ⟨0⟩).hand.size == dHand0 - 1
  let gD4 := msSetSpeed gD3 ⟨0⟩ 4
  let gD4Dead := Idle.settle (mustApply (proposeTargeted gD4 ⟨0⟩ (handCardNamed gD4 ⟨0⟩ "Shatter Test").id (.permanent did)) ⟨0⟩ .pay) 20
  let diesOn := !onBattlefield gD4Dead "Legacy Racer" && (gD4Dead.player ⟨0⟩).hand.size == dHand0 - 1 + 2
  -- (c) State-triggered ability (CR 603.8)
  let gS3 := Idle.settle (msSetSpeed (addPermanent msMain msStateTriggerCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) 10
  let stateOff := onBattlefield gS3 "Fragile Racer"
  let gS4 := addPermanent (msSetSpeed (addPermanent msMain msStateTriggerCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) grizzlyBears ⟨0⟩ ⟨0⟩
  let gS4 := addToHand (withBlackMana gS4 ⟨0⟩ 2) doom ⟨0⟩
  let stateStaysWithBear := onBattlefield gS4 "Fragile Racer"
  let gS4 := Idle.settle (mustApply (proposeTargeted gS4 ⟨0⟩ (handCardNamed gS4 ⟨0⟩ "Doom Test").id
    (.permanent (namedPermanent gS4 "Grizzly Bears").id)) ⟨0⟩ .pay) 20
  let stateOn := !onBattlefield gS4 "Fragile Racer"
  -- (d) Triggered mana ability (CR 605.1b + ManaSolver)
  let twoGreen := fromOracle ["Green Pair", "{G}{G}", "Instant", "You gain 1 life."]
  let gTM3 := addToHand (addForests (msSetSpeed (addPermanent msMain msTriggeredManaCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1) twoGreen ⟨0⟩
  let fId := (namedPermanent gTM3 "Forest").id
  let gPairId := (handCardNamed gTM3 ⟨0⟩ "Green Pair").id
  let gTM3Tap := mustApply gTM3 ⟨0⟩ (.tapForMana fId (.colored .green))
  let tmOff := (gTM3Tap.player ⟨0⟩).manaPool.green == 1 && gTM3Tap.stack.isEmpty &&
    !gTM3.canPaySpellCostFromSources ⟨0⟩ (gTM3.object! gPairId)
      (gTM3.playManaCost (gTM3.object! gPairId) (gTM3.object! gPairId).printed)
  let gTM4 := msSetSpeed gTM3 ⟨0⟩ 4
  let tmSolverOk := gTM4.canPaySpellCostFromSources ⟨0⟩ (gTM4.object! gPairId)
    (gTM4.playManaCost (gTM4.object! gPairId) (gTM4.object! gPairId).printed)
  let gTM4Tap := mustApply gTM4 ⟨0⟩ (.tapForMana fId (.colored .green))
  let tmOn := (gTM4Tap.player ⟨0⟩).manaPool.green == 2 && gTM4Tap.stack.isEmpty
  castOff && castTrigStacked && castOn && diesOff && diesOn &&
    stateOff && stateStaysWithBear && stateOn && tmOff && tmSolverOk && tmOn

/-! ### 5. CR 702.178a: Battlefield `Max speed — [Static]` (Layers 6/7, Cost Mod, Replacements, Rules, Tsagan) -/

#guard
  -- (a) Layer 7c lord buff
  let gL3 := msSetSpeed (addPermanent (addPermanent msMain msStaticLordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let lBear := (namedPermanent gL3 "Grizzly Bears").id
  let lordOff := gL3.power (gL3.object! lBear) == 2
  let gL4 := msSetSpeed gL3 ⟨0⟩ 4
  let lordOn := gL4.power (gL4.object! lBear) == 3 && gL4.toughness (gL4.object! lBear) == 3
  -- (b) Layer 6 peer keyword grant + Tsagan compound Max speed static
  let gT3 := msSetSpeed (addPermanent (addPermanent msMain tsaganRaiderWarlord ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let tsId := (namedPermanent gT3 "Tsagan, Raider Warlord").id
  let tbId := (namedPermanent gT3 "Grizzly Bears").id
  let tsaganOff := !gT3.hasDeathtouch (gT3.object! tsId) && !gT3.hasFirstStrike (gT3.object! tbId)
  let gT4 := msSetSpeed gT3 ⟨0⟩ 4
  let tsaganOn := gT4.hasDeathtouch (gT4.object! tsId) && gT4.hasFirstStrike (gT4.object! tbId)
  -- (c) Layer 6 Chromatic Lantern grant
  let gLan3 := addForests (msSetSpeed (addPermanent msMain msStaticLanternCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1
  let lanF := (namedPermanent gLan3 "Forest").id
  let lanOff := !gLan3.landHasLanternGrant (gLan3.object! lanF)
  let gLan4 := msSetSpeed gLan3 ⟨0⟩ 4
  let lanOn := gLan4.landHasLanternGrant (gLan4.object! lanF) &&
    (gLan4.manaAbilitiesOf (gLan4.object! lanF)).contains (.colored .blue)
  -- (d) Cost reduction
  let redSpell := fromOracle ["Arcane Spark", "{1}{R}", "Instant", "You gain 1 life."]
  let gC3 := addToHand (withRedMana (msSetSpeed (addPermanent msMain msStaticCostCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1) redSpell ⟨0⟩
  let cSpId := (handCardNamed gC3 ⟨0⟩ "Arcane Spark").id
  let costOff := !gC3.canPaySpellCostFromSources ⟨0⟩ (gC3.object! cSpId)
    (gC3.playManaCost (gC3.object! cSpId) (gC3.object! cSpId).printed)
  let gC4 := msSetSpeed gC3 ⟨0⟩ 4
  let costOn := gC4.canPaySpellCostFromSources ⟨0⟩ (gC4.object! cSpId)
    (gC4.playManaCost (gC4.object! cSpId) (gC4.object! cSpId).printed)
  -- (e) Draw replacement (Vnwxt style: `Max speed — If you would draw a card, draw two cards instead.`)
  let gD3 := msSetSpeed (addPermanent msMain msStaticDrawReplCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let gD3Draw := Idle.settle (gD3.draw ⟨0⟩) 10
  let drawReplOff := (gD3Draw.player ⟨0⟩).hand.size == 1
  let gD4 := msSetSpeed gD3 ⟨0⟩ 4
  let gD4Draw := Idle.settle (gD4.draw ⟨0⟩) 10
  let drawReplOn := (gD4Draw.player ⟨0⟩).hand.size == 2
  -- (f) Player hexproof & opponent `cantHaveKeywords`
  let gP3 := msSetSpeed (addPermanent msMain msStaticPlayerHexproofCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let pHexOff := !gP3.playerHasHexproof ⟨0⟩
  let pHexOn := (msSetSpeed gP3 ⟨0⟩ 4).playerHasHexproof ⟨0⟩
  let hexBear := fromOracle ["Slippery Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let gH3 := msSetSpeed (addPermanent (addPermanent msMain msStaticCantHaveHexproofCard ⟨0⟩ ⟨0⟩) hexBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 3
  let hBear := (namedPermanent gH3 "Slippery Bear").id
  let cantHaveOff := gH3.hasHexproof (gH3.object! hBear)
  let cantHaveOn := !(msSetSpeed gH3 ⟨0⟩ 4).hasHexproof ((msSetSpeed gH3 ⟨0⟩ 4).object! hBear)
  lordOff && lordOn && tsaganOff && tsaganOn && lanOff && lanOn &&
    costOff && costOn && drawReplOff && drawReplOn &&
    pHexOff && pHexOn && cantHaveOff && cantHaveOn

/-! ### 6. CR 702.178b: Non-Battlefield Zones (Negative Guards & Positive Zone-Stated Grants) -/

-- (a) Negative CR 702.178b guards: battlefield-only abilities granted by `Max speed —` do NOT
-- exist on objects in the hand, graveyard, or exile even while their owner has speed 4.
#guard
  let g4 := msSetSpeed msMain ⟨0⟩ 4
  let g4 := addToHand g4 msKeywordCard ⟨0⟩
  let g4 := addToGraveyard g4 msKeywordCard ⟨0⟩
  let g4 := addToGraveyard g4 msActivatedDrawCard ⟨0⟩
  let g4 := addToGraveyard g4 msTriggeredCastCard ⟨0⟩
  let g4 := addPermanent (addToGraveyard g4 msStaticLordCard ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let (g4, exKwId) := g4.move (handCardNamed g4 ⟨0⟩ "Sky Racer").id .exile none
  let gyKw := (g4.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Sky Racer")).get!
  let gyAct := (g4.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Tome Racer")).get!
  let gyTrig := (g4.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Echo Racer")).get!
  let gyLord := (g4.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Banner Racer")).get!
  let bfBear := namedPermanent g4 "Grizzly Bears"
  !g4.hasFlying (g4.object! exKwId) &&
    !g4.hasFlying gyKw &&
    !g4.hasLifelink gyKw &&
    (g4.activatedAbilitiesOf gyAct).isEmpty &&
    (g4.triggeredAbilities gyTrig).isEmpty &&
    (g4.staticAbilities gyLord).size == 1 &&
    g4.power bfBear == 2

-- (b) CR 702.178b graveyard & hand activated abilities (Surveyor cycle & discard-from-hand)
#guard
  -- Surveyor cycle: `Max speed — {3}, Exile this card from your graveyard: Draw a card.`
  let g0 := withWhiteMana (addToHand (addToGraveyard msMain msGyActivatedCard ⟨0⟩) msGyActivatedCard ⟨0⟩) ⟨0⟩ 3
  let gyId := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Goblin Surveyor Test")).get!.id
  let handId := (handCardNamed g0 ⟨0⟩ "Goblin Surveyor Test").id
  let g3 := msSetSpeed g0 ⟨0⟩ 3
  let gyOffAt3 := (g3.activatedAbilitiesOf (g3.object! gyId)).isEmpty && !(g3.activateAbility ⟨0⟩ gyId 0).isOk
  let g4 := msSetSpeed g3 ⟨0⟩ 4
  -- In hand at speed 4, graveyard-only ability is NOT granted (CR 702.178b)!
  let handNoGyAb := (g4.activatedAbilitiesOf (g4.object! handId)).isEmpty
  let gyHasAbAt4 := (g4.activatedAbilitiesOf (g4.object! gyId)).size == 1
  let hBefore := (g4.player ⟨0⟩).hand.size
  let gGyRes := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.activate gyId 0)) ⟨0⟩ .pay) 20
  let gyActivatedOk := (gGyRes.player ⟨0⟩).hand.size == hBefore + 1 &&
    gGyRes.objects.any (fun o => o.zone == .exile && o.name == "Goblin Surveyor Test")
  -- Hand activated ability: `Max speed — {1}, Discard this card: Draw a card.`
  let gH0 := withWhiteMana (addToGraveyard (addToHand msMain msHandActivatedCard ⟨0⟩) msHandActivatedCard ⟨0⟩) ⟨0⟩ 1
  let hActId := (handCardNamed gH0 ⟨0⟩ "Hand Spark Racer").id
  let gActId := (gH0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Hand Spark Racer")).get!.id
  let gH3 := msSetSpeed gH0 ⟨0⟩ 3
  let handOffAt3 := (gH3.activatedAbilitiesOf (gH3.object! hActId)).isEmpty
  let gH4 := msSetSpeed gH3 ⟨0⟩ 4
  let gyNoHandAb := (gH4.activatedAbilitiesOf (gH4.object! gActId)).isEmpty
  let gHRes := Idle.settle (mustApply (mustApply gH4 ⟨0⟩ (.activate hActId 0)) ⟨0⟩ .pay) 20
  let handActivatedOk := (gH4.activatedAbilitiesOf (gH4.object! hActId)).size == 1 &&
    (gHRes.player ⟨0⟩).hand.size == 1 &&
    (gHRes.objects.filter (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Hand Spark Racer")).size == 2
  gyOffAt3 && handNoGyAb && gyHasAbAt4 && gyActivatedOk &&
    handOffAt3 && gyNoHandAb && handActivatedOk

-- (c) CR 702.178b self-graveyard & self-exile cast permissions (Lightwheel Enhancements & Eternal Racer),
-- plus CR 406.3a face-down exile guard.
#guard
  let g0 := withWhiteMana (addPermanent (addToGraveyard msMain msGyCastCard ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let gyId := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Lightwheel Test")).get!.id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g3 := msSetSpeed g0 ⟨0⟩ 3
  let gyCastOffAt3 := !g3.mayPlayFromGraveyard ⟨0⟩ (g3.object! gyId) && !(g3.castSpell ⟨0⟩ gyId).isOk
  let g4 := msSetSpeed g3 ⟨0⟩ 4
  let gyCastOnAt4 := g4.mayPlayFromGraveyard ⟨0⟩ (g4.object! gyId)
  let gCastRes := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast gyId)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 20
  let gyCastResolved := onBattlefield gCastRes "Lightwheel Test" &&
    gCastRes.power (gCastRes.object! bearId) == 3 &&
    gCastRes.hasVigilance (gCastRes.object! bearId)
  -- Self-exile cast permission + face-down exile guard (CR 406.3a)
  let gE0 := withRedMana (addToHand msMain msExileCastCard ⟨0⟩) ⟨0⟩ 2
  let hEId := (handCardNamed gE0 ⟨0⟩ "Eternal Racer").id
  let (gEUp, exUpId) := gE0.move hEId .exile none
  let gEUp3 := msSetSpeed gEUp ⟨0⟩ 3
  let exOffAt3 := !gEUp3.mayPlayFromExile ⟨0⟩ (gEUp3.object! exUpId)
  let gEUp4 := msSetSpeed gEUp3 ⟨0⟩ 4
  let exOnAt4 := gEUp4.mayPlayFromExile ⟨0⟩ (gEUp4.object! exUpId)
  let gECast := Idle.settle (mustApply (mustApply gEUp4 ⟨0⟩ (.cast exUpId)) ⟨0⟩ .pay) 20
  let exCastResolved := onBattlefield gECast "Eternal Racer"
  let (gEFd0, exFdId) := gE0.move hEId .exile none (faceDown? := some true)
  let gEFd4 := msSetSpeed gEFd0 ⟨0⟩ 4
  let faceDownExileBlocked := !gEFd4.mayPlayFromExile ⟨0⟩ (gEFd4.object! exFdId)
  gyCastOffAt3 && gyCastOnAt4 && gyCastResolved &&
    exOffAt3 && exOnAt4 && exCastResolved && faceDownExileBlocked

-- (d) CR 702.178b spell cost reduction, spell uncounterability, and non-battlefield keywords
-- (Flash, Cycling, Unearth, Flashback)
#guard
  -- Spell cost reduction (`{1}{R}` -> `{R}` at speed 4)
  let gC0 := withRedMana (addToHand msMain msSpellCostReductionCard ⟨0⟩) ⟨0⟩ 1
  let cId := (handCardNamed gC0 ⟨0⟩ "Boost Bolt").id
  let gC3 := msSetSpeed gC0 ⟨0⟩ 3
  let spellCostOff := !gC3.canPaySpellCostFromSources ⟨0⟩ (gC3.object! cId)
    (gC3.playManaCost (gC3.object! cId) (gC3.object! cId).printed)
  let gC4 := msSetSpeed gC3 ⟨0⟩ 4
  let spellCostOn := gC4.canPaySpellCostFromSources ⟨0⟩ (gC4.object! cId)
    (gC4.playManaCost (gC4.object! cId) (gC4.object! cId).printed)
  let gCRes := Idle.settle (mustApply (mustApply gC4 ⟨0⟩ (.cast cId)) ⟨0⟩ .pay) 20
  let spellCostWorked := (gCRes.player ⟨0⟩).life == 22
  -- Spell uncounterability (`Max speed — This spell can't be countered.`)
  let counterSpell := fromOracle ["Cancel Test", "{U}", "Instant", "Counter target spell."]
  let gU0 := withBlueMana (withRedMana (addToHand (addToHand msMain msSpellUncounterableCard ⟨0⟩) counterSpell ⟨1⟩) ⟨0⟩ 1) ⟨1⟩ 1
  let uId := (handCardNamed gU0 ⟨0⟩ "Unstoppable Sprint").id
  let ctrId := (handCardNamed gU0 ⟨1⟩ "Cancel Test").id
  let gU3 := msSetSpeed gU0 ⟨0⟩ 3
  let gU3Stack := mustApply (mustApply (mustApply gU3 ⟨0⟩ (.cast uId)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let u3StackId := (gU3Stack.stack.back?).get!.objectId
  let gU3Ctr := Idle.settle (mustApply (mustApply (mustApply gU3Stack ⟨1⟩ (.cast ctrId)) ⟨1⟩ (.target (.card u3StackId))) ⟨1⟩ .pay) 20
  let counteredAt3 := (gU3Ctr.player ⟨0⟩).life == 20
  let gU4 := msSetSpeed gU0 ⟨0⟩ 4
  let gU4Stack := mustApply (mustApply (mustApply gU4 ⟨0⟩ (.cast uId)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let u4StackId := (gU4Stack.stack.back?).get!.objectId
  let gU4Ctr := Idle.settle (mustApply (mustApply (mustApply gU4Stack ⟨1⟩ (.cast ctrId)) ⟨1⟩ (.target (.card u4StackId))) ⟨1⟩ .pay) 20
  let uncounterableAt4 := (gU4Ctr.player ⟨0⟩).life == 23
  -- Flash during opponent's main phase
  let gOppTurn := msNextMainOf msMain ⟨1⟩
  let gOppPass := mustApply gOppTurn ⟨1⟩ .pass
  let gF0 := withGreenMana (addToHand gOppPass msFlashCard ⟨0⟩) ⟨0⟩ 2
  let fId := (handCardNamed gF0 ⟨0⟩ "Quick Racer").id
  let gF3 := msSetSpeed gF0 ⟨0⟩ 3
  let flashOff := !(gF3.castSpell ⟨0⟩ fId).isOk
  let gF4 := msSetSpeed gF3 ⟨0⟩ 4
  let gFRes := Idle.settle (mustApply (mustApply gF4 ⟨0⟩ (.cast fId)) ⟨0⟩ .pay) 20
  let flashOn := onBattlefield gFRes "Quick Racer"
  -- Cycling from hand (absent at speed 3 and absent in graveyard at speed 4)
  let gCy0 := withBlueMana (addToGraveyard (addToHand msMain msCyclingCard ⟨0⟩) msCyclingCard ⟨0⟩) ⟨0⟩ 2
  let cyHId := (handCardNamed gCy0 ⟨0⟩ "Drift Racer").id
  let cyGId := (gCy0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Drift Racer")).get!.id
  let gCy3 := msSetSpeed gCy0 ⟨0⟩ 3
  let cyOffAt3 := (gCy3.activatedAbilitiesOf (gCy3.object! cyHId)).isEmpty
  let gCy4 := msSetSpeed gCy3 ⟨0⟩ 4
  let cyAbsentInGy := (gCy4.activatedAbilitiesOf (gCy4.object! cyGId)).isEmpty
  let gCyRes := Idle.settle (mustApply (mustApply gCy4 ⟨0⟩ (.activate cyHId 0)) ⟨0⟩ .pay) 20
  let cyOnAt4 := (gCy4.activatedAbilitiesOf (gCy4.object! cyHId)).size == 1 && (gCyRes.player ⟨0⟩).hand.size == 1
  -- Unearth from graveyard
  let gUn0 := withBlackMana (addToGraveyard msMain msUnearthCard ⟨0⟩) ⟨0⟩ 1
  let unId := (gUn0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Scrap Racer")).get!.id
  let gUn3 := msSetSpeed gUn0 ⟨0⟩ 3
  let unOffAt3 := (gUn3.activatedAbilitiesOf (gUn3.object! unId)).isEmpty
  let gUn4 := msSetSpeed gUn3 ⟨0⟩ 4
  let gUnRes := Idle.settle (mustApply (mustApply gUn4 ⟨0⟩ (.activate unId 0)) ⟨0⟩ .pay) 20
  let unOnAt4 := onBattlefield gUnRes "Scrap Racer" && gUnRes.hasHaste (namedPermanent gUnRes "Scrap Racer")
  -- Flashback from graveyard
  let gFb0 := withRedMana (addToGraveyard msMain msFlashbackCard ⟨0⟩) ⟨0⟩ 1
  let fbId := (gFb0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Replay Spark")).get!.id
  let gFb3 := msSetSpeed gFb0 ⟨0⟩ 3
  let fbOffAt3 := !gFb3.mayPlayFromGraveyard ⟨0⟩ (gFb3.object! fbId)
  let gFb4 := msSetSpeed gFb3 ⟨0⟩ 4
  let gFbRes := Idle.settle (mustApply (mustApply gFb4 ⟨0⟩ (.cast fbId)) ⟨0⟩ .pay) 20
  let fbOnAt4 := (gFbRes.player ⟨0⟩).life == 22 &&
    gFbRes.objects.any (fun o => o.zone == .exile && o.name == "Replay Spark")
  spellCostOff && spellCostOn && spellCostWorked &&
    counteredAt3 && uncounterableAt4 &&
    flashOff && flashOn &&
    cyOffAt3 && cyAbsentInGy && cyOnAt4 &&
    unOffAt3 && unOnAt4 &&
    fbOffAt3 && fbOnAt4

-- (e) CR 702.178b non-battlefield triggers (cast trigger on stack, graveyard upkeep trigger,
-- hand cycle trigger) and graveyard-active continuous static (Anger-style haste grant)
#guard
  -- Stack cast trigger (`Max speed — When you cast this spell, draw a card.`)
  let gSt0 := withRedMana (addToHand msMain msCastTriggerSpellCard ⟨0⟩) ⟨0⟩ 2
  let stId := (handCardNamed gSt0 ⟨0⟩ "Overdrive Pulse").id
  let gSt3 := Idle.settle (mustApply (mustApply (msSetSpeed gSt0 ⟨0⟩ 3) ⟨0⟩ (.cast stId)) ⟨0⟩ .pay) 20
  let stackTrigOff := (gSt3.player ⟨0⟩).hand.isEmpty
  let gSt4 := Idle.settle (mustApply (mustApply (msSetSpeed gSt0 ⟨0⟩ 4) ⟨0⟩ (.cast stId)) ⟨0⟩ .pay) 20
  let stackTrigOn := (gSt4.player ⟨0⟩).hand.size == 1
  -- Graveyard upkeep trigger (`Max speed — At the beginning of your upkeep, if this card is in your graveyard, ...`)
  let gUp0 := addToGraveyard msMain msGyUpkeepTriggerCard ⟨0⟩
  let gUp3 := msNextMainOf (msSetSpeed gUp0 ⟨0⟩ 3) ⟨0⟩
  let gyUpkeepOff := !gUp3.objects.any (fun o => o.zone == .hand ⟨0⟩ && o.name == "Revenant Racer") &&
    gUp3.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Revenant Racer")
  let gUp4 := msNextMainOf (msSetSpeed gUp0 ⟨0⟩ 4) ⟨0⟩
  let gyUpkeepOn := gUp4.objects.any (fun o => o.zone == .hand ⟨0⟩ && o.name == "Revenant Racer")
  -- Cycle trigger from hand (`Cycling {1}` + `Max speed — When you cycle this card, draw a card.`)
  let gCt0 := withBlueMana (addToHand msMain msCycleTriggerCard ⟨0⟩) ⟨0⟩ 1
  let ctId := (handCardNamed gCt0 ⟨0⟩ "Slipstream Racer").id
  let gCt3 := Idle.settle (mustApply (mustApply (msSetSpeed gCt0 ⟨0⟩ 3) ⟨0⟩ (.activate ctId 0)) ⟨0⟩ .pay) 20
  let cycleTrigOff := (gCt3.player ⟨0⟩).hand.size == 1
  let gCt4 := Idle.settle (mustApply (mustApply (msSetSpeed gCt0 ⟨0⟩ 4) ⟨0⟩ (.activate ctId 0)) ⟨0⟩ .pay) 20
  let cycleTrigOn := (gCt4.player ⟨0⟩).hand.size == 2
  -- Graveyard-active continuous static (`Max speed — As long as this card is in your graveyard, creatures you control have haste.`)
  let gGh0 := addPermanent (addToGraveyard msMain msGyHasteCard ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let ghBear := (namedPermanent gGh0 "Grizzly Bears").id
  let gyHasteOff := !(msSetSpeed gGh0 ⟨0⟩ 3).hasHaste ((msSetSpeed gGh0 ⟨0⟩ 3).object! ghBear)
  let gyHasteOn := (msSetSpeed gGh0 ⟨0⟩ 4).hasHaste ((msSetSpeed gGh0 ⟨0⟩ 4).object! ghBear)
  stackTrigOff && stackTrigOn && gyUpkeepOff && gyUpkeepOn &&
    cycleTrigOff && cycleTrigOn && gyHasteOff && gyHasteOn

/-! ### 7. Control Change, Phasing, Layer 6 Ability Loss, Timestamps, Copies & Quoted Equipment Grants -/

#guard
  -- (a) Control change: `"your speed"` follows the current controller (CR 702.178a / 109.5)
  let g0 := msSetSpeed (addPermanent msMain msActivatedManaCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let mid := (namedPermanent g0 "Raceway Spire").id
  let p0HasMana := (g0.manaAbilityDefs (g0.object! mid)).size == 1
  let gStolen := g0.createEffect (.layered (.objects #[mid]) (.control ⟨1⟩) .indefinite)
  let p1NoSpeedNoMana := (gStolen.manaAbilityDefs (gStolen.object! mid)).isEmpty
  let gP1Speed4 := msSetSpeed gStolen ⟨1⟩ 4
  let p1Speed4HasMana := (gP1Speed4.manaAbilityDefs (gP1Speed4.object! mid)).size == 1
  -- (b) Phasing pauses Max speed static and resumes on phase-in
  let gPh0 := msSetSpeed (addPermanent (addPermanent msMain msStaticLordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let phId := (namedPermanent gPh0 "Banner Racer").id
  let phBear := (namedPermanent gPh0 "Grizzly Bears").id
  let gPhOut := gPh0.phaseOut (gPh0.object! phId)
  let phasedOutOk := (gPhOut.object! phId).status.phasedOut && gPhOut.power (gPhOut.object! phBear) == 2
  let gPhIn := msNextMainOf gPhOut ⟨0⟩
  let phasedInOk := !(gPhIn.object! phId).status.phasedOut && gPhIn.power (gPhIn.object! phBear) == 3
  -- (c) Layer 6 `loseAllAbilities` strips Max speed static and its granted ability until EOT
  let gLost := g0.createEffect (.layered (.objects #[mid]) (.abilities {} .all) .untilEndOfTurn)
  let lostOk := (gLost.manaAbilityDefs (gLost.object! mid)).isEmpty
  let gRec := msNextMainOf gLost ⟨0⟩
  let recOk := (gRec.manaAbilityDefs (gRec.object! mid)).size == 1
  -- (d) CR 613.7a timestamps: entry timestamp of Max speed permanent (NOT when speed reached 4)
  -- determines Layer 6 ordering relative to `"Creatures lose all abilities."`
  let blanket := fromOracle ["Humility Blanket", "{1}{U}", "Enchantment", "Creatures lose all abilities."]
  let gTsA := msSetSpeed (addPermanent (addPermanent (addPermanent msMain msStaticPeerFlyCard ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) blanket ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let tsBeforeBlanketNoFly := !gTsA.hasFlying (namedPermanent gTsA "Grizzly Bears")
  let gTsB := msSetSpeed (addPermanent (addPermanent (addPermanent msMain blanket ⟨1⟩ ⟨1⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) msStaticPeerFlyCard ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let tsAfterBlanketHasFly := gTsB.hasFlying (namedPermanent gTsB "Grizzly Bears")
  -- (e) Copy effects copy the Max speed static ability and check the copy's controller's speed
  let gCp0 := addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let oppBearId := (namedPermanent gCp0 "Grizzly Bears").id
  let gCp1 := gCp0.createEffect (.copy oppBearId msKeywordCard)
  let copyChecksOwnControllerSpeed := !gCp1.hasFlying (gCp1.object! oppBearId) &&
    (msSetSpeed gCp1 ⟨1⟩ 4).hasFlying ((msSetSpeed gCp1 ⟨1⟩ 4).object! oppBearId)
  -- (f) Quoted `Max speed —` on Equipment (flying, `cantHaveKeywords`, and linked mana-spent trigger)
  let gQ0 := withWhiteMana (addPermanent (addPermanent msMain msQuotedGrantEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let qEqId := (namedPermanent gQ0 "Speed Harness").id
  let qBearId := (namedPermanent gQ0 "Grizzly Bears").id
  let gQEq := Idle.settle (mustApply (mustApply (mustApply gQ0 ⟨0⟩ (.activate qEqId 0)) ⟨0⟩ (.target (.permanent qBearId))) ⟨0⟩ .pay) 20
  let quotedOff := !gQEq.hasFlying (gQEq.object! qBearId)
  let quotedOn := (msSetSpeed gQEq ⟨0⟩ 4).hasFlying ((msSetSpeed gQEq ⟨0⟩ 4).object! qBearId)
  let hexBear := fromOracle ["Hex Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let gQC0 := withWhiteMana (addPermanent (addPermanent (addPermanent msMain msQuotedCantHaveEquipCard ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hexBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 2
  let qcEqId := (namedPermanent gQC0 "Beacon Speed Harness").id
  let qcBearId := (namedPermanent gQC0 "Grizzly Bears").id
  let qcHexId := (namedPermanent gQC0 "Hex Bear").id
  let gQCEq := Idle.settle (mustApply (mustApply (mustApply gQC0 ⟨0⟩ (.activate qcEqId 0)) ⟨0⟩ (.target (.permanent qcBearId))) ⟨0⟩ .pay) 20
  let quotedCantHaveOff := gQCEq.hasHexproof (gQCEq.object! qcHexId)
  let quotedCantHaveOn := !(msSetSpeed gQCEq ⟨0⟩ 4).hasHexproof ((msSetSpeed gQCEq ⟨0⟩ 4).object! qcHexId)
  let sproutSpell := fromOracle ["Sprout Pulse", "{G}", "Sorcery", "You gain 1 life."]
  let gQM0 := msNextMainOf (addPermanent (addPermanent msMain msQuotedManaSpentEquipCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gQM0 := withWhiteMana (emptyHand gQM0 ⟨0⟩) ⟨0⟩ 1
  let qmEqId := (namedPermanent gQM0 "Wellspring Speed Harness").id
  let qmBearId := (namedPermanent gQM0 "Grizzly Bears").id
  let gQMEq := Idle.settle (mustApply (mustApply (mustApply gQM0 ⟨0⟩ (.activate qmEqId 0)) ⟨0⟩ (.target (.permanent qmBearId))) ⟨0⟩ .pay) 20
  let quotedManaOff := (gQMEq.manaAbilityDefs (gQMEq.object! qmBearId)).isEmpty &&
    (gQMEq.triggeredAbilities (gQMEq.object! qmBearId)).isEmpty
  let gQM4 := addToHand (msSetSpeed gQMEq ⟨0⟩ 4) sproutSpell ⟨0⟩
  let sproutId := (handCardNamed gQM4 ⟨0⟩ "Sprout Pulse").id
  let gQMTapped := mustApply gQM4 ⟨0⟩ (.activateManaAbility qmBearId 0 #[.colored .green])
  let gQMCast := Idle.settle (mustApply (mustApply gQMTapped ⟨0⟩ (.cast sproutId)) ⟨0⟩ .pay) 40
  let quotedManaOn := (gQM4.manaAbilityDefs (gQM4.object! qmBearId)).size == 1 &&
    (gQM4.triggeredAbilities (gQM4.object! qmBearId)).size == 1 &&
    (gQMCast.player ⟨0⟩).hand.size == 1
  p0HasMana && p1NoSpeedNoMana && p1Speed4HasMana &&
    phasedOutOk && phasedInOk && lostOk && recOk &&
    tsBeforeBlanketNoFly && tsAfterBlanketHasFly &&
    copyChecksOwnControllerSpeed &&
    quotedOff && quotedOn && quotedCantHaveOff && quotedCantHaveOn &&
    quotedManaOff && quotedManaOn

/-! ### 8. Additional Non-Battlefield & Emblem Edge Cases (Suspend, Shuffle Replacement, Dual Cycle Triggers, Command-Zone Emblems) -/

private def msSuspendCard : CardDef :=
  fromOracle [
    "Delayed Drift", "{3}{U}", "Sorcery",
    "Draw two cards.",
    "Max speed — Suspend 2—{U}"
  ]

private def msShuffleReplCard : CardDef :=
  fromOracle [
    "Looping Racer", "{2}{U}", "Sorcery",
    "Draw a card.",
    "Max speed — If Looping Racer would be put into a graveyard from anywhere, reveal it and shuffle it into its owner's library instead."
  ]

private def msDualCycleTriggerCard : CardDef :=
  fromOracle [
    "Turbo Cyclist", "{2}{U}", "Creature — Human Pilot", "2/2",
    "Cycling {1}",
    "When you cycle Turbo Cyclist, you gain 2 life.",
    "Max speed — When you cycle Turbo Cyclist, draw a card."
  ]

private def msEmblemCard : CardDef :=
  { fromOracle [
      "Max Speed Emblem", "", "Artifact",
      "Max speed — Creatures you control get +1/+1.",
      "Max speed — Creatures you control have flying."
    ] with types := #[] }

private def msEmblemSpellCard : CardDef :=
  fromOracle [
    "Rallying Emblem", "{1}{W}", "Sorcery",
    "You get an emblem with \"Max speed — Creatures you control have vigilance.\""
  ]

#guard
  -- (a) Suspend from hand via `Max speed — Suspend 2—{U}`
  let gSu0 := withBlueMana (addToHand msMain msSuspendCard ⟨0⟩) ⟨0⟩ 1
  let suId := (handCardNamed gSu0 ⟨0⟩ "Delayed Drift").id
  let suspOff := !((msSetSpeed gSu0 ⟨0⟩ 3).suspendCard ⟨0⟩ suId).isOk
  let gSu4 := mustApply (msSetSpeed gSu0 ⟨0⟩ 4) ⟨0⟩ (.suspend suId)
  let suspOn := gSu4.objects.any (fun o => o.zone == .exile && o.name == "Delayed Drift" && o.status.time == 2)
  -- (b) Shuffle-into-library replacement from non-battlefield zone (cast from hand -> resolves from stack)
  let gSh0 := withBlueMana (addToHand msMain msShuffleReplCard ⟨0⟩) ⟨0⟩ 3
  let shId := (handCardNamed gSh0 ⟨0⟩ "Looping Racer").id
  let gSh3 := Idle.settle (mustApply (mustApply (msSetSpeed gSh0 ⟨0⟩ 3) ⟨0⟩ (.cast shId)) ⟨0⟩ .pay) 20
  let shOffAt3 := gSh3.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Looping Racer")
  let gSh4 := Idle.settle (mustApply (mustApply (msSetSpeed gSh0 ⟨0⟩ 4) ⟨0⟩ (.cast shId)) ⟨0⟩ .pay) 20
  let shOnAt4 := !gSh4.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Looping Racer") &&
    gSh4.objects.any (fun o => o.zone == .library ⟨0⟩ && o.name == "Looping Racer")
  -- (c) Dual printed + `Max speed —` cycle trigger: speed 3 fires printed only; speed 4 fires both
  let gDc0 := withBlueMana (addToHand msMain msDualCycleTriggerCard ⟨0⟩) ⟨0⟩ 1
  let dcId := (handCardNamed gDc0 ⟨0⟩ "Turbo Cyclist").id
  let gDc3 := Idle.settle (mustApply (mustApply (msSetSpeed gDc0 ⟨0⟩ 3) ⟨0⟩ (.activate dcId 0)) ⟨0⟩ .pay) 20
  let dcAt3 := (gDc3.player ⟨0⟩).life == 22 && (gDc3.player ⟨0⟩).hand.size == 1
  let gDc4 := Idle.settle (mustApply (mustApply (msSetSpeed gDc0 ⟨0⟩ 4) ⟨0⟩ (.activate dcId 0)) ⟨0⟩ .pay) 20
  let dcAt4 := (gDc4.player ⟨0⟩).life == 22 && (gDc4.player ⟨0⟩).hand.size == 2
  -- (d) Command-zone emblem with `Max speed —` static abilities (CR 114.4 + CR 702.178)
  let (gEm0, _) := (addPermanent msMain grizzlyBears ⟨0⟩ ⟨0⟩).allocObject msEmblemCard ⟨0⟩ .command (some ⟨0⟩)
  let emBearId := (namedPermanent gEm0 "Grizzly Bears").id
  let gEm3 := msSetSpeed gEm0 ⟨0⟩ 3
  let emOff := gEm3.power (gEm3.object! emBearId) == 2 && !gEm3.hasFlying (gEm3.object! emBearId)
  let gEm4 := msSetSpeed gEm0 ⟨0⟩ 4
  let emOn := gEm4.power (gEm4.object! emBearId) == 3 && gEm4.hasFlying (gEm4.object! emBearId)
  -- (e) Emblem created by resolving `"You get an emblem with \"Max speed — ...\""`
  let gES0 := withWhiteMana (addToHand (addPermanent msMain grizzlyBears ⟨0⟩ ⟨0⟩) msEmblemSpellCard ⟨0⟩) ⟨0⟩ 2
  let esBearId := (namedPermanent gES0 "Grizzly Bears").id
  let esId := (handCardNamed gES0 ⟨0⟩ "Rallying Emblem").id
  let gESRes := Idle.settle (mustApply (mustApply gES0 ⟨0⟩ (.cast esId)) ⟨0⟩ .pay) 20
  let esOff := !(msSetSpeed gESRes ⟨0⟩ 3).hasVigilance ((msSetSpeed gESRes ⟨0⟩ 3).object! esBearId)
  let esOn := (msSetSpeed gESRes ⟨0⟩ 4).hasVigilance ((msSetSpeed gESRes ⟨0⟩ 4).object! esBearId)
  -- (f) CR 704.5aa: graveyard-active continuous static granting Start your engines! still sets speed 1 on SBA check
  let gySyeCard : CardDef :=
    { name := "Graveyard Ignition"
      types := #[.creature]
      power := some (.fixed 2)
      toughness := some (.fixed 2)
      staticAbilities := #[
        .continuous
          (some (.exists (.inZones { zones := #[.graveyard], owner := .ofPlayer .you } (.sameAs .this))))
          { zones := { zones := #[.battlefield], owner := .any }, pred := .all #[.hasType .creature, .controlledBy .you] }
          (.grantKeywords #[.startYourEngines])
      ] }
  let gGySye0 := addPermanent (addToGraveyard msMain gySyeCard ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gGySye1 := gGySye0.checkSBA
  let gySyeOk := (gGySye0.player ⟨0⟩).speed.isNone &&
    (gGySye1.player ⟨0⟩).speed == some 1 &&
    gGySye1.events.any (fun e =>
      match e.change with
      | .rules (.player (.speedSet p 1)) => p == ⟨0⟩
      | _ => false)
  suspOff && suspOn && shOffAt3 && shOnAt4 && dcAt3 && dcAt4 && emOff && emOn && esOff && esOn && gySyeOk

end Mtg.Engine.Tests.MaxSpeed
end

/-! ## Consolidated from `Detain.lean` -/

section
/-!
# Detain (CR 701.35)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of **CR 701.35** (sole subrule **CR 701.35a**) and all
official Gatherer rulings:
- Parser, AST (`PermanentOp.detain`), `HasTextChange` functoriality (CR 612.2 / 613.1c),
  reminder-text stripping, negative parse guards, explicit CR 701.35a wording equivalence,
  and `renderFullOracle` structural `BEq CardDef` round-trips across all 12 verbatim
  official Gatherer Detain fixtures (*Archon of the Triumvirate*, *Azorius Arrester*,
  *Azorius Justiciar*, *Inaction Injunction*, *Isperia's Skywatch*,
  *Lavinia of the Tenth*, *Lyev Decree*, *Lyev Skyknight*, *Martial Law*,
  *New Prahv Guildmage*, *Soulsworn Spirit*, and *Tax Collector*)
- Core CR 701.35a restrictions & official Gatherer rulings:
  - Can't attack (overrides Haste, Vigilance, `"can attack as though it didn't have defender"`,
    Goad CR 701.15, and `"attacks each combat if able"` per CR 101.2 / 508.1d)
  - Can't block (overrides Flying, Reach, `"blocks this turn if able"`, and
    `"must be blocked if able"` per CR 101.2 / 509.1c)
  - Activated abilities can't be activated by ANY player — regular activated abilities,
    mana abilities (creature mana dork, artifact mana rock, and basic land intrinsic
    `{T}: Add {G}` via both direct activation and `ManaSolver` auto-tap), planeswalker
    loyalty abilities (CR 606.2), keyword activated abilities (Equip CR 702.6,
    Crew CR 702.122, Outlast CR 702.107, Saddle CR 702.171), and `"Any player may activate"`
    abilities
  - Unaffected behaviors on a detained permanent: static abilities still apply, triggered
    abilities still trigger (including triggered mana abilities), tapping as a cost of
    ANOTHER spell/ability still works (Convoke), CR 116.2b Morph turn-face-up
    special action still works (and the face-up permanent remains detained!), and an
    activated ability already on the stack when its source is detained resolves unaffected
    (CR 113.7a)
- Verbatim card scenarios & combat/timing edge cases:
  - *Archon of the Triumvirate* attack trigger detaining up to two nonland permanents
    before Declare Blockers (0, 1, or 2 targets; detained creatures can't block Archon)
  - Detaining a creature already attacking or already blocking (instant-speed
    *New Prahv Guildmage* / Flash *Azorius Arrester*) does NOT remove it from combat
  - *Inaction Injunction* fizzling on illegal target (CR 608.2b: no card drawn) vs.
    *Lyev Decree* / *Azorius Justiciar* partial resolution and 0-target resolution
  - *Martial Law* upkeep trigger lasting until controller's next turn
  - *Tax Collector* modal ETB (`Tax` increasing opponents' spell costs by `{1}` until your
    next turn vs. `Arrest` detaining target creature)
  - *Lyev Skyknight* detaining a noncreature permanent (Artifact) that later becomes a
    creature still cannot attack or block
  - *Lavinia of the Tenth* non-targeting CR 115.10a (detains Hexproof, Shroud, and
    Protection-from-white/blue permanents with MV ≤ 4; skips lands and MV ≥ 5; detains
    0-MV tokens while skipping high-MV token copies; per-permanent CR 701.35a lock-in
    unaffected by post-resolution control changes in either direction)
- Duration & expiry (CR 701.35a / 500.7 / 514.2 / 611.2a / 614.10a / 800.4m):
  - Persists past cleanup (CR 514.2) and through opponent's entire turn; expires at start
    of detaining controller's next turn (whether cast on your turn or opponent's turn)
  - Extra turns (CR 500.7: controller's extra turn ends Detain; opponent's extra turn
    does not), skipped next turn (CR 614.10a: Detain persists until the turn that actually
    begins), and overlapping multi-controller Detain
- Layers, zone changes, copies, Morph, DFC, Phasing, explicit wording, multiplayer, & replay:
  - CR 400.7 blink/re-entry creates a fresh non-detained object; CR 707.2 *Clone* does not
    copy Detain; Layer 6 `loseAllAbilities` (*Dress Down*) does NOT clear Detain; activated
    abilities granted AFTER being detained still can't be activated; transforming DFC
    (CR 712.15) stays detained; CR 702.26b,d phasing (phased-out permanent can't be
    detained, phase-out/in before next turn preserves Detain, controller's next turn
    expiring Detain while phased out clears it before later phase-in); explicit CR 701.35a
    wording equivalence; 3-player FFA including CR 800.4m departed-controller expiry at
    their skipped turn slot; Two-Headed Giant shared turns (CR 805.4 / 810.2) & joint
    blocking (CR 805.10 / 810.7); CR 724 controlling another player's turn; and
    `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Detain
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def detMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def detEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def detRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def detIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def detPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def detAdvanceToMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if g.activePlayer == p && g.step == .precombatMain && g.stack.isEmpty && g.pending == .none then g
      else
        let g1 :=
          if g.pending == .declareAttackers then mustApply g g.activePlayer (.declareAttackers #[])
          else if g.pending == .declareBlockers then mustApply g (g.blockersQueue[0]?.getD g.priority) (.declareBlockers #[])
          else
            let actor := (g.controllingPlayerOf? g.priority).getD g.priority
            mustApply g actor .pass
        go g1 n
  let gStart :=
    if g.activePlayer == p && g.step == .precombatMain then
      let a1 := (g.controllingPlayerOf? g.priority).getD g.priority
      let g' := mustApply g a1 .pass
      let a2 := (g'.controllingPlayerOf? g'.priority).getD g'.priority
      mustApply g' a2 .pass
    else g
  go gStart 200

private def detAdvanceToStepOf (g : Game) (p : PlayerId) (st : Step) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over then g
      else if g.activePlayer == p && g.step == st && g.stack.isEmpty then g
      else
        let g1 :=
          if g.pending == .declareAttackers then mustApply g g.activePlayer (.declareAttackers #[])
          else if g.pending == .declareBlockers then mustApply g (g.blockersQueue[0]?.getD g.priority) (.declareBlockers #[])
          else
            let actor := (g.controllingPlayerOf? g.priority).getD g.priority
            mustApply g actor .pass
        go g1 n
  go g 200

private def detCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := detPassTo g p
  let g1 := addToHand (detEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := match g2.pending with | .activateManaAbilities _ => mustApply g2 p .pay | _ => g2
  Idle.settle g3 60

private def detCastTargetPerm (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := detPassTo g p
  let g1 := addToHand (detEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := mustApply g2 p (.target (.permanent target))
  let g4 := match g3.pending with | .activateManaAbilities _ => mustApply g3 p .pay | _ => g3
  Idle.settle g4 60

private def detCastEtbTargetPerm (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := detPassTo g p
  let g1 := addToHand (detEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := match g2.pending with | .activateManaAbilities _ => mustApply g2 p .pay | _ => g2
  -- Resolve creature spell; its ETB trigger prompts for target.
  let rec settleToPrompt (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      if st.over || st.pending != .none || st.stack.isEmpty then st
      else settleToPrompt (mustApply st st.priority .pass) n
  let g4 := settleToPrompt g3 20
  let g5 :=
    match g4.pending with
    | .chooseTargets .. =>
      mustApply g4 p (.target (.permanent target))
    | _ => g4
  Idle.settle g5 60

private def detCastEtbUpToTargets (g : Game) (p : PlayerId) (card : CardDef)
    (targets : Array ObjectId) : Game :=
  let g0 := detPassTo g p
  let g1 := addToHand (detEveryColor g0 p 12) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply g1 p (.cast cid)
  let g3 := match g2.pending with | .activateManaAbilities _ => mustApply g2 p .pay | _ => g2
  let rec settleToPrompt (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      if st.over || st.pending != .none || st.stack.isEmpty then st
      else settleToPrompt (mustApply st st.priority .pass) n
  let g4 := settleToPrompt g3 20
  let g5 :=
    match g4.pending with
    | .chooseTargets .. =>
      mustApply g4 p (.targets (targets.map .permanent))
    | _ => g4
  Idle.settle g5 60

private def detCard (lines : Array String) : CardDef :=
  parseOracleCard! ("\n".intercalate lines.toList)

/-! ### Official Verbatim Gatherer Fixtures (all 12 paper MTG Detain cards) -/

private def detArchonOfTheTriumvirate : CardDef := detCard #[
  "Archon of the Triumvirate", "{5}{W}{U}",
  "Creature — Archon", "4/5",
  "Flying",
  "Whenever this creature attacks, detain up to two target nonland permanents your opponents control. (Until your next turn, those permanents can't attack or block and their activated abilities can't be activated.)"
]

private def detAzoriusArrester : CardDef := detCard #[
  "Azorius Arrester", "{1}{W}",
  "Creature — Human Soldier", "2/1",
  "When this creature enters, detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
]

private def detAzoriusJusticiar : CardDef := detCard #[
  "Azorius Justiciar", "{2}{W}{W}",
  "Creature — Human Wizard", "2/2",
  "When this creature enters, detain up to two target creatures your opponents control. (Until your next turn, those creatures can't attack or block and their activated abilities can't be activated.)"
]

private def detInactionInjunction : CardDef := detCard #[
  "Inaction Injunction", "{1}{U}",
  "Sorcery",
  "Detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)",
  "Draw a card."
]

private def detIsperiasSkywatch : CardDef := detCard #[
  "Isperia's Skywatch", "{5}{U}",
  "Creature — Vedalken Knight", "3/3",
  "Flying",
  "When this creature enters, detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
]

private def detLaviniaOfTheTenth : CardDef := detCard #[
  "Lavinia of the Tenth", "{3}{W}{U}",
  "Legendary Creature — Human Soldier", "4/4",
  "Protection from red",
  "When Lavinia enters, detain each nonland permanent your opponents control with mana value 4 or less. (Until your next turn, those permanents can't attack or block and their activated abilities can't be activated.)"
]

private def detLyevDecree : CardDef := detCard #[
  "Lyev Decree", "{1}{W}",
  "Sorcery",
  "Detain up to two target creatures your opponents control. (Until your next turn, those creatures can't attack or block and their activated abilities can't be activated.)"
]

private def detLyevSkyknight : CardDef := detCard #[
  "Lyev Skyknight", "{1}{W}{U}",
  "Creature — Human Knight", "3/1",
  "Flying",
  "When this creature enters, detain target nonland permanent an opponent controls. (Until your next turn, that permanent can't attack or block and its activated abilities can't be activated.)"
]

private def detMartialLaw : CardDef := detCard #[
  "Martial Law", "{2}{W}{W}",
  "Enchantment",
  "At the beginning of your upkeep, detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
]

private def detNewPrahvGuildmage : CardDef := detCard #[
  "New Prahv Guildmage", "{W}{U}",
  "Creature — Human Wizard", "2/2",
  "{W}{U}: Target creature gains flying until end of turn.",
  "{3}{W}{U}: Detain target nonland permanent an opponent controls. (Until your next turn, that permanent can't attack or block and its activated abilities can't be activated.)"
]

private def detSoulswornSpirit : CardDef := detCard #[
  "Soulsworn Spirit", "{3}{U}",
  "Creature — Spirit", "2/1",
  "This creature can't be blocked.",
  "When this creature enters, detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
]

private def detTaxCollector : CardDef := detCard #[
  "Tax Collector", "{1}{W}",
  "Creature — Human Advisor", "2/2",
  "When this creature enters, choose one —",
  "• Tax — Until your next turn, spells your opponents cast cost {1} more to cast.",
  "• Arrest — Detain target creature an opponent controls. (Until your next turn, that creature can't attack or block and its activated abilities can't be activated.)"
]

/-! ### Synthetic Supporting Fixtures -/

private def detInstantDetainAny : CardDef := detCard #[
  "Instant Detain Any Test", "{U}",
  "Instant",
  "Detain target permanent."
]

private def detExplicitWording : CardDef := detCard #[
  "Explicit Detain Wording Test", "{1}{U}",
  "Instant",
  "Until your next turn, target creature an opponent controls can't attack or block and its activated abilities can't be activated."
]

private def detRedGoblinDetainer : CardDef := detCard #[
  "Red Goblin Detainer Test", "{1}{U}",
  "Sorcery",
  "Detain target red Goblin an opponent controls."
]

private def detFlashArrester : CardDef := detCard #[
  "Flash Arrester Test", "{1}{W}",
  "Creature — Human Soldier", "2/1",
  "Flash",
  "When this creature enters, detain target creature an opponent controls."
]

private def detBear : CardDef := detCard #[
  "Detain Bear Test", "{1}{G}",
  "Creature — Bear", "2/2"
]

private def detHasteVigilance : CardDef := detCard #[
  "Haste Vigilant Det Test", "{2}{R}",
  "Creature — Warrior", "3/3",
  "Haste, vigilance"
]

private def detDefenderOverride : CardDef := detCard #[
  "Wall Override Det Test", "{1}{W}",
  "Creature — Wall", "2/4",
  "Defender",
  "This creature can attack as though it didn't have defender."
]

private def detMustAttack : CardDef := detCard #[
  "Must Attack Det Test", "{2}{R}",
  "Creature — Berserker", "3/2",
  "This creature attacks each combat if able."
]

private def detMustBlock : CardDef := detCard #[
  "Must Block Det Test", "{2}{G}",
  "Creature — Beast", "3/3",
  "Flying, reach"
]

private def detForceBlockSpell : CardDef := detCard #[
  "Force Block Det Test", "{G}",
  "Sorcery",
  "Target creature blocks this turn if able."
]

private def detLureAttacker : CardDef := detCard #[
  "Lure Attacker Det Test", "{2}{G}",
  "Creature — Elf", "2/2",
  "Lure Attacker Det Test must be blocked if able."
]

private def detPingElf : CardDef := detCard #[
  "Ping Mana Elf Det Test", "{G}",
  "Creature — Elf", "1/1",
  "{T}: Add {G}.",
  "{1}: This creature gets +1/+1 until end of turn."
]

private def detAnyPlayerArtifact : CardDef := detCard #[
  "Shared Pump Artifact Det Test", "{2}",
  "Artifact",
  "{1}: You gain 1 life. Any player may activate this ability."
]

private def detSolRing : CardDef := detCard #[
  "Mana Rock Det Test", "{1}",
  "Artifact",
  "{T}: Add {C}{C}."
]

private def detPlaneswalker : CardDef := detCard #[
  "Walker Det Test", "{2}{W}",
  "Legendary Planeswalker — Gideon",
  "Loyalty: 3",
  "+1: You gain 2 life.",
  "−2: Draw a card."
]

private def detEquipment : CardDef := detCard #[
  "Sword Det Test", "{1}",
  "Artifact — Equipment",
  "Equipped creature gets +2/+0.",
  "Equip {1}"
]

private def detVehicle : CardDef := detCard #[
  "Chariot Det Test", "{3}",
  "Artifact — Vehicle", "4/4",
  "Crew 1"
]

private def detOutlast : CardDef := detCard #[
  "Outlast Det Test", "{1}{W}",
  "Creature — Human", "2/2",
  "Outlast {W}"
]

private def detSaddleMount : CardDef := detCard #[
  "Mount Det Test", "{2}{G}",
  "Creature — Horse Mount", "3/3",
  "Saddle 1"
]

private def detStaticTriggerCreature : CardDef := detCard #[
  "Lord Watcher Det Test", "{2}{W}",
  "Creature — Human", "2/2",
  "Other creatures you control get +1/+1.",
  "At the beginning of your upkeep, you gain 1 life."
]

private def detConvokeSpell : CardDef := detCard #[
  "Convoke Spell Det Test", "{2}{G}",
  "Sorcery",
  "Convoke",
  "You gain 3 life."
]

private def detMorphCreature : CardDef := detCard #[
  "Morph Det Test", "{2}{U}",
  "Creature — Shapeshifter", "2/2",
  "Morph {U}",
  "{1}: You gain 1 life."
]

private def detDfcCreature : CardDef := detCard #[
  "Day Scout Det Test", "{1}{W}",
  "Creature — Human", "2/2",
  "{1}: Transform this creature.",
  "//",
  "Night Wolf Det Test",
  "Creature — Werewolf", "3/3",
  "{1}: You gain 1 life."
]

private def detHexproofBear : CardDef := detCard #[
  "Hexproof Bear Det Test", "{1}{G}",
  "Creature — Bear", "2/2",
  "Hexproof"
]

private def detShroudBear : CardDef := detCard #[
  "Shroud Bear Det Test", "{1}{U}",
  "Creature — Illusion", "2/2",
  "Shroud"
]

private def detProtWUBear : CardDef := detCard #[
  "Prot WU Bear Det Test", "{W}{U}",
  "Creature — Knight", "2/2",
  "Protection from white, protection from blue"
]

private def detBigFiveDrop : CardDef := detCard #[
  "Big Five Det Test", "{4}{G}",
  "Creature — Wurm", "5/5"
]

private def detAnimateArtifact : CardDef := detCard #[
  "Animate Artifact Det Test", "{U}",
  "Instant",
  "Target artifact becomes an artifact creature with base power and toughness 3/3 until end of turn."
]

private def detGainControl : CardDef := detCard #[
  "Steal Det Test", "{2}{U}",
  "Sorcery",
  "Gain control of target creature."
]

private def detBlink : CardDef := detCard #[
  "Blink Det Test", "{W}",
  "Instant",
  "Exile target creature, then return that card to the battlefield under its owner's control."
]

private def detClone : CardDef := detCard #[
  "Clone Det Test", "{3}{U}",
  "Creature — Shapeshifter", "0/0",
  "You may have this creature enter as a copy of any creature on the battlefield."
]

private def detDressDown : CardDef := detCard #[
  "Lose All Det Test", "{U}",
  "Instant",
  "Target creature loses all abilities until end of turn."
]

private def detGrantPing : CardDef := detCard #[
  "Grant Ping Det Test", "{R}",
  "Instant",
  "Target creature gains \"{T}: This creature deals 1 damage to any target\" until end of turn."
]

private def detPhaseOut : CardDef := detCard #[
  "Phase Out Det Test", "{U}",
  "Instant",
  "Target creature phases out."
]

private def detDestroyCreature : CardDef := detCard #[
  "Murder Det Test", "{1}{B}",
  "Instant",
  "Destroy target creature."
]

private def detExtraTurn : CardDef := detCard #[
  "Time Walk Det Test", "{1}{U}",
  "Sorcery",
  "Take an extra turn after this one."
]

private def detSkipNextTurn : CardDef := detCard #[
  "Skip Turn Det Test", "{U}",
  "Sorcery",
  "You skip your next turn."
]

private def detGoadSpell : CardDef := detCard #[
  "Goad Det Test", "{R}",
  "Sorcery",
  "Goad target creature."
]

private def detTokenMaker : CardDef := detCard #[
  "Token Maker Det Test", "{1}{W}",
  "Sorcery",
  "Create a 1/1 white Soldier creature token."
]

private def detTokenCopyMaker : CardDef := detCard #[
  "Copy Token Det Test", "{2}{U}",
  "Sorcery",
  "Create a token that's a copy of target creature."
]

private def detControlTurn : CardDef := detCard #[
  "Mindslaver Det Test", "{4}",
  "Sorcery",
  "You control target player during their next turn."
]

private def detLandTapper : CardDef := detCard #[
  "Triggered Mana Artifact Det Test", "{2}",
  "Artifact",
  "Whenever you tap a creature for mana, add {G}."
]

/-! ### Section 1: Parser, AST, `HasTextChange`, & Verbatim Gatherer Round-Trips -/

#guard
  let all12 : Array CardDef := #[
    detArchonOfTheTriumvirate, detAzoriusArrester, detAzoriusJusticiar,
    detInactionInjunction, detIsperiasSkywatch, detLaviniaOfTheTenth,
    detLyevDecree, detLyevSkyknight, detMartialLaw,
    detNewPrahvGuildmage, detSoulswornSpirit, detTaxCollector
  ]
  let allRoundtripOk := all12.all detRoundtripOk
  let synRoundtripOk :=
    detRoundtripOk detInstantDetainAny &&
    detRoundtripOk detExplicitWording &&
    detRoundtripOk detRedGoblinDetainer
  -- Verify AST produces `PermanentOp.detain` directly
  let astCheckOk :=
    (match detInactionInjunction.spellEffect with
     | some eff =>
       match eff.body with
       | .seq #[.permanent (.detain (.target 0)), .player (.drawCards .you (.const 1))] => true
       | _ => false
     | none => false) &&
    (match detLyevDecree.spellEffect with
     | some eff =>
       match eff.body with
       | .permanent (.detain .allTargets) => true
       | _ => false
     | none => false) &&
    (match detNewPrahvGuildmage.activatedAbilities[1]? with
     | some ab =>
       match ab.effect.body with
       | .permanent (.detain (.target 0)) => true
       | _ => false
     | none => false)
  -- Layer-3 `HasTextChange` functoriality on `PermanentOp.detain` (CR 612.2 / 613.1c)
  let tcColor : TextChange := .replaceColorWord .red .blue
  let tcType : TextChange := .replaceCreatureType .goblin .elf
  let redGoblinOp : PermanentOp :=
    .detain (.inZones .battlefield (.all #[.hasColor (.literal .red), .hasSubtype (.literal .goblin)]))
  let changedOp := HasTextChange.applyTextChanges #[tcColor, tcType] redGoblinOp
  let textChangeOk :=
    changedOp == .detain (.inZones .battlefield (.all #[.hasColor (.literal .blue), .hasSubtype (.literal .elf)])) &&
    HasTextChange.applyTextChanges #[] redGoblinOp == redGoblinOp
  -- Negative parse guard: bare `"Detain."` without an object must not parse as `PermanentOp.detain`
  let negGuardOk :=
    match parseOracleCard "Bad Detain Test\n{U}\nSorcery\nDetain." with
    | .ok c => c.modellingError?.isSome
    | .error _ => true
  allRoundtripOk && synRoundtripOk && astCheckOk && textChangeOk && negGuardOk

/-! ### Section 2: Core CR 701.35a Restrictions — Attacking, Blocking, & CR 101.2 Requirements -/

#guard
  -- (a) P0 casts Azorius Arrester detaining P1's Haste+Vigilance creature, Defender-override
  -- creature, and Must-Attack creature; also tests Goad + Detain (CR 101.2 "can't" > "can").
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent detMain detHasteVigilance ⟨1⟩ ⟨1⟩)
          detDefenderOverride ⟨1⟩ ⟨1⟩)
        detMustAttack ⟨1⟩ ⟨1⟩)
      detBear ⟨1⟩ ⟨1⟩
  let hvId := (namedPermanent g0 "Haste Vigilant Det Test").id
  let defId := (namedPermanent g0 "Wall Override Det Test").id
  let mustId := (namedPermanent g0 "Must Attack Det Test").id
  let bearId := (namedPermanent g0 "Detain Bear Test").id
  -- Detain HV + DefenderOverride + MustAttack + Goaded Bear on P0's turn
  let g1 := detCastEtbTargetPerm g0 ⟨0⟩ detAzoriusArrester hvId
  let g2 := detCastTargetPerm g1 ⟨0⟩ detInstantDetainAny defId
  let g3 := detCastTargetPerm g2 ⟨0⟩ detInstantDetainAny mustId
  let g4 := detCastTargetPerm (detCastTargetPerm g3 ⟨0⟩ detGoadSpell bearId) ⟨0⟩ detInstantDetainAny bearId
  -- Advance to P1's Declare Attackers: none of the four detained creatures may attack,
  -- AND declaring empty attackers #[] MUST SUCCEED despite Must-Attack and Goad!
  let gP1Atk := detAdvanceToStepOf g4 ⟨1⟩ .declareAttackers
  let cantAttackOk :=
    gP1Atk.isDetained (gP1Atk.object! hvId) &&
    !gP1Atk.canAttack (gP1Atk.object! hvId) &&
    !gP1Atk.canAttack (gP1Atk.object! defId) &&
    !gP1Atk.canAttack (gP1Atk.object! mustId) &&
    !gP1Atk.canAttack (gP1Atk.object! bearId) &&
    detIsErr (gP1Atk.apply ⟨1⟩ (.declareAttackers #[hvId])) &&
    detIsErr (gP1Atk.apply ⟨1⟩ (.declareAttackers #[defId])) &&
    detIsErr (gP1Atk.apply ⟨1⟩ (.declareAttackers #[mustId])) &&
    detIsErr (gP1Atk.apply ⟨1⟩ (.declareAttackers #[bearId])) &&
    (gP1Atk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  -- (b) Blocking restrictions & CR 509.1c / 101.2 requirement exemptions:
  -- P0 has Lure Attacker ("All creatures able to block this creature do so") and Bear.
  -- P1 has Must-Block creature and Bear. P0 detains P1's Must-Block creature!
  let gB0 :=
    addPermanent
      (addPermanent
        (addPermanent detMain detLureAttacker ⟨0⟩ ⟨0⟩)
        detMustBlock ⟨1⟩ ⟨1⟩)
      detBear ⟨1⟩ ⟨1⟩
  let lureId := (namedPermanent gB0 "Lure Attacker Det Test").id
  let mbId := (namedPermanent gB0 "Must Block Det Test").id
  let p1BearId := (namedPermanent gB0 "Detain Bear Test").id
  let gB1 := detCastTargetPerm (detCastEtbTargetPerm gB0 ⟨0⟩ detIsperiasSkywatch mbId) ⟨0⟩ detForceBlockSpell mbId
  let gBAtk := skipToPending gB1 .declareAttackers 40
  let gBBlk := skipToPending (mustApply gBAtk ⟨0⟩ (.declareAttackers #[lureId])) .declareBlockers 40
  -- Detained Must-Block creature CANNOT block Lure Attacker; P1's non-detained Bear still must block!
  let cantBlockOk :=
    !gBBlk.canBlock (gBBlk.object! mbId) (gBBlk.object! lureId) &&
    gBBlk.canBlock (gBBlk.object! p1BearId) (gBBlk.object! lureId) &&
    detIsErr (gBBlk.apply ⟨1⟩ (.declareBlockers #[(mbId, lureId), (p1BearId, lureId)])) &&
    detIsErr (gBBlk.apply ⟨1⟩ (.declareBlockers #[])) &&
    (gBBlk.apply ⟨1⟩ (.declareBlockers #[(p1BearId, lureId)])).isOk
  cantAttackOk && cantBlockOk

/-! ### Section 3: Activated, Mana, Loyalty, & Keyword Abilities Blocked vs. Static/Triggered/Special/Cost Allowed -/

#guard
  -- (a) Detaining blocks regular activated, creature mana, artifact mana, basic land intrinsic mana
  -- (incl. ManaSolver auto-tap), planeswalker loyalty, Equip, Crew, Outlast, Saddle, and any-player abilities!
  let g0Base :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent
              (addPermanent
                (addPermanent detMain detPingElf ⟨1⟩ ⟨1⟩)
                detSolRing ⟨1⟩ ⟨1⟩)
              detEquipment ⟨1⟩ ⟨1⟩)
            detVehicle ⟨1⟩ ⟨1⟩)
          detOutlast ⟨1⟩ ⟨1⟩)
        detSaddleMount ⟨1⟩ ⟨1⟩)
      detAnyPlayerArtifact ⟨1⟩ ⟨1⟩
  let g0Base := addPermanent (addPermanent g0Base forest ⟨1⟩ ⟨1⟩) detBear ⟨1⟩ ⟨1⟩
  -- Cast Planeswalker legitimately on P1's turn so it enters with 3 loyalty counters (CR 306.5b)
  let g0 := detAdvanceToMainOf (detCastToBf (detAdvanceToMainOf g0Base ⟨1⟩) ⟨1⟩ detPlaneswalker) ⟨0⟩
  let elfId := (namedPermanent g0 "Ping Mana Elf Det Test").id
  let ringId := (namedPermanent g0 "Mana Rock Det Test").id
  let pwId := (namedPermanent g0 "Walker Det Test").id
  let eqId := (namedPermanent g0 "Sword Det Test").id
  let vehId := (namedPermanent g0 "Chariot Det Test").id
  let outId := (namedPermanent g0 "Outlast Det Test").id
  let mntId := (namedPermanent g0 "Mount Det Test").id
  let anyId := (namedPermanent g0 "Shared Pump Artifact Det Test").id
  let forId := (namedPermanent g0 "Forest").id
  -- Detain all of them on P0's turn
  let g1 := #[elfId, ringId, pwId, eqId, vehId, outId, mntId, anyId, forId].foldl
    (fun acc oid => detCastTargetPerm acc ⟨0⟩ detInstantDetainAny oid) g0
  -- Advance to P1's precombat main (still detained until P0's next turn!)
  let gP1 := detEveryColor (detAdvanceToMainOf g1 ⟨1⟩) ⟨1⟩ 6
  let gP1P0 := detEveryColor (detPassTo gP1 ⟨0⟩) ⟨0⟩ 6
  -- Check ManaSolver auto-tap refuses to tap detained Forest/Elf/Sol Ring when casting a {1}{G} Bear:
  let gNoPool := addToHand (detAdvanceToMainOf g1 ⟨1⟩) detBear ⟨1⟩
  let bearHandId := (handCardNamed gNoPool ⟨1⟩ "Detain Bear Test").id
  let allBlockedOk :=
    -- Regular activated ability on Elf ({1}: +1/+1, index 1) AND mana ability via activate (index 0)
    detIsErr (gP1.apply ⟨1⟩ (.activate elfId 0)) &&
    detIsErr (gP1.apply ⟨1⟩ (.activate elfId 1)) &&
    -- Creature mana ability on Elf ({T}: Add {G})
    detIsErr (gP1.apply ⟨1⟩ (.tapForMana elfId (.colored .green))) &&
    !gP1.canTapForPlainMana ⟨1⟩ (gP1.object! elfId) &&
    -- Artifact mana ability on Sol Ring ({T}: Add {C}{C})
    detIsErr (gP1.apply ⟨1⟩ (.tapForMana ringId .colorless)) &&
    !gP1.canTapForPlainMana ⟨1⟩ (gP1.object! ringId) &&
    -- Basic land intrinsic mana ability on Forest ({T}: Add {G})
    detIsErr (gP1.apply ⟨1⟩ (.tapForMana forId (.colored .green))) &&
    !gP1.canTapForPlainMana ⟨1⟩ (gP1.object! forId) &&
    -- ManaSolver refuses to use detained Forest/Elf/Sol Ring; attempting to cast & pay
    -- {1}{G} Bear reverses cleanly via CR 601.2 / 734.1 leaving sources untapped & detained!
    (gNoPool.manaSources ⟨1⟩).isEmpty &&
    (gNoPool.planStandaloneManaPayment ⟨1⟩ detBear.manaCost).isNone &&
    (let gRev := mustApply (mustApply gNoPool ⟨1⟩ (.cast bearHandId)) ⟨1⟩ .pay
     gRev.stack.isEmpty && (gRev.player ⟨1⟩).hand.contains bearHandId &&
       !(gRev.object! forId).status.tapped && gRev.isDetained (gRev.object! forId)) &&
    -- Planeswalker loyalty ability (+1 and -2)
    detIsErr (gP1.apply ⟨1⟩ (.activate pwId 0)) &&
    detIsErr (gP1.apply ⟨1⟩ (.activate pwId 1)) &&
    -- Equip, Crew, Outlast, Saddle
    detIsErr (gP1.apply ⟨1⟩ (.activate eqId 0)) &&
    detIsErr (gP1.apply ⟨1⟩ (.activate vehId 0)) &&
    detIsErr (gP1.apply ⟨1⟩ (.activate outId 0)) &&
    detIsErr (gP1.apply ⟨1⟩ (.activate mntId 0)) &&
    -- "Any player may activate" blocked for BOTH P1 and P0!
    detIsErr (gP1.apply ⟨1⟩ (.activate anyId 0)) &&
    detIsErr (gP1P0.apply ⟨0⟩ (.activate anyId 0))
  -- (b) What STILL WORKS on a detained permanent (official Gatherer rulings):
  -- 1. Static abilities (+1/+1 lord) & triggered abilities (upkeep gain 1 life) still apply/trigger!
  let gSt0 := addPermanent (addPermanent detMain detStaticTriggerCreature ⟨1⟩ ⟨1⟩) detBear ⟨1⟩ ⟨1⟩
  let lordId := (namedPermanent gSt0 "Lord Watcher Det Test").id
  let bear2Id := (namedPermanent gSt0 "Detain Bear Test").id
  let gSt1 := detCastTargetPerm gSt0 ⟨0⟩ detInstantDetainAny lordId
  let p1LifeBefore := (gSt1.player ⟨1⟩).life
  let gStP1 := detAdvanceToMainOf gSt1 ⟨1⟩
  let staticAndTrigOk :=
    gStP1.isDetained (gStP1.object! lordId) &&
    gStP1.power (gStP1.object! bear2Id) == 3 && -- static +1/+1 still applies!
    (gStP1.player ⟨1⟩).life == p1LifeBefore + 1 -- upkeep trigger still fired!
  -- 2. Detained creature can still be tapped as a cost of ANOTHER spell (Convoke)!
  let gConv0 := addPermanent detMain detPingElf ⟨1⟩ ⟨1⟩
  let cElfId := (namedPermanent gConv0 "Ping Mana Elf Det Test").id
  let gConv1 := detCastTargetPerm gConv0 ⟨0⟩ detInstantDetainAny cElfId
  let gConvP1 := addToHand (withMana (detAdvanceToMainOf gConv1 ⟨1⟩) ⟨1⟩ .green 2) detConvokeSpell ⟨1⟩
  let convCardId := (handCardNamed gConvP1 ⟨1⟩ "Convoke Spell Det Test").id
  let gConvCast := mustApply gConvP1 ⟨1⟩ (.cast convCardId)
  let gConvTap := mustApply gConvCast ⟨1⟩ (.choosePermanents #[cElfId])
  let gConvDone := Idle.settle (mustApply gConvTap ⟨1⟩ .pay) 40
  let convokeCostOk :=
    (gConvDone.object! cElfId).status.tapped &&
    (gConvDone.player ⟨1⟩).life == (gConvP1.player ⟨1⟩).life + 3
  -- 3. Turning a detained face-down Morph creature face up is a CR 116.2b special action,
  --    NOT an activated ability — it succeeds, and the face-up creature remains detained!
  let gM0 := detAdvanceToMainOf detMain ⟨1⟩
  let gM1 := addToHand (detEveryColor gM0 ⟨1⟩ 6) detMorphCreature ⟨1⟩
  let mCid := (handCardNamed gM1 ⟨1⟩ "Morph Det Test").id
  let gMBf := Idle.settle
    (mustApply (mustApply (mustApply gM1 ⟨1⟩ (.cast mCid)) ⟨1⟩ (.announceAlternativeCast true)) ⟨1⟩ .pay) 40
  let mPermId := ((gMBf.permanentsOf ⟨1⟩).find? (·.status.faceDown)).get!.id
  let gMDet := detCastTargetPerm gMBf ⟨0⟩ detInstantDetainAny mPermId
  let gMUp := Idle.settle (mustApply (mustApply (detEveryColor (detPassTo gMDet ⟨1⟩) ⟨1⟩ 4) ⟨1⟩ (.activate mPermId 0)) ⟨1⟩ .pay) 40
  let morphSpecialActionOk :=
    !(gMUp.object! mPermId).status.faceDown &&
    gMUp.isDetained (gMUp.object! mPermId) &&
    !gMUp.canAttack (gMUp.object! mPermId) &&
    detIsErr (gMUp.apply ⟨1⟩ (.activate mPermId 0)) -- face-up "{1}: You gain 1 life." IS blocked!
  -- 4. Activated ability ALREADY on the stack when source is detained resolves unaffected (CR 113.7a)!
  let gStk0 := addPermanent (detEveryColor (detAdvanceToMainOf detMain ⟨1⟩) ⟨1⟩ 6) detPingElf ⟨1⟩ ⟨1⟩
  let sElfId := (namedPermanent gStk0 "Ping Mana Elf Det Test").id
  let gStk1 := mustApply (mustApply gStk0 ⟨1⟩ (.activate sElfId 1)) ⟨1⟩ .pay -- "{1}: +1/+1" on stack
  let gStk2 := detCastTargetPerm gStk1 ⟨0⟩ detInstantDetainAny sElfId -- P0 detains in response!
  let stackUnaffectedOk :=
    gStk2.isDetained (gStk2.object! sElfId) &&
    gStk2.power (gStk2.object! sElfId) == 2 && -- ability resolved despite source being detained!
    gStk2.toughness (gStk2.object! sElfId) == 2
  -- 5. Detained creature/land with triggered mana ability (Wild Growth) doesn't stop triggered mana
  --    (checked via triggered mana artifact when another untapped creature taps for mana)
  let gTm0 := addPermanent (addPermanent detMain detLandTapper ⟨1⟩ ⟨1⟩) detPingElf ⟨1⟩ ⟨1⟩
  let tmArtId := (namedPermanent gTm0 "Triggered Mana Artifact Det Test").id
  let tmElfId := (namedPermanent gTm0 "Ping Mana Elf Det Test").id
  let gTm1 := detCastTargetPerm gTm0 ⟨0⟩ detInstantDetainAny tmArtId -- detain the triggered-mana artifact
  let gTmP1 := detAdvanceToMainOf gTm1 ⟨1⟩
  let gTmTap := mustApply gTmP1 ⟨1⟩ (.tapForMana tmElfId (.colored .green))
  let trigManaOk :=
    gTmTap.isDetained (gTmTap.object! tmArtId) &&
    (gTmTap.player ⟨1⟩).manaPool.green == 2 -- 1 from Elf + 1 from detained artifact's triggered mana ability!
  allBlockedOk && staticAndTrigOk && convokeCostOk && morphSpecialActionOk &&
    stackUnaffectedOk && trigManaOk

/-! ### Section 4: Verbatim Cards — Archon, Already-In-Combat, Inaction Injunction, Lyev Decree, Martial Law, Tax Collector, Soulsworn Spirit -/

#guard
  -- (a) Archon of the Triumvirate: attack trigger detains up to 2 nonland permanents BEFORE Declare Blockers!
  let gA0 :=
    addPermanent
      (addPermanent
        (addPermanent detMain detArchonOfTheTriumvirate ⟨0⟩ ⟨0⟩)
        detBear ⟨1⟩ ⟨1⟩)
      detSolRing ⟨1⟩ ⟨1⟩
  let archId := (namedPermanent gA0 "Archon of the Triumvirate").id
  let aBearId := (namedPermanent gA0 "Detain Bear Test").id
  let aRingId := (namedPermanent gA0 "Mana Rock Det Test").id
  let gAAtk := skipToPending gA0 .declareAttackers 40
  let gADec := mustApply gAAtk ⟨0⟩ (.declareAttackers #[archId])
  let gATgt := mustApply (mustApply gADec ⟨0⟩ (.target (.permanent aBearId))) ⟨0⟩ (.target (.permanent aRingId))
  let gABlk := skipToPending (Idle.settle gATgt 40) .declareBlockers 40
  let archonOk :=
    gABlk.isDetained (gABlk.object! aBearId) &&
    gABlk.isDetained (gABlk.object! aRingId) &&
    !gABlk.canBlock (gABlk.object! aBearId) (gABlk.object! archId) &&
    detIsErr (gABlk.apply ⟨1⟩ (.tapForMana aRingId .colorless))
  -- (b) Detaining a creature ALREADY attacking or ALREADY blocking does NOT remove it from combat!
  let gC0 := addPermanent (addPermanent detMain detBear ⟨0⟩ ⟨0⟩) detHasteVigilance ⟨1⟩ ⟨1⟩
  let cAtkId := (namedPermanent gC0 "Detain Bear Test").id
  let cBlkId := (namedPermanent gC0 "Haste Vigilant Det Test").id
  let gCAtk := mustApply (skipToPending gC0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[cAtkId])
  -- P1 detains attacking Bear in Declare Attackers via Flash Arrester!
  let gCDetAtk := detCastEtbTargetPerm gCAtk ⟨1⟩ detFlashArrester cAtkId
  let atkStillInCombatOk :=
    gCDetAtk.isDetained (gCDetAtk.object! cAtkId) &&
    (gCDetAtk.object! cAtkId).status.attacking
  -- Now P1 blocks with Haste Vigilant, and P0 detains that blocker in Declare Blockers!
  let gCBlk := mustApply (skipToPending gCDetAtk .declareBlockers 40) ⟨1⟩ (.declareBlockers #[(cBlkId, cAtkId)])
  let gCDetBlk := detCastTargetPerm gCBlk ⟨0⟩ detInstantDetainAny cBlkId
  let gCPost := skipTo gCDetBlk .postcombatMain 60
  let blkStillInCombatOk :=
    gCDetBlk.isDetained (gCDetBlk.object! cBlkId) &&
    !(gCDetBlk.object! cBlkId).status.blocking.isEmpty &&
    -- Both creatures stayed in combat and dealt combat damage (Bear 2/2 dies to 3/3)!
    !(gCPost.findObject? cAtkId).any (·.isOnBattlefield) &&
    (gCPost.object! cBlkId).status.damage == 2
  -- (c) Inaction Injunction: detains + draws a card; if target is destroyed in response, fizzles (no draw)!
  let gI0 := addPermanent detMain detBear ⟨1⟩ ⟨1⟩
  let iBearId := (namedPermanent gI0 "Detain Bear Test").id
  let gIHand := (gI0.player ⟨0⟩).hand.size
  let gI1 := detCastTargetPerm gI0 ⟨0⟩ detInactionInjunction iBearId
  let injNormalOk :=
    gI1.isDetained (gI1.object! iBearId) &&
    (gI1.player ⟨0⟩).hand.size == gIHand + 1
  -- Fizzle case: P0 casts Inaction Injunction on iBearId, P1 destroys iBearId in response -> 0 cards drawn!
  let gIF0 := addToHand (detEveryColor gI0 ⟨0⟩ 6) detInactionInjunction ⟨0⟩
  let iCid := (handCardNamed gIF0 ⟨0⟩ "Inaction Injunction").id
  let gIF1 := mustApply (mustApply (mustApply gIF0 ⟨0⟩ (.cast iCid)) ⟨0⟩ (.target (.permanent iBearId))) ⟨0⟩ .pay
  let gIF2 := detCastTargetPerm gIF1 ⟨1⟩ detDestroyCreature iBearId
  let injFizzleOk :=
    !(gIF2.findObject? iBearId).any (·.isOnBattlefield) &&
    (gIF2.player ⟨0⟩).hand.size == gIHand
  -- (d) Lyev Decree & Azorius Justiciar ("up to two"): 0 targets succeeds; 2 targets with 1 removed still detains the other!
  let gL0 := addPermanent (addPermanent detMain detBear ⟨1⟩ ⟨1⟩) detHasteVigilance ⟨1⟩ ⟨1⟩
  let l1Id := (namedPermanent gL0 "Detain Bear Test").id
  let l2Id := (namedPermanent gL0 "Haste Vigilant Det Test").id
  let gLZero := detCastEtbUpToTargets gL0 ⟨0⟩ detAzoriusJusticiar #[]
  let gLTwo := addToHand (detEveryColor gL0 ⟨0⟩ 6) detLyevDecree ⟨0⟩
  let ldCid := (handCardNamed gLTwo ⟨0⟩ "Lyev Decree").id
  let gLStack := mustApply (mustApply (mustApply (mustApply gLTwo ⟨0⟩ (.cast ldCid)) ⟨0⟩ (.target (.permanent l1Id))) ⟨0⟩ (.target (.permanent l2Id))) ⟨0⟩ .pay
  let gLPartial := detCastTargetPerm gLStack ⟨1⟩ detDestroyCreature l1Id
  let upToTwoOk :=
    !gLZero.isDetained (gLZero.object! l1Id) &&
    !gLZero.isDetained (gLZero.object! l2Id) &&
    !(gLPartial.findObject? l1Id).any (·.isOnBattlefield) &&
    gLPartial.isDetained (gLPartial.object! l2Id)
  -- (e) Martial Law: upkeep trigger detains opponent's creature until your next turn;
  --     Soulsworn Spirit: unblockable + ETB detain!
  let gML0 := addPermanent (addPermanent detMain detMartialLaw ⟨0⟩ ⟨0⟩) detBear ⟨1⟩ ⟨1⟩
  let mlBearId := (namedPermanent gML0 "Detain Bear Test").id
  let gMLUp := detAdvanceToStepOf (detAdvanceToMainOf gML0 ⟨1⟩) ⟨0⟩ .upkeep
  let gMLDone := Idle.settle (mustApply gMLUp ⟨0⟩ (.target (.permanent mlBearId))) 40
  let gMLP1 := detAdvanceToMainOf gMLDone ⟨1⟩
  let gSoul := detCastEtbTargetPerm gI0 ⟨0⟩ detSoulswornSpirit iBearId
  let martialSoulOk :=
    gMLDone.isDetained (gMLDone.object! mlBearId) &&
    gMLP1.isDetained (gMLP1.object! mlBearId) &&
    !gMLP1.canAttack (gMLP1.object! mlBearId) &&
    gSoul.isDetained (gSoul.object! iBearId) &&
    gSoul.hasCantBeBlocked (namedPermanent gSoul "Soulsworn Spirit")
  -- (f) Tax Collector: Mode 0 ("Tax") increases opponents' spell costs by {1} until your next turn;
  --     Mode 1 ("Arrest") detains target creature an opponent controls!
  let gTC0 := addPermanent detMain detBear ⟨1⟩ ⟨1⟩
  let tcBearId := (namedPermanent gTC0 "Detain Bear Test").id
  let castTaxMode (g : Game) (modeIdx : Nat) (tgt? : Option ObjectId) : Game :=
    let g1 := addToHand (detEveryColor g ⟨0⟩ 10) detTaxCollector ⟨0⟩
    let cid := (handCardNamed g1 ⟨0⟩ "Tax Collector").id
    let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast cid)) ⟨0⟩ .pay
    let rec toMode (st : Game) : Nat → Game
      | 0 => st
      | n + 1 =>
        if st.over || st.pending != .none || st.stack.isEmpty then st
        else toMode (mustApply st st.priority .pass) n
    let g3 := toMode g2 20
    let g4 := mustApply g3 ⟨0⟩ (.chooseMode modeIdx)
    let g5 := match tgt? with
      | some tid => mustApply g4 ⟨0⟩ (.target (.permanent tid))
      | none => g4
    Idle.settle g5 60
  let gTCTax := castTaxMode gTC0 0 none
  let gTCTaxP1 := addToHand (withMana (detAdvanceToMainOf gTCTax ⟨1⟩) ⟨1⟩ .green 2) detBear ⟨1⟩
  let tcBearHand := (handCardNamed gTCTaxP1 ⟨1⟩ "Detain Bear Test").id
  let gTCTaxP1Extra := withMana gTCTaxP1 ⟨1⟩ .green 1
  let gTCTaxP0Next := addToHand (withMana (detAdvanceToMainOf gTCTaxP1 ⟨0⟩) ⟨1⟩ .green 2) detInstantDetainAny ⟨1⟩
  let gTCArrest := castTaxMode gTC0 1 (some tcBearId)
  let taxCollectorOk :=
    gTCTaxP1.spellCostIncreaseByRule ⟨1⟩ == 1 &&
    detIsErr (gTCTaxP1.apply ⟨1⟩ (.cast tcBearHand)) && -- {1}{G} + {1} tax = {2}{G}, can't cast with {G}{G}!
    (gTCTaxP1Extra.apply ⟨1⟩ (.cast tcBearHand)).isOk && -- {G}{G}{G} pays {2}{G}!
    gTCTaxP0Next.spellCostIncreaseByRule ⟨1⟩ == 0 && -- expires at P0's next turn!
    gTCArrest.isDetained (gTCArrest.object! tcBearId)
  archonOk && atkStillInCombatOk && blkStillInCombatOk && injNormalOk &&
    injFizzleOk && upToTwoOk && martialSoulOk && taxCollectorOk

/-! ### Section 5: Noncreature Animation, Lavinia of the Tenth, & Control-Change Lock-In -/

#guard
  -- (a) Detaining a noncreature permanent (Vehicle / Artifact) that LATER becomes a creature
  --     still prevents it from attacking or blocking (official Gatherer ruling)!
  let gV0 := addPermanent (addPermanent detMain detSolRing ⟨1⟩ ⟨1⟩) detBear ⟨0⟩ ⟨0⟩
  let vRingId := (namedPermanent gV0 "Mana Rock Det Test").id
  let vBearId := (namedPermanent gV0 "Detain Bear Test").id
  let gV1 := detCastEtbTargetPerm gV0 ⟨0⟩ detLyevSkyknight vRingId
  let gVP1 := detAdvanceToMainOf gV1 ⟨1⟩
  let gVAnim := detCastTargetPerm gVP1 ⟨1⟩ detAnimateArtifact vRingId
  let gVAtk := skipToPending gVAnim .declareAttackers 40
  let noncreatureAnimOk :=
    gVAnim.isCreature (gVAnim.object! vRingId) &&
    gVAnim.isDetained (gVAnim.object! vRingId) &&
    !gVAtk.canAttack (gVAtk.object! vRingId) &&
    !gVAnim.canBlock (gVAnim.object! vRingId) (gVAnim.object! vBearId)
  -- (b) Lavinia of the Tenth:
  --     - Non-targeting (CR 115.10a): detains Hexproof, Shroud, and Protection-from-W/U (MV ≤ 4)
  --     - Excludes lands (MV 0), permanents with MV ≥ 5, and P0's own permanents
  --     - Includes 0-MV Soldier token while excluding 5-MV token copy of Big Five Drop (Gatherer ruling)
  --     - Per-permanent CR 701.35a lock-in: post-resolution control changes neither add nor clear Detain!
  let gLav0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent
              (addPermanent detMain detHexproofBear ⟨1⟩ ⟨1⟩)
              detShroudBear ⟨1⟩ ⟨1⟩)
            detProtWUBear ⟨1⟩ ⟨1⟩)
          detBigFiveDrop ⟨1⟩ ⟨1⟩)
        forest ⟨1⟩ ⟨1⟩)
      detBear ⟨0⟩ ⟨0⟩
  let bigId := (namedPermanent gLav0 "Big Five Det Test").id
  let gLavTok := detCastTargetPerm (detCastToBf (detAdvanceToMainOf gLav0 ⟨1⟩) ⟨1⟩ detTokenMaker) ⟨1⟩ detTokenCopyMaker bigId
  let gLavP0 := detAdvanceToMainOf gLavTok ⟨0⟩
  let hexId := (namedPermanent gLavP0 "Hexproof Bear Det Test").id
  let shrId := (namedPermanent gLavP0 "Shroud Bear Det Test").id
  let prtId := (namedPermanent gLavP0 "Prot WU Bear Det Test").id
  let landId := (namedPermanent gLavP0 "Forest").id
  let ownBearId := (namedPermanent gLavP0 "Detain Bear Test").id
  let solTokId := ((gLavP0.permanentsOf ⟨1⟩).find? (fun o => o.printed.isToken && o.name == "Soldier")).get!.id
  let bigTokId := ((gLavP0.permanentsOf ⟨1⟩).find? (fun o => o.printed.isToken && o.name == "Big Five Det Test")).get!.id
  let gLav1 := detCastToBf gLavP0 ⟨0⟩ detLaviniaOfTheTenth
  -- Post-resolution control changes:
  -- 1. P0 steals detained Soldier token -> STILL detained until P0's next turn!
  let gLavSteal := detCastTargetPerm gLav1 ⟨0⟩ detGainControl solTokId
  -- 2. P1 steals P0's non-detained Bear -> NOT detained!
  let gLavP1Steal := detCastTargetPerm (detAdvanceToMainOf gLav1 ⟨1⟩) ⟨1⟩ detGainControl ownBearId
  let laviniaOk :=
    gLav1.isDetained (gLav1.object! hexId) &&
    gLav1.isDetained (gLav1.object! shrId) &&
    gLav1.isDetained (gLav1.object! prtId) &&
    gLav1.isDetained (gLav1.object! solTokId) &&
    !gLav1.isDetained (gLav1.object! bigId) &&
    !gLav1.isDetained (gLav1.object! bigTokId) &&
    !gLav1.isDetained (gLav1.object! landId) &&
    !gLav1.isDetained (gLav1.object! ownBearId) &&
    gLavSteal.controlledBy (gLavSteal.object! solTokId) ⟨0⟩ &&
    gLavSteal.isDetained (gLavSteal.object! solTokId) &&
    !gLavSteal.canAttack (gLavSteal.object! solTokId) &&
    gLavP1Steal.controlledBy (gLavP1Steal.object! ownBearId) ⟨1⟩ &&
    !gLavP1Steal.isDetained (gLavP1Steal.object! ownBearId)
  noncreatureAnimOk && laviniaOk

/-! ### Section 6: Duration & Expiry (Cleanup, Next Turn, Opponent's Turn, Extra Turns, Skipped Turn, Multi-Controller) -/

#guard
  let g0 := addPermanent detMain detPingElf ⟨1⟩ ⟨1⟩
  let elfId := (namedPermanent g0 "Ping Mana Elf Det Test").id
  -- (a) Detained on P0's turn: persists past P0's cleanup and throughout P1's turn;
  --     expires at start of P0's next turn (usable in P0's upkeep)!
  let g1 := detCastTargetPerm g0 ⟨0⟩ detInstantDetainAny elfId
  let gP1Main := detAdvanceToMainOf g1 ⟨1⟩
  let gP0NextUp := detAdvanceToStepOf gP1Main ⟨0⟩ .upkeep
  let normalLifecycleOk :=
    g1.isDetained (g1.object! elfId) &&
    gP1Main.isDetained (gP1Main.object! elfId) &&
    !gP1Main.canAttack (gP1Main.object! elfId) &&
    !gP0NextUp.isDetained (gP0NextUp.object! elfId) &&
    gP0NextUp.canTapForPlainMana ⟨1⟩ (gP0NextUp.object! elfId)
  -- (b) Detained on P1's turn (instant speed via New Prahv Guildmage): lasts rest of P1's turn,
  --     expires at start of P0's next turn!
  let gGM0 := addPermanent (addPermanent detMain detNewPrahvGuildmage ⟨0⟩ ⟨0⟩) detPingElf ⟨1⟩ ⟨1⟩
  let gmId := (namedPermanent gGM0 "New Prahv Guildmage").id
  let gmElfId := (namedPermanent gGM0 "Ping Mana Elf Det Test").id
  let gGMP1 := detEveryColor (detPassTo (detAdvanceToMainOf gGM0 ⟨1⟩) ⟨0⟩) ⟨0⟩ 10
  let gGMDet := Idle.settle (mustApply (mustApply (mustApply gGMP1 ⟨0⟩ (.activate gmId 1)) ⟨0⟩ (.target (.permanent gmElfId))) ⟨0⟩ .pay) 40
  let gGMP0Next := detAdvanceToStepOf gGMDet ⟨0⟩ .upkeep
  let oppTurnDetainOk :=
    gGMDet.isDetained (gGMDet.object! gmElfId) &&
    !gGMDet.canAttack (gGMDet.object! gmElfId) &&
    !gGMP0Next.isDetained (gGMP0Next.object! gmElfId)
  -- (c) Extra turns (CR 500.7):
  --     1. P0 takes an extra turn after detaining -> Detain expires as P0's extra turn begins!
  let gExSelf := detCastToBf g1 ⟨0⟩ detExtraTurn
  let gExSelfNext := detAdvanceToStepOf gExSelf ⟨0⟩ .upkeep
  --     2. P1 takes an extra turn while detained -> Detain lasts through BOTH of P1's turns until P0's turn!
  let gExOpp1 := detCastToBf gP1Main ⟨1⟩ detExtraTurn
  let gExOpp2 := detAdvanceToMainOf gExOpp1 ⟨1⟩
  let gExOppP0 := detAdvanceToStepOf gExOpp2 ⟨0⟩ .upkeep
  let extraTurnOk :=
    gExSelfNext.activePlayer == ⟨0⟩ &&
    !gExSelfNext.isDetained (gExSelfNext.object! elfId) &&
    gExOpp2.activePlayer == ⟨1⟩ &&
    gExOpp2.isDetained (gExOpp2.object! elfId) &&
    !gExOppP0.isDetained (gExOppP0.object! elfId)
  -- (d) Skipped turn (CR 614.10a): P0 skips their next turn -> P1 gets another turn and elf stays detained!
  let gSkip1 := detCastToBf g1 ⟨0⟩ detSkipNextTurn
  let gSkipP1a := detAdvanceToMainOf gSkip1 ⟨1⟩
  let gSkipP1b := detAdvanceToMainOf gSkipP1a ⟨1⟩ -- P0's turn was skipped!
  let gSkipP0 := detAdvanceToStepOf gSkipP1b ⟨0⟩ .upkeep
  let skippedTurnOk :=
    gSkipP1a.isDetained (gSkipP1a.object! elfId) &&
    gSkipP1b.isDetained (gSkipP1b.object! elfId) &&
    !gSkipP0.isDetained (gSkipP0.object! elfId)
  -- (e) Overlapping multi-controller Detain: P0 detains elf, then P1 also detains elf on P1's turn;
  --     when P0's next turn begins, P0's detain expires but P1's detain keeps elf detained until P1's next turn!
  let gMulti1 := detCastTargetPerm gP1Main ⟨1⟩ detInstantDetainAny elfId
  let gMultiP0 := detAdvanceToMainOf gMulti1 ⟨0⟩
  let gMultiP1 := detAdvanceToStepOf gMultiP0 ⟨1⟩ .upkeep
  let multiCtrlOk :=
    gMultiP0.isDetained (gMultiP0.object! elfId) &&
    !gMultiP1.isDetained (gMultiP1.object! elfId)
  normalLifecycleOk && oppTurnDetainOk && extraTurnOk && skippedTurnOk && multiCtrlOk

/-! ### Section 7: Zone Changes, Copies, Layers (Dress Down & Late Grant), DFC, Phasing, Explicit Wording, 3-Player FFA (CR 800.4m), 2HG, CR 724, & Replay Determinism -/

#guard
  -- (a) Blink (CR 400.7) clears Detain; Clone (CR 707.2) does not copy Detain;
  --     Dress Down (Layer 6 loseAllAbilities) does NOT clear Detain;
  --     Late-granted activated ability STILL cannot be activated;
  --     Transforming DFC (CR 712.15) stays detained!
  let g0 := addPermanent (addPermanent detMain detPingElf ⟨1⟩ ⟨1⟩) detDfcCreature ⟨1⟩ ⟨1⟩
  let elfId := (namedPermanent g0 "Ping Mana Elf Det Test").id
  let dfcId := (namedPermanent g0 "Day Scout Det Test").id
  let g1 := detCastTargetPerm (detCastTargetPerm g0 ⟨0⟩ detInstantDetainAny elfId) ⟨0⟩ detInstantDetainAny dfcId
  -- Blink elf: new object is NOT detained!
  let gBlink := detCastTargetPerm g1 ⟨1⟩ detBlink elfId
  let blinkedElf := namedPermanent gBlink "Ping Mana Elf Det Test"
  -- Clone detained elf: copy is NOT detained!
  let gCloneP1 := detAdvanceToMainOf g1 ⟨1⟩
  let gCloneIn := addToHand (detEveryColor gCloneP1 ⟨1⟩ 6) detClone ⟨1⟩
  let clCid := (handCardNamed gCloneIn ⟨1⟩ "Clone Det Test").id
  let gClCast := mustApply (mustApply gCloneIn ⟨1⟩ (.cast clCid)) ⟨1⟩ .pay
  let rec settleToClPrompt (st : Game) : Nat → Game
    | 0 => st
    | n + 1 =>
      if st.over || st.pending != .none || st.stack.isEmpty then st
      else settleToClPrompt (mustApply st st.priority .pass) n
  let gClPrompt := settleToClPrompt gClCast 20
  let gClDone := Idle.settle (mustApply (mustApply gClPrompt ⟨1⟩ .accept) ⟨1⟩ (.choosePermanents #[elfId])) 40
  let clonedElf := ((gClDone.permanentsOf ⟨1⟩).find? (fun o => o.id != elfId && gClDone.name o == "Ping Mana Elf Det Test")).get!
  -- Dress Down + late activated ability grant on detained elf:
  let gDD := detCastTargetPerm (detAdvanceToMainOf g1 ⟨1⟩) ⟨0⟩ detDressDown elfId
  let gLateGrant := detCastTargetPerm gDD ⟨1⟩ detGrantPing elfId
  -- Transform detained DFC directly via transformPermanent (e.g., Moonmist-style effect):
  let gTf := g1.transformPermanent ⟨1⟩ (some dfcId)
  let gTfP1 := detEveryColor (detAdvanceToMainOf gTf ⟨1⟩) ⟨1⟩ 4
  let identityLayersOk :=
    blinkedElf.id != elfId &&
    !gBlink.isDetained blinkedElf &&
    gClDone.isDetained (gClDone.object! elfId) &&
    !gClDone.isDetained clonedElf &&
    gDD.isDetained (gDD.object! elfId) &&
    !gDD.canAttack (gDD.object! elfId) &&
    gLateGrant.isDetained (gLateGrant.object! elfId) &&
    detIsErr (gLateGrant.apply ⟨1⟩ (.activate elfId 0)) && -- late-granted "{T}: deal 1 damage" IS blocked!
    (gTfP1.object! dfcId).status.transformed &&
    gTfP1.isDetained (gTfP1.object! dfcId) &&
    !gTfP1.canAttack (gTfP1.object! dfcId) &&
    detIsErr (gTfP1.apply ⟨1⟩ (.activate dfcId 0))
  -- (b) Phasing (CR 702.26b,d):
  --     1. Phased-out permanent cannot be detained (even by Lavinia's non-targeting sweep)
  --     2. Detained permanent phasing out and back in BEFORE controller's next turn stays detained
  --     3. Detained permanent phased out WHEN controller's next turn begins loses Detain before later phase-in!
  let gPh0 := addPermanent detMain detBear ⟨1⟩ ⟨1⟩
  let phBearId := (namedPermanent gPh0 "Detain Bear Test").id
  let gPhOut := detCastTargetPerm gPh0 ⟨0⟩ detPhaseOut phBearId
  let gPhLav := detCastToBf gPhOut ⟨0⟩ detLaviniaOfTheTenth
  let gPhLavIn := detAdvanceToMainOf gPhLav ⟨1⟩ -- phases back in on P1's untap
  -- Case 2: detain on P0's turn, P1 phases it out on P0's turn -> P1's untap phases it back in STILL detained!
  let gPhDet := detCastTargetPerm gPh0 ⟨0⟩ detInstantDetainAny phBearId
  let gPhDetOut := detCastTargetPerm gPhDet ⟨1⟩ detPhaseOut phBearId
  let gPhDetIn := detAdvanceToMainOf gPhDetOut ⟨1⟩
  -- Case 3: detain on P0's turn, P1 phases it out on P1's turn -> P0's next turn expires Detain while phased out
  --         -> P1's following turn phases it in NOT detained!
  let gPhP1Out := detCastTargetPerm (detAdvanceToMainOf gPhDet ⟨1⟩) ⟨1⟩ detPhaseOut phBearId
  let gPhP0Exp := detAdvanceToMainOf gPhP1Out ⟨0⟩
  let gPhP1In := detAdvanceToMainOf gPhP0Exp ⟨1⟩
  let phasingOk :=
    !gPhLavIn.isDetained (gPhLavIn.object! phBearId) &&
    gPhDetIn.isDetained (gPhDetIn.object! phBearId) &&
    !gPhDetIn.canAttack (gPhDetIn.object! phBearId) &&
    !gPhP1In.isDetained (gPhP1In.object! phBearId) &&
    gPhP1In.canAttack (gPhP1In.object! phBearId)
  -- (c) Explicit CR 701.35a wording equivalence (including Dress Down immunity & turn-start expiry)!
  let gExp0 := addPermanent detMain detPingElf ⟨1⟩ ⟨1⟩
  let expElfId := (namedPermanent gExp0 "Ping Mana Elf Det Test").id
  let gExp1 := detCastTargetPerm gExp0 ⟨0⟩ detExplicitWording expElfId
  let gExpP1 := detEveryColor (detAdvanceToMainOf gExp1 ⟨1⟩) ⟨1⟩ 4
  let gExpDD := detCastTargetPerm gExpP1 ⟨0⟩ detDressDown expElfId
  let gExpP0Next := detAdvanceToStepOf gExpP1 ⟨0⟩ .upkeep
  let explicitEqOk :=
    !gExpP1.canAttack (gExpP1.object! expElfId) &&
    !gExpP1.canBlock (gExpP1.object! expElfId) (gExpP1.object! expElfId) &&
    detIsErr (gExpP1.apply ⟨1⟩ (.activate expElfId 0)) &&
    detIsErr (gExpP1.apply ⟨1⟩ (.tapForMana expElfId (.colored .green))) &&
    !gExpDD.canAttack (gExpDD.object! expElfId) &&
    gExpP0Next.canTapForPlainMana ⟨1⟩ (gExpP0Next.object! expElfId)
  -- (d) 3-player FFA:
  --     1. Archon / Justiciar targeting two different opponents' permanents
  --     2. CR 800.4m (official Gatherer ruling): P0 detains P2's creature on P0's turn, then P0 concedes
  --        during P1's turn -> P2's creature STAYS detained during P2's turn (does not expire immediately),
  --        then EXPIRES when turn order passes P0's skipped turn slot to P1's next turn!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0_3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents p0_3
  let p1_3 := opps3[0]!.id
  let p2_3 := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent g3p0 detBear p1_3 p1_3) detHasteVigilance p2_3 p2_3
  let b1_3 := (namedPermanent g3p1 "Detain Bear Test").id
  let b2_3 := (namedPermanent g3p1 "Haste Vigilant Det Test").id
  let g3pDet := detCastEtbUpToTargets g3p1 p0_3 detAzoriusJusticiar #[b1_3, b2_3]
  let g3pP1 := detAdvanceToMainOf g3pDet p1_3
  let g3pP0Leaves := mustApply g3pP1 p0_3 .concede
  let g3pP2 := detAdvanceToMainOf g3pP0Leaves p2_3
  let g3pP1Next := detAdvanceToMainOf g3pP2 p1_3
  let ffaOk :=
    g3pDet.isDetained (g3pDet.object! b1_3) &&
    g3pDet.isDetained (g3pDet.object! b2_3) &&
    !g3pP1.canAttack (g3pP1.object! b1_3) &&
    -- After P0 concedes on P1's turn, P2's creature is STILL detained during P2's turn (CR 800.4m)!
    g3pP0Leaves.isDetained (g3pP0Leaves.object! b2_3) &&
    g3pP2.isDetained (g3pP2.object! b2_3) &&
    !g3pP2.canAttack (g3pP2.object! b2_3) &&
    -- Once turn passes P0's skipped turn slot to P1's next turn, Detain expires!
    !g3pP1Next.isDetained (g3pP1Next.object! b2_3) &&
    !g3pP1Next.isDetained (g3pP1Next.object! b1_3)
  -- (e) Two-Headed Giant shared turns (CR 805.4 / 810.2) & joint blocking (CR 805.10 / 810.7):
  --     - Lavinia does NOT detain teammate's permanents (printed "your opponents" filter, CR 102.3)
  --     - Detaining opponent's creature prevents joint blocking against EITHER teammate
  --     - Detain by teammate P1 during Team 1's turn persists through Team 2's turn and
  --       expires when Team 1's next shared turn begins (first seat P0)!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let thgP0 := g2h0.activePlayer
  let thgMate := (g2h0.players.find? (fun pl => pl.id != thgP0 && g2h0.areTeammates thgP0 pl.id)).get!.id
  let thgOpp := (g2h0.livingOpponents thgP0)[0]!.id
  let g2h1 := addPermanent (addPermanent (addPermanent g2h0 detBear thgMate thgMate) detHasteVigilance thgOpp thgOpp) detBear thgP0 thgP0
  let thgMateBear := ((g2h1.permanentsOf thgMate).find? (·.name == "Detain Bear Test")).get!.id
  let thgOppCr := (namedPermanent g2h1 "Haste Vigilant Det Test").id
  let g2hLav := detCastToBf g2h1 thgP0 detLaviniaOfTheTenth
  let g2hOppTurn := detAdvanceToMainOf g2hLav thgOpp
  let g2hTeam1Next := detAdvanceToStepOf g2hOppTurn thgP0 .upkeep
  -- Also test teammate P1 detaining thgOppCr during Team 1's turn -> expires at Team 1's next shared turn (first seat thgP0)!
  let g2hMateDet := detCastTargetPerm g2h1 thgMate detInstantDetainAny thgOppCr
  let g2hMateOpp := detAdvanceToMainOf g2hMateDet thgOpp
  let g2hMateNext := detAdvanceToStepOf g2hMateOpp thgP0 .upkeep
  let twoHgOk :=
    !g2hLav.isDetained (g2hLav.object! thgMateBear) &&
    g2hLav.isDetained (g2hLav.object! thgOppCr) &&
    !g2hLav.canBlock (g2hLav.object! thgOppCr) (g2hLav.object! thgMateBear) &&
    g2hOppTurn.isDetained (g2hOppTurn.object! thgOppCr) &&
    !g2hOppTurn.canAttack (g2hOppTurn.object! thgOppCr) &&
    !g2hTeam1Next.isDetained (g2hTeam1Next.object! thgOppCr) &&
    g2hMateOpp.isDetained (g2hMateOpp.object! thgOppCr) &&
    !g2hMateNext.isDetained (g2hMateNext.object! thgOppCr)
  -- (f) CR 724 controlling another player's turn: P0 controls P1's turn and casts P1's Inaction
  --     Injunction targeting P0's Bear -> P1 is the spell's controller, so Detain expires at P1's next turn!
  let gCtrl0 := addPermanent detMain detBear ⟨0⟩ ⟨0⟩
  let ctrlBearId := (namedPermanent gCtrl0 "Detain Bear Test").id
  let gCtrlMS0 := addToHand (detEveryColor (addToHand (detEveryColor gCtrl0 ⟨1⟩ 6) detInactionInjunction ⟨1⟩) ⟨0⟩ 6) detControlTurn ⟨0⟩
  let msCid := (handCardNamed gCtrlMS0 ⟨0⟩ "Mindslaver Det Test").id
  let gCtrlMS1 := Idle.settle (mustApply (mustApply (mustApply gCtrlMS0 ⟨0⟩ (.cast msCid)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gCtrlP1 := detAdvanceToMainOf gCtrlMS1 ⟨1⟩
  let p1InjId := (handCardNamed gCtrlP1 ⟨1⟩ "Inaction Injunction").id
  -- P0 acts on behalf of P1 (CR 724) to cast P1's Inaction Injunction targeting P0's Bear
  let gCtrlCast := Idle.settle (mustApply (mustApply (mustApply gCtrlP1 ⟨0⟩ (.cast p1InjId)) ⟨0⟩ (.target (.permanent ctrlBearId))) ⟨0⟩ .pay) 40
  let gCtrlP0Turn := detAdvanceToMainOf gCtrlCast ⟨0⟩
  let gCtrlP1Next := detAdvanceToStepOf gCtrlP0Turn ⟨1⟩ .upkeep
  let ctrlTurnOk :=
    gCtrlCast.isDetained (gCtrlCast.object! ctrlBearId) &&
    gCtrlP0Turn.isDetained (gCtrlP0Turn.object! ctrlBearId) && -- P0's turn does NOT expire P1-controlled Detain!
    !gCtrlP0Turn.canAttack (gCtrlP0Turn.object! ctrlBearId) &&
    !gCtrlP1Next.isDetained (gCtrlP1Next.object! ctrlBearId)   -- Expires on P1's next turn!
  -- (g) Deterministic `Game.replayEvents` replay across Detain + turn-start expiry!
  let gRpEnd := detAdvanceToStepOf (detAdvanceToMainOf g1 ⟨1⟩) ⟨0⟩ .upkeep
  let replayed := g0.replayEvents (gRpEnd.events.extract g0.events.size gRpEnd.events.size)
  let replayOk :=
    !replayed.isDetained (replayed.object! elfId) &&
    !replayed.isDetained (replayed.object! dfcId) &&
    replayed.events.size == gRpEnd.events.size &&
    replayed.activeEffects == gRpEnd.activeEffects
  identityLayersOk && phasingOk && explicitEqOk && ffaOk && twoHgOk && ctrlTurnOk && replayOk

end Mtg.Engine.Tests.Detain
end
