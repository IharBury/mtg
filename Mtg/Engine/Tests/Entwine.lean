import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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

namespace Mtg.Engine.Tests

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

end Mtg.Engine.Tests
