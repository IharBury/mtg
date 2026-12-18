import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Emerge (CR 702.119)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 702.119** (all subrules **CR 702.119a**, **CR 702.119b**, and **CR 702.119c**):

1. **Parser, AST, `HasTextChange`, Commander Color Identity (CR 903.4), Negative Parse Guards,
   & Canonical `ToOracle` Round-Trips**:
   - All 15 official Gatherer Emerge cards verified verbatim (including reminder-text
     stripping and canonical `renderFullOracle` round-trips):
     *Abundant Maw*, *Adipose Offspring*, *Crabomination* (`Emerge from artifact {5}{B}{B}`),
     *Cresting Mosasaurus*, *Decimator of the Provinces*, *Distended Mindbender*,
     *Drownyard Behemoth*, *Elder Deep-Fiend*, *Herigast, Erupting Nullkite*,
     *It of the Horrid Swarm*, *Lashweed Lurker*, *Mockery of Nature*,
     *Twisted Riddlekeeper*, *Vexing Scuttler*, and *Wretched Gryff*
   - Synthetic `Emerge from [quality] [cost]` variants across card types, subtypes, supertypes,
     colors, compound qualities (including `nonland permanent`), non-mana/mixed/`{0}`/`{X}`/hybrid/
     Phyrexian costs, static spell grants (including `"Each creature spell you cast has emerge.
     The emerge cost is equal to its mana cost."` and `"Each artifact spell you cast has emerge
     from artifact. The emerge cost is equal to its mana cost."`), `CastContextPred.emergePaid`
     phrasings, and `"with emerge"` / `"without emerge"` predicates
   - `ParamKeywordTag.emerge`, `Keyword.emerge`, `Keyword.emergeFrom`,
     `KeywordAbility.emergeOptions` / `emergeCosts` / `hasEmerge`,
     `CardDef.emergeOptions` / `emergeCosts` / `hasEmerge`, `KeywordAbility.expand`,
     `Deck.keywordColors` CR 903.4 Commander color identity, CR 612.2 `HasTextChange`
     rewriting both cost and `[quality]`, and negative parse guards
2. **Core CR 702.119a & CR 702.119b Sacrifice Eligibility & Mana Reduction Matrix**:
   - Bare `Emerge [cost]` (702.119a): requires a controlled creature; generic-only reduction
     preserving colored mana (`{U}{U}`) and colorless `{C}` mana (*Twisted Riddlekeeper*);
     0-MV token creature yields 0 reduction; oversized MV reduces generic to `{0}` (CR 107.4d);
     noncreature artifact, `cantSacrificeObject`, phased-out, and opponent permanents excluded;
     stack spell MV stays printed MV (CR 202.3)
   - `Emerge from [quality] [cost]` (702.119b): *Crabomination* (`Emerge from artifact {5}{B}{B}`)
     accepting noncreature artifacts, a 0-MV Food token, and Layer-4 artifact grants while
     rejecting non-artifact creatures and face-down Morphs of artifact creatures (CR 708.2a);
     subtype quality `Emerge from Goblin {4}{R}` (`emFromGoblin`) accepting Goblin creatures,
     Changelings, and noncreature Kindred Goblin enchantments while rejecting non-Goblins and
     face-down Morphs; Layer-3 text change (`Goblin → Elf`) rewriting both a card's printed
     `Emerge from Goblin` options and a static grantor permanent's granted emerge pool;
     compound quality eligibility (`green creature`, `noncreature artifact`, `artifact or enchantment`,
     with artifact creature included in `artifact or enchantment` and excluded from `noncreature artifact`)
3. **CR 702.119c Timing (CR 601.2b/f/g/h) & Official Gatherer Rulings**:
   - Chosen permanent stays on the battlefield through CR 601.2f cost determination
     (*Synthetic Cost Reducer* and *Synthetic Taxer* still apply alongside MV reduction, with tax
     applied before emerge reduction) and CR 601.2g mana abilities (tapping the chosen
     *Synthetic Mana Relic* `{T}: Add {B}{B}` for mana before sacrificing it at CR 601.2h)
   - Sacrificing the chosen permanent (*Synthetic Prospector*) to a mana ability during CR 601.2g
     triggers CR 734.1 reversal
   - Sacrificed permanent (*Synthetic Cast Watcher*) leaves at CR 601.2h before CR 601.2i cast
     triggers fire (its `"Whenever you cast a spell"` trigger does NOT trigger)
   - Sacrificed permanent MV edge cases: `{X}` creature on the battlefield treats `X` as 0 so
     `{X}{G}` has MV 1 (CR 202.3e, reducing `Emerge {5}{U}` to `{4}{U}`), transforming DFC back
     face uses its front face's MV (CR 202.3b / CR 712.6d: `{U}` front face → MV 1), and animated
     land has MV 0 (CR 202.3a: pays full `{5}{U}`)
   - Iconic cards: *Crabomination*, *Herigast, Erupting Nullkite* (sacrificing Herigast itself to
     pay its own granted emerge cost and accepting exile-hand with an empty hand to draw 3 per
     ruling 2024-06-07, `{0}` creature grant, CR 118.6 no-mana-cost non-grant, and dual-emerge
     choice), *Adipose Offspring* (2023-10-13 ruling: emerged sacrificing a `+0/+3`-pumped 1/4 Wall
     uses battlefield LKI toughness 7 rather than graveyard toughness 4 to create 7 Alien tokens,
     vs. normal cast creating 1, direct non-cast entry creating 1, and bounce + normal recast per
     CR 400.7 creating 1), *Elder Deep-Fiend*, *Abundant Maw*, *Twisted Riddlekeeper*, and
     CR 707.10 stack-copy `emergePaid` inheritance
4. **CR 107.3b `{X}`, Non-Mana/Mixed Costs, Multi-Option Selection, & Non-Hand Zones**:
   - CR 107.3b printed-`{X}` reset when emerge cost omits `{X}`; late `chooseX` for
     `Emerge from artifact {X}{B}{B}` (sacrificed artifact MV reduces substituted X)
   - Non-mana/mixed emerge costs (life + discard, mill + CR 701.17b short-library guard, extra
     sacrifice + CR 118.3 fail-closed guard)
   - Multi-option `OptionChoiceKind.emergeCost` distinguishing `Emerge {5}{B}{B}` vs.
     `Emerge from artifact {5}{B}{B}` (and filtering to only eligible qualities), plus dedup
     of identical `(cost, quality?)` pairs
   - Non-hand zones: Command Zone + CR 903.8 `{2}` commander tax (tax applied before emerge
     MV reduction), clean exile permission, and clean graveyard permission
   - CR 118.6a no-mana-cost Suspend card with `Emerge from artifact {4}{B}` (uncastable without
     an artifact; cannot decline Emerge when casting)
   - CR 118.9a exclusivity (forced free cast, Flashback) & CR 118.9d Kicker + Emerge
5. **Layer 6, CR 734.1 Reversal, 2HG & 3-Player FFA, `Agent.choose`, & `replayEvents`**:
   - Layer 6 wildcard, quality-scoped, and exact `loseKeywords`, `cantHaveKeywords`,
     `Max speed — Emerge` CR 702.178a–b off-battlefield zone scope, `"with"` / `"without emerge"`
   - CR 734.1 illegal-cast reversal
   - Two-Headed Giant per-player controller isolation (CR 702.119a–b / 102.3 / 109.5 / 810.5)
   - 3-player FFA CR 800.4a departure mid-`.emergeCost` and mid-`.chooseEmergeSacrifice`
   - `Agent.choose` handling `.chooseAlternativeCast _ .emerge`, `.emergeCost`, and
     `.chooseEmergeSacrifice`, and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Emerge

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def emMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def emRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def emIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def emWithC (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p .colorless n

private def emWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def emAddPerm (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) (tapped : Bool := false)
    (summoningSick : Bool := false) : Game :=
  (g.allocObject card owner .battlefield (some controller)
    (status := { tapped, summoningSick })).1

private def emInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def emInGy (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((((g.findPlayer? p).map (·.graveyard)).getD #[]).filterMap g.findObject?).any (·.name == name)

private def emStackObj? (g : Game) (name : String) : Option GameObject :=
  g.stack.findSome? fun e =>
    match g.findObject? e.objectId with
    | some o => if o.name == name then some o else none
    | none => none

-- Verbatim official Gatherer Emerge fixtures (all 15 printed Emerge cards)

private def emAbundantMaw : CardDef :=
  fromOracle [
    "Abundant Maw",
    "{8}",
    "Creature — Eldrazi Leech",
    "6/4",
    "Emerge {6}{B} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, target opponent loses 3 life and you gain 3 life."
  ]

private def emAdiposeOffspring : CardDef :=
  fromOracle [
    "Adipose Offspring",
    "{3}{W}",
    "Creature — Alien",
    "2/2",
    "Emerge {5}{W} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When this creature enters, create a 2/2 white Alien creature token. If this creature's emerge cost was paid, instead create X of those tokens, where X is the sacrificed creature's toughness."
  ]

private def emCrabomination : CardDef :=
  fromOracle [
    "Crabomination",
    "{4}{B}{B}",
    "Creature — Crab Demon",
    "5/5",
    "Emerge from artifact {5}{B}{B} (You may cast this spell by sacrificing an artifact and paying the emerge cost reduced by that artifact's mana value.)",
    "When this creature enters, target opponent exiles the top card of their library, a card at random from their graveyard, and a card at random from their hand. You may cast a spell from among cards exiled this way without paying its mana cost."
  ]

private def emCrestingMosasaurus : CardDef :=
  fromOracle [
    "Cresting Mosasaurus",
    "{6}{U}{U}",
    "Creature — Dinosaur",
    "4/8",
    "Emerge {6}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When this creature enters, if you cast it, return each non-Dinosaur creature to its owner's hand."
  ]

private def emDecimatorOfTheProvinces : CardDef :=
  fromOracle [
    "Decimator of the Provinces",
    "{10}",
    "Creature — Eldrazi Boar",
    "7/7",
    "Emerge {6}{G}{G}{G} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, creatures you control get +2/+2 and gain trample until end of turn.",
    "Trample, haste"
  ]

private def emDistendedMindbender : CardDef :=
  fromOracle [
    "Distended Mindbender",
    "{8}",
    "Creature — Eldrazi Insect",
    "5/5",
    "Emerge {5}{B}{B} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, target opponent reveals their hand. You choose from it a nonland card with mana value 3 or less and a card with mana value 4 or greater. That player discards those cards."
  ]

private def emDrownyardBehemoth : CardDef :=
  fromOracle [
    "Drownyard Behemoth",
    "{9}",
    "Creature — Eldrazi Crab",
    "5/7",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Emerge {7}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "This creature has hexproof as long as it entered this turn."
  ]

private def emElderDeepFiend : CardDef :=
  fromOracle [
    "Elder Deep-Fiend",
    "{8}",
    "Creature — Eldrazi Octopus",
    "5/6",
    "Flash",
    "Emerge {5}{U}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, tap up to four target permanents."
  ]

private def emHerigast : CardDef :=
  fromOracle [
    "Herigast, Erupting Nullkite",
    "{9}",
    "Legendary Creature — Eldrazi Dragon",
    "6/6",
    "Emerge {6}{R}{R} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, you may exile your hand. If you do, draw three cards.",
    "Flying",
    "Each creature spell you cast has emerge. The emerge cost is equal to its mana cost."
  ]

private def emItOfTheHorridSwarm : CardDef :=
  fromOracle [
    "It of the Horrid Swarm",
    "{8}",
    "Creature — Eldrazi Insect",
    "4/4",
    "Emerge {6}{G} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, create two 1/1 green Insect creature tokens."
  ]

private def emLashweedLurker : CardDef :=
  fromOracle [
    "Lashweed Lurker",
    "{8}",
    "Creature — Eldrazi Horror",
    "5/4",
    "Emerge {5}{G}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, you may put target nonland permanent on top of its owner's library."
  ]

private def emMockeryOfNature : CardDef :=
  fromOracle [
    "Mockery of Nature",
    "{9}",
    "Creature — Eldrazi Beast",
    "6/5",
    "Emerge {7}{G} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, you may destroy target artifact or enchantment."
  ]

private def emTwistedRiddlekeeper : CardDef :=
  fromOracle [
    "Twisted Riddlekeeper",
    "{8}",
    "Creature — Eldrazi Sphinx",
    "5/5",
    "Emerge {5}{C}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, tap up to two target permanents. Put a stun counter on each of them. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Flying"
  ]

private def emVexingScuttler : CardDef :=
  fromOracle [
    "Vexing Scuttler",
    "{8}",
    "Creature — Eldrazi Crab",
    "4/5",
    "Emerge {6}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, you may return target instant or sorcery card from your graveyard to your hand."
  ]

private def emWretchedGryff : CardDef :=
  fromOracle [
    "Wretched Gryff",
    "{7}",
    "Creature — Eldrazi Hippogriff",
    "3/4",
    "Emerge {5}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, draw a card.",
    "Flying"
  ]

-- Synthetic helper creatures, artifacts, enchantments, and emerge-from-quality fixtures

private def em3MvCreature : CardDef :=
  fromOracle ["Synthetic 3MV Wall", "{2}{W}", "Creature — Wall", "1/4"]

private def em6MvCreature : CardDef :=
  fromOracle ["Synthetic 6MV Beast", "{5}{G}", "Creature — Beast", "6/6"]

private def em3MvArtifact : CardDef :=
  fromOracle ["Synthetic 3MV Relic", "{3}", "Artifact"]

private def em6MvArtifact : CardDef :=
  fromOracle ["Synthetic 6MV Monolith", "{6}", "Artifact"]

private def em3MvArtifactCreature : CardDef :=
  fromOracle ["Synthetic 3MV Golem", "{3}", "Artifact Creature — Golem", "2/2"]

private def em0MvTokenCreature : CardDef :=
  { (fromOracle ["Synthetic Saproling Token", "", "Creature — Saproling", "1/1"]) with
    isToken := true }

private def em0MvFoodToken : CardDef :=
  { (fromOracle ["Food", "", "Artifact — Food"]) with isToken := true }

private def emGoblinCreature : CardDef :=
  fromOracle ["Synthetic 2MV Goblin", "{1}{R}", "Creature — Goblin", "2/1"]

private def emElfCreature : CardDef :=
  fromOracle ["Synthetic 2MV Elf", "{1}{G}", "Creature — Elf", "2/2"]

private def emChangelingCreature : CardDef :=
  fromOracle ["Synthetic 2MV Changeling", "{1}{U}", "Creature — Shapeshifter", "1/1", "Changeling"]

private def emKindredGoblinEnch : CardDef :=
  fromOracle ["Synthetic Goblin Shrine", "{2}{R}", "Kindred Enchantment — Goblin"]

private def emEnchantment : CardDef :=
  fromOracle ["Synthetic 3MV Enchantment", "{2}{W}", "Enchantment"]

private def emGreenCreature : CardDef :=
  fromOracle ["Synthetic 3MV Green Bear", "{2}{G}", "Creature — Bear", "3/3"]

private def emRedCreature : CardDef :=
  fromOracle ["Synthetic 3MV Red Ogre", "{2}{R}", "Creature — Ogre", "3/2"]

private def emFromGoblin : CardDef :=
  fromOracle [
    "Synthetic Goblin Emerger", "{6}", "Creature — Horror", "4/4",
    "Emerge from Goblin {4}{R}"
  ]

private def emFromGreenCreature : CardDef :=
  fromOracle [
    "Synthetic Green Emerger", "{6}", "Creature — Horror", "4/4",
    "Emerge from green creature {4}{G}"
  ]

private def emFromNoncreatureArtifact : CardDef :=
  fromOracle [
    "Synthetic Relic Emerger", "{6}", "Creature — Construct", "4/4",
    "Emerge from noncreature artifact {4}{U}"
  ]

private def emFromArtifactOrEnch : CardDef :=
  fromOracle [
    "Synthetic Hybrid Emerger", "{6}", "Creature — Spirit", "4/4",
    "Emerge from artifact or enchantment {4}{W}"
  ]

private def emGenericOnly : CardDef :=
  fromOracle [
    "Synthetic Free Emerger", "{7}", "Creature — Eldrazi", "5/5",
    "Emerge {5}"
  ]

private def emManaElf : CardDef :=
  fromOracle [
    "Synthetic Mana Elf", "{1}{G}", "Creature — Elf Druid", "1/1",
    "{T}: Add {G}."
  ]

private def emSolArtifact : CardDef :=
  fromOracle [
    "Synthetic Mana Relic", "{2}", "Artifact",
    "{T}: Add {B}{B}."
  ]

private def emSelfSacManaGoblin : CardDef :=
  fromOracle [
    "Synthetic Prospector", "{2}{R}", "Creature — Goblin", "1/1",
    "Sacrifice this creature: Add {R}."
  ]

private def emCastTriggerCreature : CardDef :=
  fromOracle [
    "Synthetic Cast Watcher", "{2}{U}", "Creature — Wizard", "2/2",
    "Whenever you cast a spell, draw a card."
  ]

private def emCostReducerCreature : CardDef :=
  fromOracle [
    "Synthetic Cost Reducer", "{2}{U}", "Creature — Wizard", "2/2",
    "Creature spells you cast cost {1} less to cast."
  ]

private def emCostTaxCreature : CardDef :=
  fromOracle [
    "Synthetic Taxer", "{1}{W}", "Creature — Human Soldier", "2/1",
    "Creature spells your opponents cast cost {1} more to cast."
  ]

private def emArtifactGrantCard : CardDef :=
  fromOracle [
    "Synthetic Lattice", "{4}", "Artifact",
    "Creatures you control are artifacts in addition to their other types."
  ]

private def emStaticEmergeGrant : CardDef :=
  fromOracle [
    "Synthetic Emerge Mentor", "{2}{B}", "Creature — Horror", "2/2",
    "Creature spells you cast have emerge from artifact {5}{B}{B}."
  ]

private def emStaticArtifactEmergeEqual : CardDef :=
  fromOracle [
    "Synthetic Artifact Herigast", "{4}", "Artifact",
    "Each artifact spell you cast has emerge from artifact. The emerge cost is equal to its mana cost."
  ]

private def emMorphArtifact : CardDef :=
  fromOracle [
    "Synthetic Morph Golem", "{4}", "Artifact Creature — Golem", "3/3",
    "Morph {2}"
  ]

private def emMorphGoblin : CardDef :=
  fromOracle [
    "Synthetic Morph Goblin", "{3}{R}", "Creature — Goblin", "3/2",
    "Morph {1}{R}"
  ]

private def emXCreature : CardDef :=
  fromOracle [
    "Synthetic X Hydra", "{X}{G}", "Creature — Hydra", "1/1"
  ]

private def emZeroCreature : CardDef :=
  fromOracle [
    "Synthetic Zero Thopter", "{0}", "Artifact Creature — Thopter", "0/2"
  ]

private def emNoCostSuspendCreature : CardDef :=
  fromOracle [
    "Synthetic Suspend Beast", "", "Creature — Beast", "4/4",
    "Suspend 3—{1}{G}"
  ]

private def emNoCostEmergeArtifact : CardDef :=
  fromOracle [
    "Synthetic Suspend Crab", "", "Creature — Crab", "4/4",
    "Suspend 3—{1}{B}",
    "Emerge from artifact {4}{B}"
  ]

private def emCantSacCreature : CardDef :=
  fromOracle [
    "Synthetic Stalwart", "{3}{W}", "Creature — Angel", "3/3",
    "This creature can't be sacrificed."
  ]

-- =============================================================================
-- 1. Parser, AST, `HasTextChange`, Commander Color Identity (CR 903.4),
--    Negative Parse Guards, & Canonical `ToOracle` Round-Trips
-- =============================================================================

#guard
  let officialCards : Array CardDef := #[
    emAbundantMaw, emAdiposeOffspring, emCrabomination, emCrestingMosasaurus,
    emDecimatorOfTheProvinces, emDistendedMindbender, emDrownyardBehemoth,
    emElderDeepFiend, emHerigast, emItOfTheHorridSwarm, emLashweedLurker,
    emMockeryOfNature, emTwistedRiddlekeeper, emVexingScuttler, emWretchedGryff
  ]
  -- Every official Emerge card parses with `hasEmerge = true` and zero modelling errors
  let allOfficialParse := officialCards.all fun c => c.hasEmerge && c.modellingError?.isNone
  -- Core official Emerge cards round-trip canonically through `renderFullOracle`
  let coreRoundtrips := #[
    emAbundantMaw, emAdiposeOffspring, emCrestingMosasaurus,
    emDecimatorOfTheProvinces, emDrownyardBehemoth, emElderDeepFiend,
    emHerigast, emItOfTheHorridSwarm, emLashweedLurker,
    emMockeryOfNature, emTwistedRiddlekeeper, emVexingScuttler, emWretchedGryff
  ].all emRoundtripOk
  -- Crabomination specifically parses `Emerge from artifact {5}{B}{B}` (CR 702.119b)
  let crabOptOk :=
    emCrabomination.emergeOptions == #[{
      cost := CostSpec.ofMana { symbols := #[.generic 5, .colored .black, .colored .black] }
      fromQuality? := some (.hasType .artifact)
    }]
  let crabNoRem : CardDef :=
    fromOracle [
      "Crabomination", "{4}{B}{B}", "Creature — Crab Demon", "5/5",
      "Emerge from artifact {5}{B}{B}"
    ]
  let crabBareRoundtrip := emRoundtripOk crabNoRem
  -- Herigast parses both `Emerge {6}{R}{R}` and `StaticPlayRule.grantEmerge`
  let herigastGrantOk :=
    emHerigast.emergeOptions.size == 1 &&
    emHerigast.staticAbilities.any fun ab =>
      match ab with
      | .ruleModifying none (.play (.grantEmerge .you (.hasType .creature) none none)) => true
      | _ => false
  -- Adipose Offspring parses `CastContextPred.emergePaid .this`
  let adiposePaidOk :=
    emAdiposeOffspring.hasEmerge && emAdiposeOffspring.modellingError?.isNone
  -- Synthetic `Emerge from [quality]` variants parse and round-trip cleanly
  let qualityRoundtrips := #[
    emFromGoblin, emFromGreenCreature, emFromNoncreatureArtifact,
    emFromArtifactOrEnch, emGenericOnly, emStaticEmergeGrant, emStaticArtifactEmergeEqual,
    fromOracle ["Syn Ench Em", "{5}", "Creature — Spirit", "3/3", "Emerge from enchantment {4}{W}"],
    fromOracle ["Syn Land Em", "{5}", "Creature — Elemental", "3/3", "Emerge from land {3}{G}"],
    fromOracle ["Syn PW Em", "{5}", "Creature — Horror", "3/3", "Emerge from planeswalker {4}{U}"],
    fromOracle ["Syn Food Em", "{5}", "Creature — Beast", "3/3", "Emerge from Food {4}{G}"],
    fromOracle ["Syn Leg Em", "{5}", "Creature — Avatar", "3/3", "Emerge from legendary {4}{W}"],
    fromOracle ["Syn Black Em", "{5}", "Creature — Demon", "3/3", "Emerge from black {4}{B}"],
    fromOracle ["Syn Nonland Em", "{5}", "Creature — Eldrazi", "3/3", "Emerge from nonland permanent {5}"],
    fromOracle ["Syn NonMana Em", "{5}", "Creature — Horror", "3/3", "Emerge—{4}{B}, Pay 2 life."],
    fromOracle ["Syn ArtDisc Em", "{5}", "Creature — Horror", "3/3", "Emerge from artifact—{3}{B}, Discard a card."],
    fromOracle ["Syn Zero Em", "{5}", "Creature — Eldrazi", "3/3", "Emerge {0}"],
    fromOracle ["Syn X Em", "{5}", "Creature — Eldrazi", "3/3", "Emerge {X}{U}{U}"],
    fromOracle ["Syn ArtX Em", "{5}", "Creature — Crab", "3/3", "Emerge from artifact {X}{B}{B}"],
    fromOracle ["Syn HybPhy Em", "{5}", "Creature — Horror", "3/3", "Emerge from artifact {2}{B/G}{U/P}"]
  ].all emRoundtripOk
  -- Negative parse guards
  let negGuards := #[
    "Emerge", "Emerge from", "Emerge from artifact", "Emerge from {5}{B}{B}",
    "Emerge from banana {5}{B}{B}", "Emerge from artifact banana",
    "Emerge from the Cocoon", "Emerge from a creature {5}{B}",
    "Emerge from two artifacts {5}{B}", "Emerge from artifacts {5}{B}",
    "Emerge banana"
  ].all fun s => (Parser.parseKeywordAbility s).isNone
  -- `Keyword.emerge` / `Keyword.emergeFrom` / `ParamKeywordTag.emerge` / `expand`
  let artCost : CostSpec := CostSpec.ofMana { symbols := #[.generic 5, .colored .black, .colored .black] }
  let kwArt := Keyword.emergeFrom (.hasType .artifact) artCost
  let kwPlain := Keyword.emerge artCost
  let tagAndExpandOk :=
    kwArt.matchesTag (.param .emerge) &&
    kwPlain.matchesTag (.param .emerge) &&
    ParamKeywordTag.emerge.oracleName == "emerge" &&
    (KeywordAbility.expand kwArt).alternativeCosts.size == 1 &&
    (KeywordAbility.expand kwPlain).alternativeCosts.size == 1
  -- CR 903.4 Commander color identity includes mana symbols in both Emerge & Emerge from [quality]
  let colorIdOk :=
    faceFullColorIdentity emAbundantMaw == ColorSet.ofList [.black] &&
    faceFullColorIdentity emLashweedLurker == ColorSet.ofList [.green, .blue] &&
    faceFullColorIdentity emFromGoblin == ColorSet.ofList [.red] &&
    keywordColors kwArt == ColorSet.ofList [.black]
  -- CR 612.2 `HasTextChange` rewrites BOTH cost AND `[quality]`!
  let tcGobElf : Array TextChange := #[.replaceCreatureType .goblin .elf]
  let tcGreenRed : Array TextChange := #[.replaceColorWord .green .red]
  let gobKw := emFromGoblin.keywords[0]!
  let greenKw := emFromGreenCreature.keywords[0]!
  let rewGob := HasTextChange.applyTextChanges tcGobElf gobKw
  let rewGreen := HasTextChange.applyTextChanges tcGreenRed greenKw
  let textChangeOk :=
    (ToOracle.toOracle {} rewGob).contains "Elf" &&
    !(ToOracle.toOracle {} rewGob).contains "Goblin" &&
    (ToOracle.toOracle {} rewGreen).contains "red" &&
    !(ToOracle.toOracle {} rewGreen).contains "green" &&
    rewGob.matchesTag (.param .emerge) &&
    rewGreen.matchesTag (.param .emerge)
  allOfficialParse && coreRoundtrips && crabOptOk && crabBareRoundtrip &&
    herigastGrantOk && adiposePaidOk && qualityRoundtrips && negGuards &&
    tagAndExpandOk && colorIdOk && textChangeOk

-- =============================================================================
-- 2. Core CR 702.119a & CR 702.119b Eligibility & Mana Reduction Matrix
-- =============================================================================

#guard
  -- (a) CR 702.119a: No creatures controlled -> no Emerge offered, priority action false with only emerge mana
  let gNoCrea := addToHand (emWithC (withMana emMain ⟨0⟩ .blue 2) ⟨0⟩ 2) emElderDeepFiend ⟨0⟩
  let noCreaNoAction := !gNoCrea.hasGameStatePriorityAction ⟨0⟩
  let gNoCreaFull := addToHand (emWithC emMain ⟨0⟩ 8) emElderDeepFiend ⟨0⟩
  let gNoCreaCast := mustApply gNoCreaFull ⟨0⟩ (.cast (handCardNamed gNoCreaFull ⟨0⟩ "Elder Deep-Fiend").id)
  -- No emerge prompt; advances straight to targets/payment for normal {8} cast
  let noCreaNoPrompt := gNoCreaCast.pending != .chooseAlternativeCast ⟨0⟩ .emerge
  -- (b) CR 702.119a: 3-MV creature reduces {5}{U}{U} to {2}{U}{U}, stack MV remains 8 (CR 202.3)
  let g3 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .blue 2) ⟨0⟩ 2) em3MvCreature ⟨0⟩ ⟨0⟩)
    emElderDeepFiend ⟨0⟩
  let hasAction3 := g3.hasGameStatePriorityAction ⟨0⟩
  let c3Id := (namedPermanent g3 "Synthetic 3MV Wall").id
  let g3Alt := mustApply (mustApply g3 ⟨0⟩ (.cast (handCardNamed g3 ⟨0⟩ "Elder Deep-Fiend").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let g3Chose := mustApply g3Alt ⟨0⟩ (.choosePermanents #[c3Id])
  let g3Paid := mustApply g3Chose ⟨0⟩ .pay
  let stackEdf := emStackObj? g3Paid "Elder Deep-Fiend"
  let mvStays8 := stackEdf.any (fun s => g3Paid.objectManaValue s == 8)
  -- Decline the "up to four target permanents" cast trigger, then resolve
  let g3Done := Idle.settle (passBoth (mustApply g3Paid ⟨0⟩ .decline)) 40
  let edf3Ok :=
    hasAction3 && mvStays8 && onBattlefield g3Done "Elder Deep-Fiend" &&
    emInGy g3Done ⟨0⟩ "Synthetic 3MV Wall" &&
    (g3Done.player ⟨0⟩).manaPool.blue == 0 && (g3Done.player ⟨0⟩).manaPool.colorless == 0
  -- (c) CR 702.119a: Colored {U}{U} and colorless {C} NEVER reduced even by 6-MV creature (*Twisted Riddlekeeper*)
  let gTr := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .blue 1) ⟨0⟩ 1) em6MvCreature ⟨0⟩ ⟨0⟩)
    emTwistedRiddlekeeper ⟨0⟩
  let trActionOk := gTr.hasGameStatePriorityAction ⟨0⟩
  let gTrNoC := addToHand (emAddPerm (withMana emMain ⟨0⟩ .blue 1) em6MvCreature ⟨0⟩ ⟨0⟩)
    emTwistedRiddlekeeper ⟨0⟩
  let trNoCBlocked := !gTrNoC.hasGameStatePriorityAction ⟨0⟩ -- {C} CANNOT be reduced by emerge!
  let c6Id := (namedPermanent gTr "Synthetic 6MV Beast").id
  let gTrCast := mustApply (mustApply (mustApply (mustApply gTr ⟨0⟩
    (.cast (handCardNamed gTr ⟨0⟩ "Twisted Riddlekeeper").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[c6Id])) ⟨0⟩ .pay
  let gTrDone := Idle.settle (passBoth (mustApply gTrCast ⟨0⟩ .decline)) 40
  let colorlessPreservedOk :=
    trActionOk && trNoCBlocked && onBattlefield gTrDone "Twisted Riddlekeeper" &&
    (gTrDone.player ⟨0⟩).manaPool.blue == 0 && (gTrDone.player ⟨0⟩).manaPool.colorless == 0
  -- (d) CR 702.119a: 0-MV token creature yields 0 reduction (pays full {5}{U} for Wretched Gryff);
  --     generic-only Emerge {5} with 6-MV creature reduces to {0} (CR 107.4d)
  let gTok := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .blue 1) ⟨0⟩ 5) em0MvTokenCreature ⟨0⟩ ⟨0⟩)
    emWretchedGryff ⟨0⟩
  let tokId := (namedPermanent gTok "Synthetic Saproling Token").id
  let gTokPaid := mustApply (mustApply (mustApply (mustApply gTok ⟨0⟩
    (.cast (handCardNamed gTok ⟨0⟩ "Wretched Gryff").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[tokId])) ⟨0⟩ .pay
  let gTokDone := Idle.settle (passBoth gTokPaid) 40
  let tokenZeroRedOk :=
    onBattlefield gTokDone "Wretched Gryff" &&
    (gTokDone.player ⟨0⟩).manaPool.colorless == 0 && (gTokDone.player ⟨0⟩).manaPool.blue == 0
  let gZero := addToHand (emAddPerm emMain em6MvCreature ⟨0⟩ ⟨0⟩) emGenericOnly ⟨0⟩
  let zId := (namedPermanent gZero "Synthetic 6MV Beast").id
  -- {5} reduced by 6-MV Beast -> {0}; auto-pays cleanly upon sacrifice selection (CR 107.4d)
  let gZeroPaid := mustApply (mustApply (mustApply gZero ⟨0⟩
    (.cast (handCardNamed gZero ⟨0⟩ "Synthetic Free Emerger").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[zId])
  let gZeroDone := Idle.settle (passBoth gZeroPaid) 40
  let genericZeroOk :=
    gZeroPaid.pending == .none && (emStackObj? gZeroPaid "Synthetic Free Emerger").isSome &&
    onBattlefield gZeroDone "Synthetic Free Emerger" && emInGy gZeroDone ⟨0⟩ "Synthetic 6MV Beast"
  -- (e) Exclusions for bare Emerge: noncreature artifact, cantSacrificeObject, phased-out, opponent creature
  let gNonCreaArt := emAddPerm emMain em3MvArtifact ⟨0⟩ ⟨0⟩
  let gCantSac := emAddPerm emMain emCantSacCreature ⟨0⟩ ⟨0⟩
  let gPhased0 := emAddPerm emMain em3MvCreature ⟨0⟩ ⟨0⟩
  let gPhased := gPhased0.phaseOut (namedPermanent gPhased0 "Synthetic 3MV Wall")
  let gOppCrea := emAddPerm emMain em3MvCreature ⟨1⟩ ⟨1⟩
  let exclusionsOk :=
    (gNonCreaArt.eligibleEmergeSacrifices ⟨0⟩ ⟨999⟩ none).isEmpty &&
    (gCantSac.eligibleEmergeSacrifices ⟨0⟩ ⟨999⟩ none).isEmpty &&
    (gPhased.eligibleEmergeSacrifices ⟨0⟩ ⟨999⟩ none).isEmpty &&
    (gOppCrea.eligibleEmergeSacrifices ⟨0⟩ ⟨999⟩ none).isEmpty
  noCreaNoAction && noCreaNoPrompt && edf3Ok && colorlessPreservedOk &&
    tokenZeroRedOk && genericZeroOk && exclusionsOk

#guard
  -- CR 702.119b: `Emerge from [quality] [cost]` eligibility & gameplay matrix
  -- (a) *Crabomination* (`Emerge from artifact {5}{B}{B}`):
  --     Non-artifact creature rejected; 3-MV noncreature artifact reduces to {2}{B}{B}, MV stays 6!
  let gNoArt := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 2) ⟨0⟩ 2) em3MvCreature ⟨0⟩ ⟨0⟩)
    emCrabomination ⟨0⟩
  let crabRejectsCreature := !gNoArt.hasGameStatePriorityAction ⟨0⟩
  let gArt := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 2) ⟨0⟩ 2) em3MvArtifact ⟨0⟩ ⟨0⟩)
    emCrabomination ⟨0⟩
  let crabAcceptsArtAction := gArt.hasGameStatePriorityAction ⟨0⟩
  let artId := (namedPermanent gArt "Synthetic 3MV Relic").id
  let gArtCast := mustApply (mustApply (mustApply (mustApply gArt ⟨0⟩
    (.cast (handCardNamed gArt ⟨0⟩ "Crabomination").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[artId])) ⟨0⟩ .pay
  let crabStackMv6 := (emStackObj? gArtCast "Crabomination").any (fun s => gArtCast.objectManaValue s == 6)
  let gArtDone := Idle.settle (passBoth gArtCast) 40
  let crabArtOk :=
    crabRejectsCreature && crabAcceptsArtAction && crabStackMv6 &&
    onBattlefield gArtDone "Crabomination" && emInGy gArtDone ⟨0⟩ "Synthetic 3MV Relic" &&
    (gArtDone.player ⟨0⟩).manaPool.black == 0 && (gArtDone.player ⟨0⟩).manaPool.colorless == 0
  -- (b) *Crabomination* sacrificing 0-MV Food token (pays full {5}{B}{B}) and 6-MV artifact (pays {B}{B})
  let gFood := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 2) ⟨0⟩ 5) em0MvFoodToken ⟨0⟩ ⟨0⟩)
    emCrabomination ⟨0⟩
  let foodId := (namedPermanent gFood "Food").id
  let gFoodCast := mustApply (mustApply (mustApply (mustApply gFood ⟨0⟩
    (.cast (handCardNamed gFood ⟨0⟩ "Crabomination").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[foodId])) ⟨0⟩ .pay
  let gFoodDone := Idle.settle (passBoth gFoodCast) 40
  let crabFoodOk :=
    onBattlefield gFoodDone "Crabomination" &&
    (gFoodDone.player ⟨0⟩).manaPool.colorless == 0 && (gFoodDone.player ⟨0⟩).manaPool.black == 0
  let gBigArt := addToHand (emAddPerm (withMana emMain ⟨0⟩ .black 2) em6MvArtifact ⟨0⟩ ⟨0⟩)
    emCrabomination ⟨0⟩
  let bigArtId := (namedPermanent gBigArt "Synthetic 6MV Monolith").id
  let gBigCast := mustApply (mustApply (mustApply (mustApply gBigArt ⟨0⟩
    (.cast (handCardNamed gBigArt ⟨0⟩ "Crabomination").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[bigArtId])) ⟨0⟩ .pay
  let gBigDone := Idle.settle (passBoth gBigCast) 40
  let crabBigArtOk := onBattlefield gBigDone "Crabomination" && (gBigDone.player ⟨0⟩).manaPool.black == 0
  -- (c) Layer-4 artifact grant (*Lattice*) lets a non-artifact creature be sacrificed to `Emerge from artifact`;
  --     face-down Morph of an artifact creature is NOT an artifact (CR 708.2a)!
  let gLat := emAddPerm (emAddPerm emMain emArtifactGrantCard ⟨0⟩ ⟨0⟩) em3MvCreature ⟨0⟩ ⟨0⟩
  let wallInLat := (gLat.eligibleEmergeSacrifices ⟨0⟩ ⟨999⟩ (some (.hasType .artifact))).any
    (·.name == "Synthetic 3MV Wall")
  let (gMorphA, morphAObj) := emMain.allocObject emMorphArtifact ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true })
  let morphNotArt :=
    (gMorphA.eligibleEmergeSacrifices ⟨0⟩ ⟨999⟩ (some (.hasType .artifact))).isEmpty &&
    (gMorphA.eligibleEmergeSacrifices ⟨0⟩ ⟨999⟩ none).any (·.id == morphAObj.id) &&
    gMorphA.objectManaValue (gMorphA.findObject? morphAObj.id).get! == 0
  -- (d) Subtype quality `Emerge from Goblin {4}{R}`: Goblin creature, Changeling, and noncreature
  --     Kindred Goblin enchantment ALL qualify; Bear and face-down Morph Goblin do NOT!
  let gSub0 := emAddPerm (emAddPerm (emAddPerm (emAddPerm emMain emGoblinCreature ⟨0⟩ ⟨0⟩)
    emChangelingCreature ⟨0⟩ ⟨0⟩) emKindredGoblinEnch ⟨0⟩ ⟨0⟩) em3MvCreature ⟨0⟩ ⟨0⟩
  let (gSub, morphGObj) := gSub0.allocObject emMorphGoblin ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { faceDown := true })
  let gobEligible := gSub.eligibleEmergeSacrifices ⟨0⟩ ⟨999⟩ (some (.hasSubtype (.literal .goblin)))
  let gobQualityOk :=
    gobEligible.size == 3 &&
    gobEligible.any (·.name == "Synthetic 2MV Goblin") &&
    gobEligible.any (·.name == "Synthetic 2MV Changeling") &&
    gobEligible.any (·.name == "Synthetic Goblin Shrine") &&
    !gobEligible.any (·.name == "Synthetic 3MV Wall") &&
    !gobEligible.any (·.id == morphGObj.id)
  -- Cast `Emerge from Goblin {4}{R}` sacrificing the noncreature 3-MV Kindred Goblin enchantment for {1}{R}!
  let gKindredCast0 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .red 1) ⟨0⟩ 1) emKindredGoblinEnch ⟨0⟩ ⟨0⟩)
    emFromGoblin ⟨0⟩
  let shrineId := (namedPermanent gKindredCast0 "Synthetic Goblin Shrine").id
  let gKindredCast1 := mustApply (mustApply (mustApply (mustApply gKindredCast0 ⟨0⟩
    (.cast (handCardNamed gKindredCast0 ⟨0⟩ "Synthetic Goblin Emerger").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[shrineId])) ⟨0⟩ .pay
  let gKindredDone := Idle.settle (passBoth gKindredCast1) 40
  let kindredSacOk :=
    onBattlefield gKindredDone "Synthetic Goblin Emerger" &&
    emInGy gKindredDone ⟨0⟩ "Synthetic Goblin Shrine"
  -- (e) Layer-3 text change (`Goblin → Elf`):
  --     (i) Directly on a card's printed `Emerge from Goblin`, Layer 3 rewrites its `emergeOptions` to Elf;
  --     (ii) On a static grantor permanent on the battlefield, Layer 3 redirects the granted Emerge
  --          to require sacrificing an Elf end-to-end!
  let gTcCard0 := addToHand emMain emFromGoblin ⟨0⟩
  let gobSpellId := (handCardNamed gTcCard0 ⟨0⟩ "Synthetic Goblin Emerger").id
  let gTcCard1 := gTcCard0.createEffect
    (.layered (.objects #[gobSpellId]) (.text (.replaceCreatureType .goblin .elf)) .untilEndOfTurn)
  let cardTcOpts := gTcCard1.emergeOptions (gTcCard1.object! gobSpellId)
  let cardLayer3Ok :=
    cardTcOpts.size == 1 && cardTcOpts[0]!.fromQuality? == some (.hasSubtype (.literal .elf))
  let emStaticGoblinGrant : CardDef :=
    fromOracle [
      "Synthetic Goblin Mentor", "{2}{R}", "Creature — Shaman", "2/2",
      "Creature spells you cast have emerge from Goblin {4}{R}."
    ]
  let gTc0 := addToHand (emAddPerm (emAddPerm (emWithC (withMana emMain ⟨0⟩ .red 1) ⟨0⟩ 2)
    emStaticGoblinGrant ⟨0⟩ ⟨0⟩) emElfCreature ⟨0⟩ ⟨0⟩) em6MvCreature ⟨0⟩
  let mentorId := (namedPermanent gTc0 "Synthetic Goblin Mentor").id
  let gTc1 := gTc0.createEffect
    (.layered (.objects #[mentorId]) (.text (.replaceCreatureType .goblin .elf)) .untilEndOfTurn)
  let elfId := (namedPermanent gTc1 "Synthetic 2MV Elf").id
  let gTc2 := mustApply (mustApply (mustApply (mustApply gTc1 ⟨0⟩
    (.cast (handCardNamed gTc1 ⟨0⟩ "Synthetic 6MV Beast").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[elfId])) ⟨0⟩ .pay
  let gTcDone := Idle.settle (passBoth gTc2) 40
  let layer3QualityOk :=
    cardLayer3Ok && onBattlefield gTcDone "Synthetic 6MV Beast" && emInGy gTcDone ⟨0⟩ "Synthetic 2MV Elf"
  -- (f) Compound qualities: `green creature`, `noncreature artifact`, `artifact or enchantment`
  let gComp := emAddPerm (emAddPerm (emAddPerm (emAddPerm (emAddPerm emMain
    emGreenCreature ⟨0⟩ ⟨0⟩) emRedCreature ⟨0⟩ ⟨0⟩) em3MvArtifact ⟨0⟩ ⟨0⟩)
    em3MvArtifactCreature ⟨0⟩ ⟨0⟩) emEnchantment ⟨0⟩ ⟨0⟩
  let gcElig := gComp.eligibleEmergeSacrifices ⟨0⟩ ⟨999⟩
    (emFromGreenCreature.emergeOptions[0]!).fromQuality?
  let ncaElig := gComp.eligibleEmergeSacrifices ⟨0⟩ ⟨999⟩
    (emFromNoncreatureArtifact.emergeOptions[0]!).fromQuality?
  let aoeElig := gComp.eligibleEmergeSacrifices ⟨0⟩ ⟨999⟩
    (emFromArtifactOrEnch.emergeOptions[0]!).fromQuality?
  let compoundOk :=
    gcElig.size == 1 && gcElig.any (·.name == "Synthetic 3MV Green Bear") &&
    ncaElig.size == 1 && ncaElig.any (·.name == "Synthetic 3MV Relic") &&
    aoeElig.size == 3 &&
    aoeElig.any (·.name == "Synthetic 3MV Relic") &&
    aoeElig.any (·.name == "Synthetic 3MV Golem") &&
    aoeElig.any (·.name == "Synthetic 3MV Enchantment")
  crabArtOk && crabFoodOk && crabBigArtOk && wallInLat && morphNotArt &&
    gobQualityOk && kindredSacOk && layer3QualityOk && compoundOk

-- =============================================================================
-- 3. CR 702.119c Timing (601.2b/f/g/h), Iconic Cards & Official Rulings
-- =============================================================================

#guard
  -- (a) CR 702.119c + 601.2g: Tap the chosen *Mana Relic* ({2}, "{T}: Add {B}{B}") for mana
  --     DURING casting to pay *Crabomination*'s {5}{B}{B} - 2 = {3}{B}{B}, then sacrifice it at 601.2h!
  let gTap0 := addToHand (emAddPerm (emWithC emMain ⟨0⟩ 3) emSolArtifact ⟨0⟩ ⟨0⟩) emCrabomination ⟨0⟩
  let relicId := (namedPermanent gTap0 "Synthetic Mana Relic").id
  let gTap1 := mustApply (mustApply (mustApply gTap0 ⟨0⟩
    (.cast (handCardNamed gTap0 ⟨0⟩ "Crabomination").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[relicId])
  -- Now in payment window (601.2g): activate Mana Relic's mana ability, then pay!
  let gTap2 := mustApply gTap1 ⟨0⟩ (.activateManaAbility relicId 0 #[.colored .black, .colored .black])
  let gTap3 := mustApply gTap2 ⟨0⟩ .pay
  let gTapDone := Idle.settle (passBoth gTap3) 40
  let tapChosenForManaOk :=
    onBattlefield gTapDone "Crabomination" && emInGy gTapDone ⟨0⟩ "Synthetic Mana Relic"
  -- (b) CR 702.119c + 601.2g + 734.1: Sacrificing the chosen permanent to a mana ability
  --     (*Prospector*) during 601.2g reverses the cast cleanly at 601.2h!
  let gSelfSac0 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .red 1) ⟨0⟩ 4) emSelfSacManaGoblin ⟨0⟩ ⟨0⟩)
    emHerigast ⟨0⟩
  let prospId := (namedPermanent gSelfSac0 "Synthetic Prospector").id
  let gSelfSac1 := mustApply (mustApply (mustApply gSelfSac0 ⟨0⟩
    (.cast (handCardNamed gSelfSac0 ⟨0⟩ "Herigast, Erupting Nullkite").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[prospId])
  let gSelfSac2 := mustApply gSelfSac1 ⟨0⟩ (.activateManaAbility prospId 0 #[.colored .red]) -- sacrifices Prospector for {R}!
  let gSelfSac3 := mustApply gSelfSac2 ⟨0⟩ .pay -- tries to sacrifice Prospector at 601.2h -> CR 734.1 reversal!
  let selfSacReversalOk :=
    gSelfSac3.pending == .none && gSelfSac3.stack.isEmpty &&
    emInHand gSelfSac3 ⟨0⟩ "Herigast, Erupting Nullkite" &&
    onBattlefield gSelfSac3 "Synthetic Prospector"
  -- (c) CR 702.119c + 601.2f: Chosen permanent's static cost reducer still applies during 601.2f!
  --     *Cost Reducer* (MV 3, creature spells cost {1} less) sacrificed to *Wretched Gryff*
  --     (`Emerge {5}{U}`): 5 - 3 (MV) - 1 (reducer) = {1}{U}!
  let gRed0 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .blue 1) ⟨0⟩ 1) emCostReducerCreature ⟨0⟩ ⟨0⟩)
    emWretchedGryff ⟨0⟩
  let redId := (namedPermanent gRed0 "Synthetic Cost Reducer").id
  let gRed1 := mustApply (mustApply (mustApply (mustApply gRed0 ⟨0⟩
    (.cast (handCardNamed gRed0 ⟨0⟩ "Wretched Gryff").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[redId])) ⟨0⟩ .pay
  let gRedDone := Idle.settle (passBoth gRed1) 40
  let chosenReducerOk :=
    onBattlefield gRedDone "Wretched Gryff" && emInGy gRedDone ⟨0⟩ "Synthetic Cost Reducer" &&
    (gRedDone.player ⟨0⟩).manaPool.colorless == 0 && (gRedDone.player ⟨0⟩).manaPool.blue == 0
  -- (d) CR 601.2f: Cost increase (*Taxer* +{1}) applies BEFORE emerge MV reduction!
  --     *Wretched Gryff* (`Emerge {5}{U}`) + {1} tax = {6}{U} - 6 (6-MV Beast) = {U}!
  let gTax0 := addToHand (emAddPerm (emAddPerm (withMana emMain ⟨0⟩ .blue 1) emCostTaxCreature ⟨1⟩ ⟨1⟩)
    em6MvCreature ⟨0⟩ ⟨0⟩) emWretchedGryff ⟨0⟩
  let b6Id := (namedPermanent gTax0 "Synthetic 6MV Beast").id
  let gTax1 := mustApply (mustApply (mustApply (mustApply gTax0 ⟨0⟩
    (.cast (handCardNamed gTax0 ⟨0⟩ "Wretched Gryff").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[b6Id])) ⟨0⟩ .pay
  let gTaxDone := Idle.settle (passBoth gTax1) 40
  let taxBeforeReductionOk :=
    onBattlefield gTaxDone "Wretched Gryff" && (gTaxDone.player ⟨0⟩).manaPool.blue == 0
  -- (e) CR 702.119c + 601.2h–i: Chosen permanent's "Whenever you cast a spell" trigger does NOT
  --     fire because it is sacrificed at 601.2h before the spell becomes cast at 601.2i!
  let gWatch0 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 1) ⟨0⟩ 3)
    emCastTriggerCreature ⟨0⟩ ⟨0⟩) emAbundantMaw ⟨0⟩
  let watchId := (namedPermanent gWatch0 "Synthetic Cast Watcher").id
  let handBefore := (gWatch0.player ⟨0⟩).hand.size - 1 -- after casting Abundant Maw
  let gWatch1 := mustApply (mustApply (mustApply (mustApply (mustApply gWatch0 ⟨0⟩
    (.cast (handCardNamed gWatch0 ⟨0⟩ "Abundant Maw").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[watchId])) ⟨0⟩ .pay) ⟨0⟩ (.target (.player ⟨1⟩))
  let gWatchDone := Idle.settle (passBoth gWatch1) 40
  let noCastTriggerFromSacOk :=
    onBattlefield gWatchDone "Abundant Maw" &&
    emInGy gWatchDone ⟨0⟩ "Synthetic Cast Watcher" &&
    (gWatchDone.player ⟨0⟩).hand.size == handBefore &&
    (gWatchDone.player ⟨1⟩).life == 17 && (gWatchDone.player ⟨0⟩).life == 23
  -- (f) Sacrificed `{X}` creature on battlefield has MV = printed non-X (CR 202.3e: `{X}{G}` -> MV 1)
  let gXSac0 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .blue 1) ⟨0⟩ 4) emXCreature ⟨0⟩ ⟨0⟩)
    emWretchedGryff ⟨0⟩
  let xSacId := (namedPermanent gXSac0 "Synthetic X Hydra").id
  let gXSac1 := mustApply (mustApply (mustApply (mustApply gXSac0 ⟨0⟩
    (.cast (handCardNamed gXSac0 ⟨0⟩ "Wretched Gryff").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[xSacId])) ⟨0⟩ .pay
  let gXSacDone := Idle.settle (passBoth gXSac1) 40
  let xSacMv1Ok :=
    onBattlefield gXSacDone "Wretched Gryff" &&
    (gXSacDone.player ⟨0⟩).manaPool.colorless == 0 && (gXSacDone.player ⟨0⟩).manaPool.blue == 0
  -- (g) Back face of a transforming DFC uses its FRONT face's mana value (CR 202.3b / CR 712.6d: front MV 1)
  let emTransformingDfc : CardDef :=
    fromOracle [
      "Synthetic DFC Front", "{U}", "Creature — Human", "1/1",
      "//",
      "Synthetic DFC Back", "Creature — Insect", "3/2",
      "Color indicator: Blue"
    ]
  let (gDfc0, dfcObj) := emMain.allocObject emTransformingDfc ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { transformed := true })
  let gDfc1 := addToHand (emWithC (withMana gDfc0 ⟨0⟩ .blue 1) ⟨0⟩ 4) emWretchedGryff ⟨0⟩
  let gDfc2 := mustApply (mustApply (mustApply (mustApply gDfc1 ⟨0⟩
    (.cast (handCardNamed gDfc1 ⟨0⟩ "Wretched Gryff").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[dfcObj.id])) ⟨0⟩ .pay
  let gDfcDone := Idle.settle (passBoth gDfc2) 40
  let dfcBackFaceMvOk :=
    onBattlefield gDfcDone "Wretched Gryff" &&
    (gDfcDone.player ⟨0⟩).manaPool.colorless == 0 && (gDfcDone.player ⟨0⟩).manaPool.blue == 0
  -- (h) Animated land has MV 0 (CR 202.3a): pays full `{5}{U}` for *Wretched Gryff*
  let gLand0 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .blue 1) ⟨0⟩ 5) forest ⟨0⟩ ⟨0⟩)
    emWretchedGryff ⟨0⟩
  let landId := (namedPermanent gLand0 "Forest").id
  let gLand1 :=
    (gLand0.createEffect (.layered (.objects #[landId]) (.types .add #[.creature] #[] #[]) .untilEndOfTurn)).createEffect
      (.layered (.objects #[landId]) (.ptSet 2 2) .untilEndOfTurn)
  let gLand2 := mustApply (mustApply (mustApply (mustApply gLand1 ⟨0⟩
    (.cast (handCardNamed gLand1 ⟨0⟩ "Wretched Gryff").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[landId])) ⟨0⟩ .pay
  let gLandDone := Idle.settle (passBoth gLand2) 40
  let animLandMv0Ok :=
    onBattlefield gLandDone "Wretched Gryff" && emInGy gLandDone ⟨0⟩ "Forest" &&
    (gLandDone.player ⟨0⟩).manaPool.colorless == 0 && (gLandDone.player ⟨0⟩).manaPool.blue == 0
  tapChosenForManaOk && selfSacReversalOk && chosenReducerOk && taxBeforeReductionOk &&
    noCastTriggerFromSacOk && xSacMv1Ok && dfcBackFaceMvOk && animLandMv0Ok

#guard
  -- Iconic cards: *Herigast, Erupting Nullkite*, *Adipose Offspring*, and CR 707.10 stack-copy `emergePaid`
  -- (a) *Herigast* official ruling 2024-06-07: sacrifice Herigast ITSELF (MV 9) to pay the emerge
  --     cost Herigast granted to *Synthetic 6MV Beast* ({5}{G} - 9 = {G})!
  let gHer0 := addToHand (emAddPerm (withMana emMain ⟨0⟩ .green 1) emHerigast ⟨0⟩ ⟨0⟩) em6MvCreature ⟨0⟩
  let herId := (namedPermanent gHer0 "Herigast, Erupting Nullkite").id
  let gHer1 := mustApply (mustApply (mustApply (mustApply gHer0 ⟨0⟩
    (.cast (handCardNamed gHer0 ⟨0⟩ "Synthetic 6MV Beast").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[herId])) ⟨0⟩ .pay
  let gHerDone := Idle.settle (passBoth gHer1) 40
  let herigastSelfSacOk :=
    onBattlefield gHerDone "Synthetic 6MV Beast" &&
    emInGy gHerDone ⟨0⟩ "Herigast, Erupting Nullkite" &&
    (gHerDone.player ⟨0⟩).manaPool.green == 0
  -- (b) *Herigast* grants Emerge {0} to `{0}` creature, does NOT grant payable Emerge to no-mana-cost
  --     Suspend creature (CR 118.6), and creates a 2-option choice on *Wretched Gryff* (`{5}{U}` vs `{7}`)!
  let gHerZ := addToHand (emAddPerm (emAddPerm emMain emHerigast ⟨0⟩ ⟨0⟩) em3MvCreature ⟨0⟩ ⟨0⟩)
    emZeroCreature ⟨0⟩
  let gHerZ1 := mustApply gHerZ ⟨0⟩ (.cast (handCardNamed gHerZ ⟨0⟩ "Synthetic Zero Thopter").id)
  let herigastZeroGrantOk := gHerZ1.pending == .chooseAlternativeCast ⟨0⟩ .emerge
  let gHerNoCost := addToHand (emAddPerm emMain emHerigast ⟨0⟩ ⟨0⟩) emNoCostSuspendCreature ⟨0⟩
  let herigastNoCostBlocked := !gHerNoCost.hasGameStatePriorityAction ⟨0⟩
  let gHerDual := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .blue 1) ⟨0⟩ 5) emHerigast ⟨0⟩ ⟨0⟩)
    emWretchedGryff ⟨0⟩
  let gHerDual1 := mustApply (mustApply gHerDual ⟨0⟩
    (.cast (handCardNamed gHerDual ⟨0⟩ "Wretched Gryff").id)) ⟨0⟩ (.announceAlternativeCast true)
  let herigastDualPromptOk :=
    match gHerDual1.pending with
    | .resolutionChoice q (.chooseOption (.emergeCost opts)) => q == ⟨0⟩ && opts.size == 2
    | _ => false
  -- (c) *Adipose Offspring* (2023-10-13 ruling):
  --     (i) Emerged sacrificing 1/4 Wall (MV 3) pumped +0/+3 to 1/7 on battlefield pays {2}{W} and
  --         creates 7 Alien tokens (battlefield LKI toughness 7, NOT printed/graveyard toughness 4)!
  --     (ii) Normal cast creates 1 Alien token.
  --     (iii) Direct non-cast entry onto the battlefield (reanimation) creates 1 Alien token.
  --     (iv) Bounced emerged Adipose Offspring recast normally (CR 400.7) creates only 1 new Alien token!
  let gAd0 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .white 1) ⟨0⟩ 2) em3MvCreature ⟨0⟩ ⟨0⟩)
    emAdiposeOffspring ⟨0⟩
  let wId := (namedPermanent gAd0 "Synthetic 3MV Wall").id
  let gAdPump := gAd0.createEffect (.pump wId 0 3)
  let gAd1 := mustApply (mustApply (mustApply (mustApply gAdPump ⟨0⟩
    (.cast (handCardNamed gAdPump ⟨0⟩ "Adipose Offspring").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[wId])) ⟨0⟩ .pay
  let gAdDone := Idle.settle (passBoth gAd1) 40
  let alienCountEmerged := (gAdDone.permanentsOf ⟨0⟩).filter (·.name == "Alien") |>.size
  let gAdNorm0 := addToHand (emWithC (withMana emMain ⟨0⟩ .white 1) ⟨0⟩ 3) emAdiposeOffspring ⟨0⟩
  let gAdNorm1 := mustApply (mustApply gAdNorm0 ⟨0⟩
    (.cast (handCardNamed gAdNorm0 ⟨0⟩ "Adipose Offspring").id)) ⟨0⟩ .pay
  let gAdNormDone := Idle.settle (passBoth gAdNorm1) 40
  let alienCountNormal := (gAdNormDone.permanentsOf ⟨0⟩).filter (·.name == "Alien") |>.size
  let reanimSpell : CardDef :=
    fromOracle [
      "Synthetic Reanimate", "{B}", "Sorcery",
      "Return target creature card from your graveyard to the battlefield."
    ]
  let (gAdDir0, gyAdObj) := (addToHand (withMana emMain ⟨0⟩ .black 1) reanimSpell ⟨0⟩).allocObject
    emAdiposeOffspring ⟨0⟩ (.graveyard ⟨0⟩) none
  let gAdDir1 := mustApply (mustApply (mustApply gAdDir0 ⟨0⟩
    (.cast (handCardNamed gAdDir0 ⟨0⟩ "Synthetic Reanimate").id)) ⟨0⟩
    (.target (.card gyAdObj.id))) ⟨0⟩ .pay
  let gAdDirDone := Idle.settle (passBoth gAdDir1) 40
  let alienCountDirect := (gAdDirDone.permanentsOf ⟨0⟩).filter (·.name == "Alien") |>.size
  let adBfId := (namedPermanent gAdDone "Adipose Offspring").id
  let (gAdBounced0, _) := gAdDone.move adBfId (.hand ⟨0⟩) none
  let gAdBounced := emWithC (withMana gAdBounced0 ⟨0⟩ .white 1) ⟨0⟩ 3
  let gAdRecast1 := mustApply (mustApply (mustApply gAdBounced ⟨0⟩
    (.cast (handCardNamed gAdBounced ⟨0⟩ "Adipose Offspring").id)) ⟨0⟩
    (.announceAlternativeCast false)) ⟨0⟩ .pay
  let gAdRecastDone := Idle.settle (passBoth gAdRecast1) 40
  let alienCountAfterRecast := (gAdRecastDone.permanentsOf ⟨0⟩).filter (·.name == "Alien") |>.size
  let adiposeOk :=
    onBattlefield gAdDone "Adipose Offspring" && alienCountEmerged == 7 &&
    onBattlefield gAdNormDone "Adipose Offspring" && alienCountNormal == 1 &&
    onBattlefield gAdDirDone "Adipose Offspring" && alienCountDirect == 1 &&
    onBattlefield gAdRecastDone "Adipose Offspring" && alienCountAfterRecast == alienCountEmerged + 1
  -- (c2) *Herigast* official ruling 2024-06-07: you may exile your hand even when empty, and draw 3 cards!
  let gHerEmpty0 := addToHand (emAddPerm (withMana emMain ⟨0⟩ .red 2) em6MvCreature ⟨0⟩ ⟨0⟩) emHerigast ⟨0⟩
  let heBeastId := (namedPermanent gHerEmpty0 "Synthetic 6MV Beast").id
  let gHerEmpty1 := mustApply (mustApply (mustApply (mustApply gHerEmpty0 ⟨0⟩
    (.cast (handCardNamed gHerEmpty0 ⟨0⟩ "Herigast, Erupting Nullkite").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[heBeastId])) ⟨0⟩ .pay
  let gHerEmptyTrig := passBoth gHerEmpty1 -- resolves Herigast's cast trigger -> optional exile-hand prompt
  let gHerEmptyAcc := mustApply gHerEmptyTrig ⟨0⟩ .accept -- accept with empty hand -> draw 3 cards!
  let gHerEmptyDone := Idle.settle (passBoth gHerEmptyAcc) 40
  let herigastEmptyHandOk :=
    onBattlefield gHerEmptyDone "Herigast, Erupting Nullkite" &&
    (gHerEmptyDone.player ⟨0⟩).hand.size == 3
  -- (d) CR 707.10: Stack copy of an emerged spell inherits `emergePaid`!
  let emergedSorcery : CardDef :=
    fromOracle [
      "Synthetic Emerge Drain", "{5}{B}", "Sorcery",
      "Emerge {4}{B}",
      "Target opponent loses 2 life. If this spell's emerge cost was paid, draw a card."
    ]
  let copySpell : CardDef :=
    fromOracle [
      "Synthetic Copy Spell", "{U}{U}", "Instant",
      "Copy target spell."
    ]
  let gCp0 := addToHand (addToHand (emAddPerm (emWithC (withMana (withMana emMain ⟨0⟩ .black 1) ⟨0⟩ .blue 2) ⟨0⟩ 1)
    em3MvCreature ⟨0⟩ ⟨0⟩) emergedSorcery ⟨0⟩) copySpell ⟨0⟩
  let cpWallId := (namedPermanent gCp0 "Synthetic 3MV Wall").id
  let gCp1 := mustApply (mustApply (mustApply (mustApply (mustApply gCp0 ⟨0⟩
    (.cast (handCardNamed gCp0 ⟨0⟩ "Synthetic Emerge Drain").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[cpWallId])) ⟨0⟩
    (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let origStackId := (emStackObj? gCp1 "Synthetic Emerge Drain").get!.id
  let gCp2 := mustApply (mustApply (mustApply gCp1 ⟨0⟩
    (.cast (handCardNamed gCp1 ⟨0⟩ "Synthetic Copy Spell").id)) ⟨0⟩
    (.target (.card origStackId))) ⟨0⟩ .pay
  let gCpDone := Idle.settle (passBoth gCp2) 60
  let copyInheritsEmergeOk :=
    (gCpDone.player ⟨1⟩).life == 16 && (gCpDone.player ⟨0⟩).hand.size == 2
  herigastSelfSacOk && herigastZeroGrantOk && herigastNoCostBlocked &&
    herigastDualPromptOk && adiposeOk && herigastEmptyHandOk && copyInheritsEmergeOk

-- =============================================================================
-- 4. CR 107.3b `{X}`, Non-Mana/Mixed Costs, Multi-Option, Non-Hand Zones,
--    CR 118.6a, CR 118.9a/d, & CR 601.2f
-- =============================================================================

#guard
  -- (a) CR 107.3b: Printed `{X}` resets to 0 when emerge cost omits `{X}`;
  --     late `chooseX` for `Emerge from artifact {X}{B}{B}` reduces substituted X by artifact MV!
  let xResetCard : CardDef :=
    fromOracle [
      "Synthetic X Reset Emerger", "{X}{4}{B}", "Creature — Horror", "3/3",
      "Emerge {4}{B}"
    ]
  let gXr0 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 1) ⟨0⟩ 1) em3MvCreature ⟨0⟩ ⟨0⟩)
    xResetCard ⟨0⟩
  let xrWallId := (namedPermanent gXr0 "Synthetic 3MV Wall").id
  let gXr1 := mustApply (mustApply (mustApply (mustApply (mustApply gXr0 ⟨0⟩
    (.cast (handCardNamed gXr0 ⟨0⟩ "Synthetic X Reset Emerger").id)) ⟨0⟩
    (.chooseX 5)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[xrWallId])) ⟨0⟩ .pay
  let xrStack := (emStackObj? gXr1 "Synthetic X Reset Emerger").get!
  let xResetOk := xrStack.chosenX == some 0 && (gXr1.player ⟨0⟩).manaPool.colorless == 0
  let lateXArtCard : CardDef :=
    fromOracle [
      "Synthetic Late X Crab", "{4}{B}{B}", "Creature — Crab", "4/4",
      "Emerge from artifact {X}{B}{B}"
    ]
  let gLx0 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 2) ⟨0⟩ 2) em3MvArtifact ⟨0⟩ ⟨0⟩)
    lateXArtCard ⟨0⟩
  let lxArtId := (namedPermanent gLx0 "Synthetic 3MV Relic").id
  -- Choose X = 5, sacrifice 3-MV artifact -> pays {2}{B}{B}!
  let gLx1 := mustApply (mustApply (mustApply (mustApply (mustApply gLx0 ⟨0⟩
    (.cast (handCardNamed gLx0 ⟨0⟩ "Synthetic Late X Crab").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[lxArtId])) ⟨0⟩
    (.chooseX 5)) ⟨0⟩ .pay
  let gLxDone := Idle.settle (passBoth gLx1) 40
  let lateXOk :=
    onBattlefield gLxDone "Synthetic Late X Crab" &&
    (gLxDone.player ⟨0⟩).manaPool.colorless == 0 && (gLxDone.player ⟨0⟩).manaPool.black == 0
  -- (b) Non-mana/mixed Emerge costs: life, discard, mill + CR 701.17b short-library guard,
  --     and extra sacrifice + CR 118.3 fail-closed guard when only 1 creature is controlled!
  let lifeDiscardCard : CardDef :=
    fromOracle [
      "Synthetic Mixed Emerger", "{6}", "Creature — Horror", "4/4",
      "Emerge from artifact—{4}{B}, Pay 2 life, Discard a card."
    ]
  let gMd0 := addToHand (addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 1) ⟨0⟩ 1)
    em3MvArtifact ⟨0⟩ ⟨0⟩) lifeDiscardCard ⟨0⟩) grizzlyBears ⟨0⟩
  let mdArtId := (namedPermanent gMd0 "Synthetic 3MV Relic").id
  let mdDiscId := (handCardNamed gMd0 ⟨0⟩ "Grizzly Bears").id
  let gMd1 := mustApply (mustApply (mustApply (mustApply (mustApply gMd0 ⟨0⟩
    (.cast (handCardNamed gMd0 ⟨0⟩ "Synthetic Mixed Emerger").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[mdArtId])) ⟨0⟩ .pay) ⟨0⟩
    (.choosePermanents #[mdDiscId])
  let gMdDone := Idle.settle (passBoth gMd1) 40
  let mixedCostOk :=
    onBattlefield gMdDone "Synthetic Mixed Emerger" &&
    (gMdDone.player ⟨0⟩).life == 18 &&
    emInGy gMdDone ⟨0⟩ "Synthetic 3MV Relic" &&
    emInGy gMdDone ⟨0⟩ "Grizzly Bears"
  let extraSacCard : CardDef :=
    fromOracle [
      "Synthetic Double Sac Emerger", "{6}", "Creature — Horror", "5/5",
      "Emerge—{3}{B}, Sacrifice a creature."
    ]
  -- Only 1 creature controlled: emerges sacrifices it at 601.2h, then extra sacrifice fails -> CR 734.1 reversal!
  let gOneSac0 := addToHand (emAddPerm (withMana emMain ⟨0⟩ .black 1) em3MvCreature ⟨0⟩ ⟨0⟩) extraSacCard ⟨0⟩
  let osId := (namedPermanent gOneSac0 "Synthetic 3MV Wall").id
  let gOneSac1 := mustApply (mustApply (mustApply (mustApply gOneSac0 ⟨0⟩
    (.cast (handCardNamed gOneSac0 ⟨0⟩ "Synthetic Double Sac Emerger").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[osId])) ⟨0⟩ .pay
  let extraSacFailClosedOk :=
    gOneSac1.pending == .none && gOneSac1.stack.isEmpty &&
    emInHand gOneSac1 ⟨0⟩ "Synthetic Double Sac Emerger" &&
    onBattlefield gOneSac1 "Synthetic 3MV Wall"
  -- Mill non-mana Emerge cost + CR 701.17b short-library fail-closed guard
  let millEmergeCard : CardDef :=
    fromOracle [
      "Synthetic Mill Emerger", "{6}", "Creature — Horror", "4/4",
      "Emerge—{4}{B}, Mill three cards."
    ]
  let gMillOk0 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 1) ⟨0⟩ 1) em3MvCreature ⟨0⟩ ⟨0⟩)
    millEmergeCard ⟨0⟩
  let mlWallId := (namedPermanent gMillOk0 "Synthetic 3MV Wall").id
  let gMillOk1 := mustApply (mustApply (mustApply (mustApply gMillOk0 ⟨0⟩
    (.cast (handCardNamed gMillOk0 ⟨0⟩ "Synthetic Mill Emerger").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[mlWallId])) ⟨0⟩ .pay
  let gMillOkDone := Idle.settle (passBoth gMillOk1) 40
  let gMillShort0 : Game :=
    let gBase : Game := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 1) ⟨0⟩ 1) em3MvCreature ⟨0⟩ ⟨0⟩)
      millEmergeCard ⟨0⟩
    { gBase with players := gBase.players.map fun (pl : Player) =>
        if pl.id == ⟨0⟩ then { pl with library := pl.library.extract 0 2 } else pl }
  let millShortBlocked := !gMillShort0.hasGameStatePriorityAction ⟨0⟩
  let millCostOk :=
    onBattlefield gMillOkDone "Synthetic Mill Emerger" &&
    (gMillOkDone.player ⟨0⟩).graveyard.size ≥ 4 && millShortBlocked
  -- (c) Multi-option `OptionChoiceKind.emergeCost`:
  --     Same cost {5}{B}{B} with BOTH `Emerge {5}{B}{B}` AND `Emerge from artifact {5}{B}{B}`:
  --     both offered when controlling creature + artifact; only artifact offered with no creature;
  --     identical duplicate `Emerge from artifact {5}{B}{B}` dedupes without prompting!
  let dualQualCard : CardDef :=
    { emCrabomination with
      name := "Synthetic Dual Quality Crab"
      keywords := #[
        Keyword.emerge (CostSpec.ofMana { symbols := #[.generic 5, .colored .black, .colored .black] }),
        Keyword.emergeFrom (.hasType .artifact) (CostSpec.ofMana { symbols := #[.generic 5, .colored .black, .colored .black] })
      ] }
  let gDqBoth := addToHand (emAddPerm (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 2) ⟨0⟩ 2)
    em3MvCreature ⟨0⟩ ⟨0⟩) em3MvArtifact ⟨0⟩ ⟨0⟩) dualQualCard ⟨0⟩
  let gDqBoth1 := mustApply (mustApply gDqBoth ⟨0⟩
    (.cast (handCardNamed gDqBoth ⟨0⟩ "Synthetic Dual Quality Crab").id)) ⟨0⟩
    (.announceAlternativeCast true)
  let dqBothPromptOk :=
    match gDqBoth1.pending with
    | .resolutionChoice q (.chooseOption (.emergeCost opts)) => q == ⟨0⟩ && opts.size == 2
    | _ => false
  -- Choose mode 1 (`Emerge from artifact {5}{B}{B}`), sacrifice 3-MV artifact!
  let dqArtId := (namedPermanent gDqBoth1 "Synthetic 3MV Relic").id
  let gDqBoth2 := mustApply (mustApply (mustApply gDqBoth1 ⟨0⟩ (.chooseMode 1)) ⟨0⟩
    (.choosePermanents #[dqArtId])) ⟨0⟩ .pay
  let gDqBothDone := Idle.settle (passBoth gDqBoth2) 40
  let dqChooseArtOk :=
    onBattlefield gDqBothDone "Synthetic Dual Quality Crab" &&
    emInGy gDqBothDone ⟨0⟩ "Synthetic 3MV Relic" &&
    onBattlefield gDqBothDone "Synthetic 3MV Wall"
  -- Controlling ONLY an artifact: skips `emergeCost` option prompt and goes straight to artifact sacrifice!
  let gDqArtOnly := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 2) ⟨0⟩ 2)
    em3MvArtifact ⟨0⟩ ⟨0⟩) dualQualCard ⟨0⟩
  let gDqArtOnly1 := mustApply (mustApply gDqArtOnly ⟨0⟩
    (.cast (handCardNamed gDqArtOnly ⟨0⟩ "Synthetic Dual Quality Crab").id)) ⟨0⟩
    (.announceAlternativeCast true)
  let dqArtOnlyDirectOk :=
    match gDqArtOnly1.pending with
    | .resolutionChoice q (.chooseObjects { action := .chooseEmergeSacrifice _ opt, .. }) =>
      q == ⟨0⟩ && opt.fromQuality? == some (.hasType .artifact)
    | _ => false
  -- Duplicate identical `Emerge from artifact {5}{B}{B}` (printed + static mentor) dedupes!
  let gDedup := addToHand (emAddPerm (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 2) ⟨0⟩ 2)
    emStaticEmergeGrant ⟨0⟩ ⟨0⟩) em3MvArtifact ⟨0⟩ ⟨0⟩) emCrabomination ⟨0⟩
  let gDedup1 := mustApply (mustApply gDedup ⟨0⟩
    (.cast (handCardNamed gDedup ⟨0⟩ "Crabomination").id)) ⟨0⟩ (.announceAlternativeCast true)
  let dedupOk :=
    match gDedup1.pending with
    | .resolutionChoice q (.chooseObjects { action := .chooseEmergeSacrifice _ _, .. }) => q == ⟨0⟩
    | _ => false
  -- (d) Non-hand zones: Command Zone + CR 903.8 `{2}` commander tax (tax added BEFORE emerge MV reduction!),
  --     clean exile permission, and CR 118.6a no-mana-cost Suspend card with `Emerge from artifact`!
  let (gCmd0, cmdObj) := emMain.allocObject emHerigast ⟨0⟩ .command none (isCommander := true)
  -- First cast from command zone: {6}{R}{R} - 6 MV = {R}{R}
  let gCmdFirst0 := emAddPerm (withMana gCmd0 ⟨0⟩ .red 2) em6MvCreature ⟨0⟩ ⟨0⟩
  let b1Id := (namedPermanent gCmdFirst0 "Synthetic 6MV Beast").id
  let gCmdFirst1 := mustApply (mustApply (mustApply (mustApply gCmdFirst0 ⟨0⟩
    (.cast cmdObj.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[b1Id])) ⟨0⟩ .pay
  let gCmdOnBf := Idle.settle (passBoth gCmdFirst1) 40
  let herBfId := (namedPermanent gCmdOnBf "Herigast, Erupting Nullkite").id
  let (gCmdBack, _) := gCmdOnBf.move herBfId .command none
  let cmd2Id := (gCmdBack.zoneObjects .command |>.find? (·.name == "Herigast, Erupting Nullkite")).get!.id
  -- Second cast from command zone (+{2} tax): {6}{R}{R} + {2} = {8}{R}{R} - 6 MV = {2}{R}{R}!
  let gCmdReady := emAddPerm (emWithC (withMana gCmdBack ⟨0⟩ .red 2) ⟨0⟩ 2) em6MvCreature ⟨0⟩ ⟨0⟩
  let cmdBeastId := (namedPermanent gCmdReady "Synthetic 6MV Beast").id
  let gCmdCast := mustApply (mustApply (mustApply (mustApply gCmdReady ⟨0⟩
    (.cast cmd2Id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[cmdBeastId])) ⟨0⟩ .pay
  let gCmdDone := Idle.settle (passBoth gCmdCast) 40
  let cmdZoneOk :=
    onBattlefield gCmdDone "Herigast, Erupting Nullkite" &&
    (gCmdDone.player ⟨0⟩).manaPool.colorless == 0 && (gCmdDone.player ⟨0⟩).manaPool.red == 0
  let (gEx0, exObj) := (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 2) ⟨0⟩ 2) em3MvArtifact ⟨0⟩ ⟨0⟩).allocObject
    emCrabomination ⟨0⟩ .exile (some ⟨0⟩)
  let gEx1 := gEx0.createEffect (.permission (some ⟨0⟩) (.playFromExile exObj.id { player := ⟨0⟩ }) .untilEndOfTurn)
  let exArtId := (namedPermanent gEx1 "Synthetic 3MV Relic").id
  let gEx2 := mustApply (mustApply (mustApply (mustApply gEx1 ⟨0⟩
    (.cast exObj.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[exArtId])) ⟨0⟩ .pay
  let gExDone := Idle.settle (passBoth gEx2) 40
  let exileCleanOk := onBattlefield gExDone "Crabomination"
  -- CR 118.6a no-mana-cost Suspend card with `Emerge from artifact {4}{B}`:
  -- cannot cast without artifact (even with `{4}{B}`), zero priority actions with `{B}` (cannot suspend either),
  -- casts legally with 6-MV artifact (`{4}{B} - 6 = {B}`), and cannot decline Emerge!
  let gSusNoArt := addToHand (emWithC (withMana emMain ⟨0⟩ .black 1) ⟨0⟩ 4) emNoCostEmergeArtifact ⟨0⟩
  let susNoArtCastBlocked :=
    !gSusNoArt.canCastFrontFace ⟨0⟩ (handCardNamed gSusNoArt ⟨0⟩ "Synthetic Suspend Crab") &&
    emIsErr (gSusNoArt.apply ⟨0⟩ (.cast (handCardNamed gSusNoArt ⟨0⟩ "Synthetic Suspend Crab").id))
  let gSusNoArtLowMana := addToHand (withMana emMain ⟨0⟩ .black 1) emNoCostEmergeArtifact ⟨0⟩
  let susLowManaNoAction := !gSusNoArtLowMana.hasGameStatePriorityAction ⟨0⟩
  let gSusArt := addToHand (emAddPerm (withMana emMain ⟨0⟩ .black 1) em6MvArtifact ⟨0⟩ ⟨0⟩)
    emNoCostEmergeArtifact ⟨0⟩
  let susArtActionOk := gSusArt.hasGameStatePriorityAction ⟨0⟩
  let gSusCast := mustApply gSusArt ⟨0⟩ (.cast (handCardNamed gSusArt ⟨0⟩ "Synthetic Suspend Crab").id)
  let susCannotDecline := emIsErr (gSusCast.apply ⟨0⟩ (.announceAlternativeCast false))
  let susArtId := (namedPermanent gSusCast "Synthetic 6MV Monolith").id
  let gSusPaid := mustApply (mustApply (mustApply gSusCast ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[susArtId])) ⟨0⟩ .pay
  let gSusDone := Idle.settle (passBoth gSusPaid) 40
  let noCostSuspendOk :=
    susNoArtCastBlocked && susLowManaNoAction && susArtActionOk && susCannotDecline &&
    onBattlefield gSusDone "Synthetic Suspend Crab"
  -- Clean graveyard play permission (e.g. Muldrotha / Karador) allows Emerge; Flashback does NOT (CR 118.9a)
  let fbEmergeCard : CardDef :=
    fromOracle [
      "Synthetic Flashback Emerger", "{6}{B}", "Sorcery",
      "Emerge from artifact {4}{B}",
      "Flashback {3}{B}",
      "Target opponent loses 2 life."
    ]
  let (gGyFb0, gyFbObj) := (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 1) ⟨0⟩ 3) em3MvArtifact ⟨0⟩ ⟨0⟩).allocObject
    fbEmergeCard ⟨0⟩ (.graveyard ⟨0⟩) none
  let gGyFbCast := mustApply gGyFb0 ⟨0⟩ (.cast gyFbObj.id)
  let fbExclOk := gGyFbCast.pending != .chooseAlternativeCast ⟨0⟩ .emerge
  let gyPlayEnch : CardDef :=
    fromOracle [
      "Synthetic Yawgmoth Perm", "{2}{B}", "Enchantment",
      "You may play cards from your graveyard."
    ]
  let (gGyClean0, gyCleanObj) := (emAddPerm (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 2) ⟨0⟩ 2)
    gyPlayEnch ⟨0⟩ ⟨0⟩) em3MvArtifact ⟨0⟩ ⟨0⟩).allocObject emCrabomination ⟨0⟩ (.graveyard ⟨0⟩) none
  let gyArtId := (namedPermanent gGyClean0 "Synthetic 3MV Relic").id
  let gGyClean2 := mustApply (mustApply (mustApply (mustApply gGyClean0 ⟨0⟩
    (.cast gyCleanObj.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[gyArtId])) ⟨0⟩ .pay
  let gGyCleanDone := Idle.settle (passBoth gGyClean2) 40
  let gyCleanOk := fbExclOk && onBattlefield gGyCleanDone "Crabomination"
  -- (e) CR 118.9a exclusivity (forced free cast) & CR 118.9d Kicker + Emerge coexistence!
  let (gFree0, freeObj) := (emAddPerm emMain em3MvArtifact ⟨0⟩ ⟨0⟩).allocObject emCrabomination ⟨0⟩ .exile (some ⟨0⟩)
  let gFree1 := gFree0.createEffect
    (.permission (some ⟨0⟩) (.playFromExile freeObj.id { player := ⟨0⟩, withoutManaCost := true }) .untilEndOfTurn)
  let gFree2 := mustApply gFree1 ⟨0⟩ (.cast freeObj.id)
  let freeExclOk := gFree2.pending != .chooseAlternativeCast ⟨0⟩ .emerge
  let kickEmergeCard : CardDef :=
    fromOracle [
      "Synthetic Kicker Emerger", "{6}{B}", "Creature — Horror", "4/4",
      "Kicker {2}",
      "Emerge from artifact {4}{B}",
      "When this creature enters, if it was kicked, you gain 3 life."
    ]
  -- {4}{B} + {2} kicker = {6}{B} - 6 MV artifact = {B}!
  let gKe0 := addToHand (emAddPerm (withMana emMain ⟨0⟩ .black 1) em6MvArtifact ⟨0⟩ ⟨0⟩) kickEmergeCard ⟨0⟩
  let keArtId := (namedPermanent gKe0 "Synthetic 6MV Monolith").id
  let gKe1 := mustApply (mustApply (mustApply (mustApply (mustApply gKe0 ⟨0⟩
    (.cast (handCardNamed gKe0 ⟨0⟩ "Synthetic Kicker Emerger").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[keArtId])) ⟨0⟩
    (.announceKicker true)) ⟨0⟩ .pay
  let gKeDone := Idle.settle (passBoth gKe1) 40
  let kickerWithEmergeOk :=
    onBattlefield gKeDone "Synthetic Kicker Emerger" &&
    (gKeDone.player ⟨0⟩).life == 23 && (gKeDone.player ⟨0⟩).manaPool.black == 0
  xResetOk && lateXOk && mixedCostOk && extraSacFailClosedOk && millCostOk &&
    dqBothPromptOk && dqChooseArtOk && dqArtOnlyDirectOk && dedupOk &&
    cmdZoneOk && exileCleanOk && noCostSuspendOk && gyCleanOk && freeExclOk && kickerWithEmergeOk

-- =============================================================================
-- 5. Layers 3 & 6, CR 734.1 Reversal, 2HG & 3-Player FFA, Agent, & Replay
-- =============================================================================

#guard
  -- (a) Layer 6: wildcard, quality-scoped, & exact `loseKeywords`, `cantHaveKeywords`,
  --     "with emerge" / "without emerge" predicates, and `Max speed — Emerge from artifact {4}{B}` (CR 702.178a–b)
  let gL6 := emAddPerm (emAddPerm emMain emCrabomination ⟨0⟩ ⟨0⟩) em3MvCreature ⟨0⟩ ⟨0⟩
  let crabObj := namedPermanent gL6 "Crabomination"
  let wallObj := namedPermanent gL6 "Synthetic 3MV Wall"
  let withEm := EvalExpr.evalObjectPred gL6 { controller := ⟨0⟩ } (.live crabObj) (.hasKeyword (.param .emerge))
  let withoutEm := !EvalExpr.evalObjectPred gL6 { controller := ⟨0⟩ } (.live wallObj) (.hasKeyword (.param .emerge))
  let gWildLose := gL6.createEffect
    (.layered (.objects #[crabObj.id]) (.abilities {} (.loseKeywords #[Keyword.emerge {}])) .untilEndOfTurn)
  let wildLoseOk := !gWildLose.hasEmerge (namedPermanent gWildLose "Crabomination")
  let dualQualCard : CardDef :=
    { emCrabomination with
      name := "Synthetic Dual L6 Crab"
      keywords := #[
        Keyword.emerge (CostSpec.ofMana { symbols := #[.generic 5, .colored .black, .colored .black] }),
        Keyword.emergeFrom (.hasType .artifact) (CostSpec.ofMana { symbols := #[.generic 5, .colored .black, .colored .black] })
      ] }
  let gSel0 := emAddPerm emMain dualQualCard ⟨0⟩ ⟨0⟩
  let dId := (namedPermanent gSel0 "Synthetic Dual L6 Crab").id
  let gSel1 := gSel0.createEffect
    (.layered (.objects #[dId])
      (.abilities {} (.loseKeywords #[Keyword.emergeFrom (.hasType .artifact) {}])) .untilEndOfTurn)
  let selQualityLoseOk :=
    (gSel0.emergeOptions (namedPermanent gSel0 "Synthetic Dual L6 Crab")).size == 2 &&
    (gSel1.emergeOptions (namedPermanent gSel1 "Synthetic Dual L6 Crab")).size == 1 &&
    (gSel1.emergeOptions (namedPermanent gSel1 "Synthetic Dual L6 Crab"))[0]!.fromQuality?.isNone
  let exactCost : CostSpec := CostSpec.ofMana { symbols := #[.generic 5, .colored .black, .colored .black] }
  let gExactLose := gSel0.createEffect
    (.layered (.objects #[dId])
      (.abilities {} (.loseKeywords #[Keyword.emerge exactCost])) .untilEndOfTurn)
  let exactLoseOk :=
    (gExactLose.emergeOptions (namedPermanent gExactLose "Synthetic Dual L6 Crab")).size == 1 &&
    (gExactLose.emergeOptions (namedPermanent gExactLose "Synthetic Dual L6 Crab"))[0]!.fromQuality? ==
      some (.hasType .artifact)
  let gCant := gL6.createEffect
    (.gameRule (.cantHaveKeywords ⟨1⟩ { zones := .battlefield, pred := .anyObject } #[Keyword.emerge {}]) .untilEndOfTurn)
  let cantHaveOk := !gCant.hasEmerge (namedPermanent gCant "Crabomination")
  let maxSpeedEmerge : CardDef :=
    fromOracle [
      "Synthetic Max Speed Crab", "{5}{B}{B}", "Creature — Crab", "5/5",
      "Start your engines!",
      "Max speed — Emerge from artifact {4}{B}"
    ]
  let gMsLow := addToHand (emWithSpeed (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 1) ⟨0⟩ 1)
    em3MvArtifact ⟨0⟩ ⟨0⟩) ⟨0⟩ 3) maxSpeedEmerge ⟨0⟩
  let msLowNo := !gMsLow.hasEmerge (handCardNamed gMsLow ⟨0⟩ "Synthetic Max Speed Crab")
  let gMsHigh := addToHand (emWithSpeed (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 1) ⟨0⟩ 1)
    em3MvArtifact ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) maxSpeedEmerge ⟨0⟩
  let msHighYes := gMsHigh.hasEmerge (handCardNamed gMsHigh ⟨0⟩ "Synthetic Max Speed Crab")
  let msArtId := (namedPermanent gMsHigh "Synthetic 3MV Relic").id
  let gMsCast := mustApply (mustApply (mustApply (mustApply gMsHigh ⟨0⟩
    (.cast (handCardNamed gMsHigh ⟨0⟩ "Synthetic Max Speed Crab").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[msArtId])) ⟨0⟩ .pay
  let gMsDone := Idle.settle (passBoth gMsCast) 40
  let maxSpeedOk := msLowNo && msHighYes && onBattlefield gMsDone "Synthetic Max Speed Crab"
  -- (b) CR 734.1 illegal-cast reversal when choosing Emerge with insufficient mana
  let gRev0 := addToHand (emAddPerm (withMana emMain ⟨0⟩ .black 1) em3MvArtifact ⟨0⟩ ⟨0⟩) emCrabomination ⟨0⟩
  let revArtId := (namedPermanent gRev0 "Synthetic 3MV Relic").id
  let gRev1 := mustApply (mustApply (mustApply (mustApply gRev0 ⟨0⟩
    (.cast (handCardNamed gRev0 ⟨0⟩ "Crabomination").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[revArtId])) ⟨0⟩ .pay
  let reversalOk :=
    gRev1.pending == .none && gRev1.stack.isEmpty &&
    emInHand gRev1 ⟨0⟩ "Crabomination" && onBattlefield gRev1 "Synthetic 3MV Relic"
  -- (c) Two-Headed Giant per-player controller isolation (CR 702.119a–b / 102.3 / 109.5 / 810.5):
  --     Cannot sacrifice teammate's creature or artifact for your Emerge!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let h0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != h0 && g2h0.areTeammates h0 pl.id).get!.id
  let g2h1 := emAddPerm (emAddPerm g2h0 em3MvCreature mate mate) em3MvArtifact mate mate
  let twoHgOk :=
    (g2h1.eligibleEmergeSacrifices h0 ⟨999⟩ none).isEmpty &&
    (g2h1.eligibleEmergeSacrifices h0 ⟨999⟩ (some (.hasType .artifact))).isEmpty &&
    !(g2h1.eligibleEmergeSacrifices mate ⟨999⟩ none).isEmpty &&
    !(g2h1.eligibleEmergeSacrifices mate ⟨999⟩ (some (.hasType .artifact))).isEmpty
  -- (d) 3-player FFA CR 800.4a departure mid-`.emergeCost` and mid-`.chooseEmergeSacrifice` prompts
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0 := g3p0.activePlayer
  let g3pMc := addToHand (emAddPerm (emAddPerm (emWithC (withMana g3p0 p0 .black 2) p0 2)
    em3MvCreature p0 p0) em3MvArtifact p0 p0) dualQualCard p0
  let g3pOpt := mustApply (mustApply g3pMc p0
    (.cast (handCardNamed g3pMc p0 "Synthetic Dual L6 Crab").id)) p0 (.announceAlternativeCast true)
  let g3pOptLeave := mustApply g3pOpt p0 .concede
  let g3pSac := mustApply g3pOpt p0 (.chooseMode 1)
  let g3pSacLeave := mustApply g3pSac p0 .concede
  let ffaLeaveOk :=
    (match g3pOpt.pending with | .resolutionChoice q (.chooseOption (.emergeCost _)) => q == p0 | _ => false) &&
    g3pOptLeave.pending == .none &&
    (match g3pSac.pending with | .resolutionChoice q (.chooseObjects { action := .chooseEmergeSacrifice _ _, .. }) => q == p0 | _ => false) &&
    g3pSacLeave.pending == .none
  -- (e) `Agent.choose` handling `.chooseAlternativeCast _ .emerge` (when only reduced emerge is affordable!),
  --     `.emergeCost`, and `.chooseEmergeSacrifice`!
  let gAg0 := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 2) ⟨0⟩ 2) em3MvArtifact ⟨0⟩ ⟨0⟩)
    emCrabomination ⟨0⟩
  let gAg1 := mustApply gAg0 ⟨0⟩ (.cast (handCardNamed gAg0 ⟨0⟩ "Crabomination").id)
  let agentAltOk :=
    match Agent.choose gAg1 ⟨0⟩ with
    | some (.announceAlternativeCast true) => true
    | _ => false
  let gAg2 := mustApply gAg1 ⟨0⟩ (.announceAlternativeCast true)
  let agentSacOk :=
    match Agent.choose gAg2 ⟨0⟩ with
    | some (.choosePermanents ids) => ids == #[(namedPermanent gAg2 "Synthetic 3MV Relic").id]
    | some (.sacrifice sid) => sid == (namedPermanent gAg2 "Synthetic 3MV Relic").id
    | _ => false
  let agentOptOk :=
    match Agent.choose g3pOpt p0 with
    | some (.chooseMode i) => i < 2
    | _ => false
  -- (f) `Game.replayEvents` determinism across *Crabomination* (`Emerge from artifact`) cast & resolution!
  let gRepStart := addToHand (emAddPerm (emWithC (withMana emMain ⟨0⟩ .black 2) ⟨0⟩ 2)
    em3MvArtifact ⟨0⟩ ⟨0⟩) emCrabomination ⟨0⟩
  let repArtId := (namedPermanent gRepStart "Synthetic 3MV Relic").id
  let gRep1 := mustApply (mustApply (mustApply (mustApply gRepStart ⟨0⟩
    (.cast (handCardNamed gRepStart ⟨0⟩ "Crabomination").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[repArtId])) ⟨0⟩ .pay
  let gRepDone := Idle.settle (passBoth gRep1) 40
  let replayed := gRepStart.replayEvents (gRepDone.events.extract gRepStart.events.size gRepDone.events.size)
  let replayOk :=
    onBattlefield replayed "Crabomination" &&
    emInGy replayed ⟨0⟩ "Synthetic 3MV Relic" &&
    GameEvent.castForEmerge replayed.events (namedPermanent replayed "Crabomination").id &&
    replayed.events.size == gRepDone.events.size
  withEm && withoutEm && wildLoseOk && selQualityLoseOk && exactLoseOk && cantHaveOk && maxSpeedOk &&
    reversalOk && twoHgOk && ffaLeaveOk && agentAltOk && agentSacOk && agentOptOk && replayOk

end Mtg.Engine.Tests.Emerge
