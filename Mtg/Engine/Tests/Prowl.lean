import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Prowl (CR 702.76)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 702.76** (sole subrule **CR 702.76a**):

1. **Parser, AST, `HasTextChange`, Commander Color Identity (CR 903.4), Negative Parse Guards,
   & Canonical `ToOracle` Round-Trips**:
   - All 10 official Gatherer Prowl cards verified verbatim against Gatherer
     (*Auntie's Snitch*, *Earwig Squad*, *Enigma Thief*, *Knowledge Exploitation*,
     *Latchkey Faerie*, *Morsel Theft*, *Noggin Whack*, *Notorious Throng*,
     *Stinkdrinker Bandit*, *Thieves' Fortune*), both with and without reminder text
   - Synthetic cards covering `{0}`, hybrid, Phyrexian, `{X}` mana & non-mana costs, arbitrary
     non-mana/mixed costs (life, return permanent, sacrifice, discard, mill), static spell grants
     (`"Rogue spells you cast have prowl {B}."`, `"Spells you cast have prowl {U}."`),
     `CastContextPred.prowlPaid` phrasings, and `"with prowl"` / `"without prowl"` predicates
   - `ParamKeywordTag.prowl`, `Keyword.prowl`, `KeywordAbility.prowlCosts` / `hasProwl`,
     `CardDef.prowlCosts` / `hasProwl`, `KeywordAbility.expand`, `Deck.keywordColors` CR 903.4
     Commander color identity, CR 612.2 `HasTextChange` functoriality, and negative parse guards
2. **Core CR 702.76a Shared-Creature-Type Combat-Damage Matrix**:
   - Unmet before combat damage (no prompt, `hasGameStatePriorityAction` false when only prowl
     mana available, printed cost required)
   - Multi-type Creature & Kindred matching: pure Goblin unlocks *Earwig Squad* (`Goblin Rogue`)
     but not *Latchkey Faerie* (`Faerie Rogue`) or *Morsel Theft* (`Kindred Sorcery — Rogue`);
     pure Faerie unlocks *Latchkey Faerie* but not *Earwig Squad*; pure Sphinx unlocks
     *Enigma Thief* (`Sphinx Rogue`); pure Rogue unlocks all; unrelated Bear unlocks none
   - Changeling damage source unlocking any typed Prowl spell; Changeling Prowl spell unlocked by
     any creature-typed source (Bear) while face-down Morph 2/2 (CR 708.2a) unlocks neither;
     creature-typeless Prowl spell never unlocked even by a Changeling
   - Non-creature subtype exclusion (CR 205.3m): sharing only `.equipment` or `.forest` never
     unlocks Prowl
   - Layer-4 creature-type grants on damage source (before vs. after damage), on the spell itself
     (*Maskwood Nexus*, *Leyline of Transformation* per *Enigma Thief* Gatherer ruling 2020-09-25),
     and Layer-3 text change (`Bear → Rogue`) before damage
   - Post-damage persistence after source dies, changes control, or loses creature types
     (*Enigma Thief* Gatherer ruling 2020-09-25), plus opponent/stolen-creature controller isolation
   - Exclusions: noncombat damage (ping & Kindred Goblin spell), blocked combat damage,
     planeswalker & Battle combat damage, 0/prevented damage (*Fog* CR 120.8), partial prevention
     (CR 615.7), Infect combat damage, `lifeTotalCantChange`, next-turn reset, first-strike instant
     casting (*Thieves' Fortune*), and sorcery timing invariance
3. **Iconic Official Gatherer Prowl Cards & Official Rulings**:
   - *Morsel Theft* (prowled `{1}{B}` drains 3 & draws a card with printed stack MV `4`; normal
     cast drains 3 with no draw; CR 707.10 stack copy of prowled *Morsel Theft* also counts as
     prowled and draws a card)
   - *Notorious Throng* (prowled `{5}{U}` creates X 1/1 black Faerie Rogue flying tokens & takes
     an extra turn after this one; normal cast `{3}{U}` creates tokens with no extra turn)
   - *Latchkey Faerie* (prowled `{2}{U}` ETB draws a card; normal cast, direct non-cast entry,
     *Clone*, and bounce-recast-normally CR 400.7 draw nothing; mid-stack kill before ETB resolves
     still draws via CR 400.7d LKI)
   - *Earwig Squad* (prowled `{2}{B}` ETB exiles 3 cards face up from target opponent's library;
     normal cast does not trigger)
   - *Auntie's Snitch* (Gatherer ruling 2008-04-01: graveyard trigger returns it to hand after
     Goblin/Rogue combat damage, then cast for `{1}{B}` Prowl cost that same turn)
   - *Thieves' Fortune* (first-strike combat damage instant `{U}` Prowl), *Stinkdrinker Bandit*
     (`{1}{B}` Prowl, printed stack MV `4`), and *Enigma Thief* (`{3}{U}` Prowl, printed stack
     MV `7`, bouncing opponent's nonland permanent)
4. **CR 107.3b `{X}`, Non-Mana/Mixed Prowl Costs, & Fail-Closed CR 118.3 / 701.17b**:
   - CR 107.3b printed-`{X}` reset when Prowl cost omits `{X}`; late `chooseX` for mana `{X}`
     and non-mana `Pay X life` Prowl costs on non-`{X}` spells
   - Non-mana/mixed Prowl costs (`{0}`, hybrid, Phyrexian, mixed life, sacrifice + unpayable
     guard, discard, return permanent, CR 601.2h mill + CR 701.17b short-library guard, and
     fail-closed CR 118.3 `{T}`)
5. **Static Grants, Multi-Cost, Non-Hand Zones, Adventure, CR 118.9a/d, 118.6a & 601.2f**:
   - Static spell grants, multi-cost `OptionChoiceKind.prowlCost` choice & identical-cost dedup
   - Non-hand zones: Command Zone + CR 903.8 `{2}` commander tax; clean exile permission
     (including casting an opponent's creature from exile while controlling *Maskwood Nexus*);
     clean graveyard permission; Adventure subface isolation
   - CR 118.6a no-mana-cost Suspend Kindred Rogue spell granted Prowl
   - CR 118.9a exclusivity (forced free cast, Flashback, Escape), CR 601.2f cost increases &
     reductions (verifying reduced Prowl cost still satisfies `"if this spell's prowl cost was paid"`),
     and CR 118.9d Kicker + Prowl coexistence
6. **Layers 3 & 6, CR 734.1 Reversal, 2HG & 3-Player FFA, `Agent.choose`, & `replayEvents`**:
   - Layer 6 wildcard & selective `loseKeywords`, `cantHaveKeywords`, `Max speed —` CR 702.178a–b,
     `"with"` / `"without prowl"` predicates, and Layer-3 text change on static Prowl grant
   - CR 734.1 illegal-cast reversal
   - Two-Headed Giant per-player controller isolation (CR 702.76a / 102.3 / 109.5 / 810.5):
     teammate's Rogue combat damage does NOT unlock your Prowl, while your own Rogue does
   - 3-player FFA: combat damage to an opponent who later leaves the game still unlocks Prowl
     (CR 800.4i / *Enigma Thief* ruling 2020-09-25), and CR 800.4a departure mid-`.prowlCost` prompt
   - `Agent.choose` handling `.chooseAlternativeCast _ .prowl` and `.prowlCost`, and
     `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Prowl

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def prMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def prRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def prIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def prPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def prInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def prWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def prWithC (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p .colorless n

private def prAddPerm (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) (tapped : Bool := false)
    (summoningSick : Bool := false) : Game :=
  (g.allocObject card owner .battlefield (some controller)
    (status := { tapped, summoningSick })).1

private def prDealUnblockedCombat (g : Game) (attacker : PlayerId) (defender : PlayerId)
    (attackerIds : Array ObjectId) : Game :=
  let gAtk := skipToPending g .declareAttackers 40
  let gDecl := mustApply gAtk attacker (.declareAttackers attackerIds (some defender))
  let gBlk := skipToPending gDecl .declareBlockers 40
  let gNoBlk := mustApply gBlk defender (.declareBlockers #[])
  skipTo gNoBlk .postcombatMain 60

-- Verbatim official Gatherer Prowl fixtures (all 10 printed Prowl cards)

private def prAuntiesSnitch : CardDef :=
  fromOracle [
    "Auntie's Snitch",
    "{2}{B}",
    "Creature — Goblin Rogue",
    "3/1",
    "This creature can't block.",
    "Prowl {1}{B} (You may cast this for its prowl cost if you dealt combat damage to a player this turn with a Goblin or Rogue.)",
    "Whenever a Goblin or Rogue you control deals combat damage to a player, if this card is in your graveyard, you may return this card to your hand."
  ]

private def prEarwigSquad : CardDef :=
  fromOracle [
    "Earwig Squad",
    "{3}{B}{B}",
    "Creature — Goblin Rogue",
    "5/3",
    "Prowl {2}{B} (You may cast this for its prowl cost if you dealt combat damage to a player this turn with a Goblin or Rogue.)",
    "When this creature enters, if its prowl cost was paid, search target opponent's library for three cards and exile them. Then that player shuffles."
  ]

private def prEnigmaThief : CardDef :=
  fromOracle [
    "Enigma Thief",
    "{5}{U}{U}",
    "Creature — Sphinx Rogue",
    "5/5",
    "Prowl {3}{U} (You may cast this spell for its prowl cost if you dealt combat damage to a player this turn with a Sphinx or Rogue.)",
    "Flying",
    "When this creature enters, for each opponent, return up to one target nonland permanent that player controls to its owner's hand."
  ]

private def prKnowledgeExploitation : CardDef :=
  fromOracle [
    "Knowledge Exploitation",
    "{5}{U}{U}",
    "Kindred Sorcery — Rogue",
    "Prowl {3}{U} (You may cast this for its prowl cost if you dealt combat damage to a player this turn with a Rogue.)",
    "Search target opponent's library for an instant or sorcery card. You may cast that card without paying its mana cost. Then that player shuffles."
  ]

private def prLatchkeyFaerie : CardDef :=
  fromOracle [
    "Latchkey Faerie",
    "{3}{U}",
    "Creature — Faerie Rogue",
    "3/1",
    "Flying",
    "Prowl {2}{U} (You may cast this for its prowl cost if you dealt combat damage to a player this turn with a Faerie or Rogue.)",
    "When this creature enters, if its prowl cost was paid, draw a card."
  ]

private def prMorselTheft : CardDef :=
  fromOracle [
    "Morsel Theft",
    "{2}{B}{B}",
    "Kindred Sorcery — Rogue",
    "Prowl {1}{B} (You may cast this for its prowl cost if you dealt combat damage to a player this turn with a Rogue.)",
    "Target player loses 3 life and you gain 3 life. If this spell's prowl cost was paid, draw a card."
  ]

private def prNogginWhack : CardDef :=
  fromOracle [
    "Noggin Whack",
    "{2}{B}{B}",
    "Kindred Sorcery — Rogue",
    "Prowl {1}{B} (You may cast this for its prowl cost if you dealt combat damage to a player this turn with a Rogue.)",
    "Target player reveals three cards from their hand. You choose two of them. That player discards those cards."
  ]

private def prNotoriousThrong : CardDef :=
  fromOracle [
    "Notorious Throng",
    "{3}{U}",
    "Kindred Sorcery — Rogue",
    "Prowl {5}{U} (You may cast this for its prowl cost if you dealt combat damage to a player this turn with a Rogue.)",
    "Create X 1/1 black Faerie Rogue creature tokens with flying, where X is the damage dealt to your opponents this turn. If this spell's prowl cost was paid, take an extra turn after this one."
  ]

private def prStinkdrinkerBandit : CardDef :=
  fromOracle [
    "Stinkdrinker Bandit",
    "{3}{B}",
    "Creature — Goblin Rogue",
    "2/1",
    "Prowl {1}{B} (You may cast this for its prowl cost if you dealt combat damage to a player this turn with a Goblin or Rogue.)",
    "Whenever a Rogue you control attacks and isn't blocked, it gets +2/+1 until end of turn."
  ]

private def prThievesFortune : CardDef :=
  fromOracle [
    "Thieves' Fortune",
    "{2}{U}",
    "Kindred Instant — Rogue",
    "Prowl {U} (You may cast this for its prowl cost if you dealt combat damage to a player this turn with a Rogue.)",
    "Look at the top four cards of your library. Put one of them into your hand and the rest on the bottom of your library in any order."
  ]

-- Synthetic combat, subtype, and interaction fixtures

private def prPureRogue : CardDef :=
  fromOracle ["Synthetic Pure Rogue", "{B}", "Creature — Human Rogue", "2/2"]

private def prPureGoblin : CardDef :=
  fromOracle ["Synthetic Pure Goblin", "{R}", "Creature — Goblin", "2/2"]

private def prPureFaerie : CardDef :=
  fromOracle ["Synthetic Pure Faerie", "{U}", "Creature — Faerie", "2/2"]

private def prPureSphinx : CardDef :=
  fromOracle ["Synthetic Pure Sphinx", "{3}{U}", "Creature — Sphinx", "3/3"]

private def prFirstStrikeRogue : CardDef :=
  fromOracle ["Synthetic Swift Rogue", "{1}{B}", "Creature — Human Rogue", "2/2", "First strike"]

private def prInfectRogue : CardDef :=
  fromOracle ["Synthetic Infect Rogue", "{1}{B}", "Creature — Phyrexian Rogue", "2/2", "Infect"]

private def prPingRogue : CardDef :=
  fromOracle ["Synthetic Ping Rogue", "{1}{R}", "Creature — Goblin Rogue", "1/1", "{T}: This creature deals 1 damage to target player."]

private def prChangeling : CardDef :=
  fromOracle ["Synthetic Changeling", "{1}{U}", "Creature — Shapeshifter", "2/2", "Changeling"]

private def prBear : CardDef :=
  fromOracle ["Synthetic Bear", "{1}{G}", "Creature — Bear", "2/2"]

private def prHillGiant : CardDef :=
  fromOracle ["Synthetic Hill Giant", "{3}{R}", "Creature — Giant", "3/3"]

private def prMorphRogue : CardDef :=
  fromOracle ["Synthetic Morph Rogue", "{2}{B}", "Creature — Human Rogue", "2/2", "Morph {1}{B}"]

private def prTwincast : CardDef :=
  fromOracle [
    "Synthetic Spell Copier", "{U}{U}", "Instant",
    "Copy target instant or sorcery spell. You may choose new targets for the copy."
  ]

private def prBounce : CardDef :=
  fromOracle ["Synthetic Unsummon", "{U}", "Instant", "Return target creature to its owner's hand."]

private def prKill : CardDef :=
  fromOracle ["Synthetic Murder", "{B}", "Instant", "Destroy target creature."]

private def prRogueProwlGrant : CardDef :=
  fromOracle [
    "Synthetic Rogue Prowl Mentor", "{1}{B}", "Creature — Human Rogue", "2/2",
    "Rogue spells you cast have prowl {B}."
  ]

private def prAllSpellProwlGrant : CardDef :=
  fromOracle [
    "Synthetic Universal Prowl Conduit", "{2}{U}", "Artifact",
    "Spells you cast have prowl {U}."
  ]

private def prMaskwoodNexus : CardDef :=
  fromOracle [
    "Synthetic Maskwood Nexus", "{4}", "Artifact",
    "Creatures you control are every creature type. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."
  ]

private def prLeylineOfTransformation : CardDef :=
  fromOracle [
    "Synthetic Leyline of Transformation", "{2}{U}{U}", "Enchantment",
    "As this enchantment enters, choose a creature type.",
    "Creatures you control are the chosen type in addition to their other types. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."
  ]

private def prStackView (p : PlayerId) (c : CardDef) : GameObject :=
  { id := ⟨9999⟩, owner := p, controller := some p, zone := .stack, printed := c }

-- =============================================================================
-- 1. Parser, AST, Color Identity, Text Changes, Negative Guards, & Round-Trips
-- =============================================================================

#guard
  let officialCards : Array CardDef := #[
    prAuntiesSnitch, prEarwigSquad, prEnigmaThief, prKnowledgeExploitation,
    prLatchkeyFaerie, prMorselTheft, prNogginWhack, prNotoriousThrong,
    prStinkdrinkerBandit, prThievesFortune
  ]
  let allOfficialOk := officialCards.all fun c =>
    prRoundtripOk c && c.hasProwl && c.prowlCosts.size == 1 &&
      c.keywords.any (fun k => k.matchesTag (.param .prowl))
  let noReminder : CardDef :=
    fromOracle [
      "Morsel Theft",
      "{2}{B}{B}",
      "Kindred Sorcery — Rogue",
      "Prowl {1}{B}",
      "Target player loses 3 life and you gain 3 life. If this spell's prowl cost was paid, draw a card."
    ]
  let noReminderEq := noReminder == prMorselTheft
  -- Synthetic cost variants: {0}, hybrid, Phyrexian, {X}, non-mana/mixed, static grant, predicates
  let synthZero : CardDef := fromOracle ["Synthetic Zero Prowl", "{3}{B}", "Kindred Sorcery — Rogue", "Prowl {0}", "Draw a card."]
  let synthHyb : CardDef := fromOracle ["Synthetic Hybrid Prowl", "{3}{U}{B}", "Kindred Instant — Rogue", "Prowl {U/B}", "Draw a card."]
  let synthPhyr : CardDef := fromOracle ["Synthetic Phyrexian Prowl", "{3}{B}", "Kindred Instant — Rogue", "Prowl {B/P}", "Draw a card."]
  let synthLife : CardDef := fromOracle ["Synthetic Life Prowl", "{3}{B}", "Kindred Sorcery — Rogue", "Prowl—{B}, Pay 2 life.", "Draw a card."]
  let synthBounce : CardDef := fromOracle ["Synthetic Bounce Prowl", "{3}{U}", "Kindred Instant — Rogue", "Prowl—Return a blue creature you control to its owner's hand.", "Draw a card."]
  let synthSac : CardDef := fromOracle ["Synthetic Sac Prowl", "{3}{B}", "Kindred Sorcery — Rogue", "Prowl—Sacrifice a creature.", "Draw a card."]
  let synthDisc : CardDef := fromOracle ["Synthetic Disc Prowl", "{3}{B}", "Kindred Sorcery — Rogue", "Prowl—Discard a card.", "Draw a card."]
  let synthMill : CardDef := fromOracle ["Synthetic Mill Prowl", "{3}{U}", "Kindred Sorcery — Rogue", "Prowl—Mill two cards.", "Draw a card."]
  let synthXLife : CardDef := fromOracle ["Synthetic X Life Prowl", "{4}{B}", "Kindred Sorcery — Rogue", "Prowl—Pay X life.", "Target player loses X life."]
  let synthWithPred : CardDef := fromOracle ["Synthetic Prowl Watcher", "{2}{B}", "Creature — Goblin Rogue", "2/2", "Creatures you control with prowl get +1/+1."]
  let synthWithoutPred : CardDef := fromOracle ["Synthetic Non-Prowl Watcher", "{2}{B}", "Creature — Goblin Rogue", "2/2", "Creatures you control without prowl get +1/+1."]
  let synthThatPaid : CardDef := fromOracle ["Synthetic That Prowl Paid", "{2}{U}", "Creature — Faerie Rogue", "2/2", "Whenever you cast a spell, if that spell's prowl cost was paid, draw a card."]
  let synthsOk :=
    [synthZero, synthHyb, synthPhyr, synthLife, synthBounce, synthSac, synthDisc, synthMill,
      synthXLife, prRogueProwlGrant, prAllSpellProwlGrant, synthWithPred, synthWithoutPred,
      synthThatPaid].all prRoundtripOk
  -- Keyword tag, expand, Commander color identity (CR 903.4), and CR 612.2 HasTextChange
  let blackCost : CostSpec := CostSpec.ofMana { symbols := #[.colored .black] }
  let tagOk :=
    ParamKeywordTag.ofOracle? "prowl" == some .prowl &&
    ParamKeywordTag.ofOracle? "Prowl" == some .prowl &&
    ParamKeywordTag.prowl.oracleName == "prowl" &&
    Keyword.prowl blackCost == .prowl blackCost
  let exp := KeywordAbility.expand (.prowl blackCost)
  let expandOk :=
    exp.alternativeCosts.size == 1 &&
    exp.staticAbilities.isEmpty && exp.triggeredAbilities.isEmpty &&
    exp.activatedAbilities.isEmpty && exp.specialActions.isEmpty &&
    exp.additionalCosts.isEmpty && exp.spellInstructions.isEmpty &&
    (exp.alternativeCosts[0]?.bind (·.keywordTag?)) == some .prowl
  let colorlessBlueProwl : CardDef :=
    fromOracle ["Synthetic Colorless Prowl", "{4}", "Artifact Creature — Construct Rogue", "2/2", "Prowl {U}"]
  let colorIdOk :=
    faceFullColorIdentity colorlessBlueProwl == ColorSet.singleton .blue
  let tcKw :=
    synthBounce.keywords.map (HasTextChange.applyTextChanges #[.replaceColorWord .blue .red])
  let tcChanged : CardDef := { synthBounce with keywords := tcKw }
  let textChangeOk :=
    tcChanged.renderFullOracle.contains "red" && !tcChanged.renderFullOracle.contains "blue"
  -- Negative parse guards: malformed bare "Prowl" / "Prowl—" must NOT parse as prowl,
  -- and card names containing "Prowl" / "Prowler" must NOT falsely produce KeywordAbility.prowl.
  let badBare := parseOracleCard "Synthetic Bad Prowl\n{2}{B}\nKindred Sorcery — Rogue\nProwl"
  let badDash := parseOracleCard "Synthetic Bad Dash Prowl\n{2}{B}\nKindred Sorcery — Rogue\nProwl—"
  let badBareOk := match badBare with | .ok c => !c.hasProwl | .error _ => true
  let badDashOk := match badDash with | .ok c => !c.hasProwl | .error _ => true
  let nameNotKw : CardDef :=
    fromOracle ["Desolation Prowler", "{2}{B}", "Creature — Cat Rogue", "2/2"]
  let nameGuardOk := !nameNotKw.hasProwl && prRoundtripOk nameNotKw
  allOfficialOk && noReminderEq && synthsOk && tagOk && expandOk && colorIdOk && textChangeOk &&
    badBareOk && badDashOk && nameGuardOk

-- =============================================================================
-- 2. Core CR 702.76a Shared-Creature-Type Combat-Damage Matrix
-- =============================================================================

#guard
  let g0 := prMain
  let earwigView := prStackView ⟨0⟩ prEarwigSquad
  let latchkeyView := prStackView ⟨0⟩ prLatchkeyFaerie
  let enigmaView := prStackView ⟨0⟩ prEnigmaThief
  let morselView := prStackView ⟨0⟩ prMorselTheft
  -- (a) Fresh turn: prowlConditionMet = false, priority action false with only prowl mana,
  --     casting Morsel Theft with {2}{B}{B} does NOT offer Prowl prompt.
  let gOnlyProwlMana := addToHand (prWithC (withMana g0 ⟨0⟩ .black 1) ⟨0⟩ 1) prMorselTheft ⟨0⟩
  let noPrioBefore :=
    !gOnlyProwlMana.hasGameStatePriorityAction ⟨0⟩ && !g0.prowlConditionMet ⟨0⟩ morselView
  let gFullMana := addToHand (prWithC (withMana g0 ⟨0⟩ .black 2) ⟨0⟩ 2) prMorselTheft ⟨0⟩
  let gCastNoProwl := mustApply gFullMana ⟨0⟩ (.cast (handCardNamed gFullMana ⟨0⟩ "Morsel Theft").id)
  let noPromptBefore := gCastNoProwl.pending == .chooseTargets ⟨0⟩
  -- (b) Multi-type Creature & Kindred matching:
  --     Pure Goblin -> unlocks Earwig Squad (Goblin Rogue), NOT Latchkey Faerie / Enigma Thief / Morsel Theft!
  let gGob0 := prAddPerm g0 prPureGoblin ⟨0⟩ ⟨0⟩
  let gAfterGob := prDealUnblockedCombat gGob0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gGob0 "Synthetic Pure Goblin").id]
  let gobMatchOk :=
    gAfterGob.prowlConditionMet ⟨0⟩ earwigView &&
    !gAfterGob.prowlConditionMet ⟨0⟩ latchkeyView &&
    !gAfterGob.prowlConditionMet ⟨0⟩ enigmaView &&
    !gAfterGob.prowlConditionMet ⟨0⟩ morselView &&
    !gAfterGob.prowlConditionMet ⟨1⟩ earwigView
  --     Pure Faerie -> unlocks Latchkey Faerie (Faerie Rogue), NOT Earwig Squad or Morsel Theft!
  let gFae0 := prAddPerm g0 prPureFaerie ⟨0⟩ ⟨0⟩
  let gAfterFae := prDealUnblockedCombat gFae0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gFae0 "Synthetic Pure Faerie").id]
  let faeMatchOk :=
    gAfterFae.prowlConditionMet ⟨0⟩ latchkeyView &&
    !gAfterFae.prowlConditionMet ⟨0⟩ earwigView &&
    !gAfterFae.prowlConditionMet ⟨0⟩ morselView
  --     Pure Sphinx -> unlocks Enigma Thief (Sphinx Rogue), NOT Earwig Squad or Morsel Theft!
  let gSph0 := prAddPerm g0 prPureSphinx ⟨0⟩ ⟨0⟩
  let gAfterSph := prDealUnblockedCombat gSph0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gSph0 "Synthetic Pure Sphinx").id]
  let sphMatchOk :=
    gAfterSph.prowlConditionMet ⟨0⟩ enigmaView &&
    !gAfterSph.prowlConditionMet ⟨0⟩ earwigView &&
    !gAfterSph.prowlConditionMet ⟨0⟩ morselView
  --     Pure Rogue -> unlocks ALL four! Unrelated Bear -> unlocks NONE!
  let gRog0 := prAddPerm g0 prPureRogue ⟨0⟩ ⟨0⟩
  let gAfterRog := prDealUnblockedCombat gRog0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gRog0 "Synthetic Pure Rogue").id]
  let rogMatchOk :=
    gAfterRog.prowlConditionMet ⟨0⟩ earwigView &&
    gAfterRog.prowlConditionMet ⟨0⟩ latchkeyView &&
    gAfterRog.prowlConditionMet ⟨0⟩ enigmaView &&
    gAfterRog.prowlConditionMet ⟨0⟩ morselView
  let gBear0 := prAddPerm g0 prBear ⟨0⟩ ⟨0⟩
  let gAfterBear := prDealUnblockedCombat gBear0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gBear0 "Synthetic Bear").id]
  let bearNoneOk :=
    !gAfterBear.prowlConditionMet ⟨0⟩ earwigView &&
    !gAfterBear.prowlConditionMet ⟨0⟩ latchkeyView &&
    !gAfterBear.prowlConditionMet ⟨0⟩ enigmaView &&
    !gAfterBear.prowlConditionMet ⟨0⟩ morselView
  -- (c) Changeling, face-down Morph 2/2 (CR 708.2a), and creature-typeless spells:
  let gCh0 := prAddPerm g0 prChangeling ⟨0⟩ ⟨0⟩
  let gAfterCh := prDealUnblockedCombat gCh0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gCh0 "Synthetic Changeling").id]
  let typelessSorcery : CardDef :=
    fromOracle ["Synthetic Typeless Prowl", "{3}{B}", "Sorcery", "Prowl {B}", "You gain 1 life."]
  let changelingProwl : CardDef :=
    fromOracle ["Synthetic Changeling Prowl", "{4}{U}", "Kindred Sorcery — Shapeshifter", "Changeling", "Prowl {U}", "You gain 1 life."]
  let (gFd0, fdObj) := g0.allocObject prMorphRogue ⟨0⟩ .battlefield (some ⟨0⟩)
    { summoningSick := false, faceDown := true }
  let gAfterFd := prDealUnblockedCombat gFd0 ⟨0⟩ ⟨1⟩ #[fdObj.id]
  let changelingAndMorphOk :=
    gAfterCh.prowlConditionMet ⟨0⟩ morselView &&
    gAfterCh.prowlConditionMet ⟨0⟩ enigmaView &&
    !gAfterCh.prowlConditionMet ⟨0⟩ (prStackView ⟨0⟩ typelessSorcery) &&
    gAfterBear.prowlConditionMet ⟨0⟩ (prStackView ⟨0⟩ changelingProwl) &&
    !gAfterFd.prowlConditionMet ⟨0⟩ morselView &&
    !gAfterFd.prowlConditionMet ⟨0⟩ (prStackView ⟨0⟩ changelingProwl)
  -- (d) Non-creature subtype exclusion (CR 205.3m / 702.76a):
  --     Sharing only `.equipment` or `.forest` NEVER unlocks Prowl!
  let eqConstruct : CardDef :=
    fromOracle ["Synthetic Equip Construct", "{2}", "Artifact Creature — Equipment Construct", "2/2"]
  let eqGoblinProwl : CardDef :=
    fromOracle ["Synthetic Equip Goblin", "{3}{R}", "Artifact Creature — Equipment Goblin", "2/2", "Prowl {R}"]
  let gEq0 := prAddPerm g0 eqConstruct ⟨0⟩ ⟨0⟩
  let gAfterEq := prDealUnblockedCombat gEq0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gEq0 "Synthetic Equip Construct").id]
  let forestElem : CardDef :=
    fromOracle ["Synthetic Forest Elemental", "{2}{G}", "Land Creature — Forest Elemental", "2/2"]
  let forestDryadProwl : CardDef :=
    fromOracle ["Synthetic Forest Dryad", "{3}{G}", "Land Creature — Forest Dryad", "2/2", "Prowl {G}"]
  let gFor0 := prAddPerm g0 forestElem ⟨0⟩ ⟨0⟩
  let gAfterFor := prDealUnblockedCombat gFor0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gFor0 "Synthetic Forest Elemental").id]
  let noncreatureSubtypeExcluded :=
    !gAfterEq.prowlConditionMet ⟨0⟩ (prStackView ⟨0⟩ eqGoblinProwl) &&
    !gAfterFor.prowlConditionMet ⟨0⟩ (prStackView ⟨0⟩ forestDryadProwl)
  -- (e) Layer 4 creature-type grants on damage source (before vs. after) AND on the spell itself
  --     (*Maskwood Nexus* & *Leyline of Transformation* per Enigma Thief ruling 2020-09-25),
  --     plus Layer 3 text change on damage source before damage!
  let grantRogue : CardDef := fromOracle [
    "Synthetic Rogue Mask", "{1}", "Artifact",
    "Creatures you control are Rogues in addition to their other types."
  ]
  let gL4Pre := prAddPerm (prAddPerm g0 prBear ⟨0⟩ ⟨0⟩) grantRogue ⟨0⟩ ⟨0⟩
  let gL4PreDone := prDealUnblockedCombat gL4Pre ⟨0⟩ ⟨1⟩ #[(namedPermanent gL4Pre "Synthetic Bear").id]
  let gL4Post := prAddPerm gAfterBear grantRogue ⟨0⟩ ⟨0⟩
  -- Maskwood Nexus makes Enigma Thief (creature spell you control) all creature types -> Bear unlocks it!
  let gMask0 := prAddPerm gAfterBear prMaskwoodNexus ⟨0⟩ ⟨0⟩
  let gMask1 := addToHand (prWithC (withMana gMask0 ⟨0⟩ .blue 1) ⟨0⟩ 3) prEnigmaThief ⟨0⟩
  let maskSpellPrio := gMask1.hasGameStatePriorityAction ⟨0⟩
  let gMask2 := mustApply gMask1 ⟨0⟩ (.cast (handCardNamed gMask1 ⟨0⟩ "Enigma Thief").id)
  -- Leyline of Transformation choosing Bear makes Enigma Thief a Bear on the stack -> Bear unlocks it!
  let (gLey0, _) := gAfterBear.allocObject prLeylineOfTransformation ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { chosenCreatureType := some .bear })
  let gLey1 := addToHand (prWithC (withMana gLey0 ⟨0⟩ .blue 1) ⟨0⟩ 3) prEnigmaThief ⟨0⟩
  let gLey2 := mustApply gLey1 ⟨0⟩ (.cast (handCardNamed gLey1 ⟨0⟩ "Enigma Thief").id)
  -- Layer 3 text change on Bear (`Bear → Rogue`) before combat damage unlocks Morsel Theft!
  let gTcBear0 := prAddPerm g0 prBear ⟨0⟩ ⟨0⟩
  let tcBearId := (namedPermanent gTcBear0 "Synthetic Bear").id
  let gTcBear1 := gTcBear0.createEffect
    (.layered (.objects #[tcBearId]) (.text (.replaceCreatureType .bear .rogue)) .untilEndOfTurn)
  let gTcBearDone := prDealUnblockedCombat gTcBear1 ⟨0⟩ ⟨1⟩ #[tcBearId]
  let layer34SpellOk :=
    gL4PreDone.prowlConditionMet ⟨0⟩ morselView &&
    !gL4Post.prowlConditionMet ⟨0⟩ morselView &&
    maskSpellPrio && gMask2.pending == .chooseAlternativeCast ⟨0⟩ .prowl &&
    gLey2.pending == .chooseAlternativeCast ⟨0⟩ .prowl &&
    gTcBearDone.prowlConditionMet ⟨0⟩ morselView
  -- (f) Post-damage persistence (source dies, changes control, or loses creature types)
  --     and stolen opponent's Rogue controlled by P0!
  let gDead := (gAfterRog.move (namedPermanent gAfterRog "Synthetic Pure Rogue").id (.graveyard ⟨0⟩) none).1
  let gStoleBack := gAfterRog.createEffect
    (.layered (.objects #[(namedPermanent gAfterRog "Synthetic Pure Rogue").id]) (.control ⟨1⟩) .untilEndOfTurn)
  let gLostTypes := gAfterRog.createEffect
    (.layered (.objects #[(namedPermanent gAfterRog "Synthetic Pure Rogue").id])
      (.types .add #[] #[] #[] (removeAllCreatureTypes := true)) .untilEndOfTurn)
  let gStolen0 := prAddPerm g0 prPureRogue ⟨1⟩ ⟨0⟩
  let gAfterStolen := prDealUnblockedCombat gStolen0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gStolen0 "Synthetic Pure Rogue").id]
  let persistenceOk :=
    gDead.prowlConditionMet ⟨0⟩ morselView &&
    gStoleBack.prowlConditionMet ⟨0⟩ morselView &&
    gLostTypes.prowlConditionMet ⟨0⟩ morselView &&
    gAfterStolen.prowlConditionMet ⟨0⟩ morselView &&
    !gAfterStolen.prowlConditionMet ⟨1⟩ morselView
  -- (g) Exclusions & special damage interactions:
  --     noncombat damage, blocked creature damage, planeswalker damage, Battle damage,
  --     prevented/zero damage (CR 120.8), partial prevention (CR 615.7), Infect,
  --     `lifeTotalCantChange`, next-turn reset, first-strike instant casting, sorcery timing!
  let gPing0 := prAddPerm g0 prPingRogue ⟨0⟩ ⟨0⟩
  let gPing1 := mustApply (mustApply gPing0 ⟨0⟩ (.activate (namedPermanent gPing0 "Synthetic Ping Rogue").id 0))
    ⟨0⟩ (.targets #[.player ⟨1⟩])
  let gPingDone := Idle.settle (passBoth gPing1) 40
  let noncombatExcluded := !gPingDone.prowlConditionMet ⟨0⟩ morselView
  -- Blocked combat damage to creature
  let gBlk0 := prAddPerm (prAddPerm g0 prPureRogue ⟨0⟩ ⟨0⟩) prHillGiant ⟨1⟩ ⟨1⟩
  let gBlk1 := mustApply (skipToPending gBlk0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[(namedPermanent gBlk0 "Synthetic Pure Rogue").id] (some ⟨1⟩))
  let gBlk2 := mustApply (skipToPending gBlk1 .declareBlockers 40) ⟨1⟩
    (.declareBlockers #[((namedPermanent gBlk1 "Synthetic Hill Giant").id, (namedPermanent gBlk1 "Synthetic Pure Rogue").id)])
  let gBlkDone := skipTo gBlk2 .postcombatMain 60
  let blockedExcluded := !gBlkDone.prowlConditionMet ⟨0⟩ morselView
  -- Combat damage to planeswalker & Battle
  let pwCard : CardDef := fromOracle ["Synthetic PW", "{3}{U}", "Legendary Planeswalker — Jace", "Loyalty: 4", "+1: Draw a card."]
  let (gPw0, pwObj) := (prAddPerm g0 prPureRogue ⟨0⟩ ⟨0⟩).allocObject pwCard ⟨1⟩ .battlefield (some ⟨1⟩)
    (status := { counters := CounterBag.add #[] .loyalty 4 })
  let gPw1 := mustApply (skipToPending gPw0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[(namedPermanent gPw0 "Synthetic Pure Rogue").id] (some ⟨1⟩) #[] #[some pwObj.id])
  let gPw2 := mustApply (skipToPending gPw1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gPwDone := skipTo gPw2 .postcombatMain 60
  let battleCard : CardDef := fromOracle ["Synthetic Siege", "{2}{R}", "Battle — Siege", "Defense: 4"]
  let (gBat0, batObj) := (prAddPerm g0 prPureRogue ⟨0⟩ ⟨0⟩).allocObject battleCard ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { counters := CounterBag.add #[] .defense 4, protector := some ⟨1⟩ })
  let gBat1 := mustApply (skipToPending gBat0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[(namedPermanent gBat0 "Synthetic Pure Rogue").id] (some ⟨1⟩) #[] #[some batObj.id])
  let gBat2 := mustApply (skipToPending gBat1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gBatDone := skipTo gBat2 .postcombatMain 60
  let pwAndBattleExcluded :=
    !gPwDone.prowlConditionMet ⟨0⟩ morselView && !gBatDone.prowlConditionMet ⟨0⟩ morselView
  -- Prevented (0) damage (CR 120.8) vs. partial prevention (CR 615.7)
  let fogCard : CardDef := fromOracle ["Synthetic Fog", "{G}", "Instant", "Prevent all combat damage that would be dealt this turn."]
  let gPrevH := addToHand (withMana (prAddPerm g0 prPureRogue ⟨0⟩ ⟨0⟩) ⟨0⟩ .green 1) fogCard ⟨0⟩
  let gPrev0 := Idle.settle (passBoth (mustApply (mustApply gPrevH ⟨0⟩
    (.cast (handCardNamed gPrevH ⟨0⟩ "Synthetic Fog").id)) ⟨0⟩ .pay)) 40
  let gPrevDone := prDealUnblockedCombat gPrev0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gPrev0 "Synthetic Pure Rogue").id]
  let gPart0 := (prAddPerm g0 prPureRogue ⟨0⟩ ⟨0⟩).createEffect
    (.prevention {
      id := { kind := .preventDamageGrantedBy, object := none }
      affectedPlayer := ⟨1⟩
      kind := .preventNextDamageToPlayer ⟨1⟩ 1 } .untilEndOfTurn)
  let gPartDone := prDealUnblockedCombat gPart0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gPart0 "Synthetic Pure Rogue").id]
  let preventionOk :=
    !gPrevDone.prowlConditionMet ⟨0⟩ morselView && gPartDone.prowlConditionMet ⟨0⟩ morselView
  -- Infect combat damage to player + lifeTotalCantChange still unlock Prowl
  let gInf0 := prAddPerm g0 prInfectRogue ⟨0⟩ ⟨0⟩
  let gInfDone := prDealUnblockedCombat gInf0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gInf0 "Synthetic Infect Rogue").id]
  let platEmp : CardDef := fromOracle ["Synthetic Emperion", "{8}", "Artifact Creature — Golem", "8/8", "Your life total can't change."]
  let gNoLife0 := prAddPerm (prAddPerm g0 prPureRogue ⟨0⟩ ⟨0⟩) platEmp ⟨1⟩ ⟨1⟩
  let gNoLifeDone := prDealUnblockedCombat gNoLife0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gNoLife0 "Synthetic Pure Rogue").id]
  let infectAndNoLifeOk :=
    gInfDone.prowlConditionMet ⟨0⟩ morselView && (gInfDone.player ⟨1⟩).poison == 2 &&
    gNoLifeDone.prowlConditionMet ⟨0⟩ morselView && (gNoLifeDone.player ⟨1⟩).life == (gNoLife0.player ⟨1⟩).life
  -- Next-turn reset + first-strike instant casting (Thieves' Fortune) + sorcery timing invariance
  let gNextTurn := skipTo (skipTo gAfterRog .end 80) .precombatMain 80
  let nextTurnReset := gNextTurn.turnNumber > gAfterRog.turnNumber && !gNextTurn.prowlConditionMet ⟨0⟩ morselView
  let gFs0 := addToHand (prAddPerm g0 prFirstStrikeRogue ⟨0⟩ ⟨0⟩) prThievesFortune ⟨0⟩
  let gFs1 := mustApply (skipToPending gFs0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[(namedPermanent gFs0 "Synthetic Swift Rogue").id] (some ⟨1⟩))
  let gFs2 := mustApply (skipToPending gFs1 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gFsStep := withMana (skipTo gFs2 .combatDamage 40) ⟨0⟩ .blue 1 -- priority during first-strike combat damage step!
  let fsCastInst := mustApply gFsStep ⟨0⟩ (.cast (handCardNamed gFsStep ⟨0⟩ "Thieves' Fortune").id)
  let gFsSorc := addToHand (prWithC (withMana gFsStep ⟨0⟩ .black 1) ⟨0⟩ 1) prMorselTheft ⟨0⟩
  let fsSorcBlocked := prIsErr (gFsSorc.apply ⟨0⟩ (.cast (handCardNamed gFsSorc ⟨0⟩ "Morsel Theft").id))
  let timingOk :=
    nextTurnReset &&
    fsCastInst.pending == .chooseAlternativeCast ⟨0⟩ .prowl &&
    fsSorcBlocked
  noPrioBefore && noPromptBefore && gobMatchOk && faeMatchOk && sphMatchOk && rogMatchOk &&
    bearNoneOk && changelingAndMorphOk && noncreatureSubtypeExcluded && layer34SpellOk &&
    persistenceOk && noncombatExcluded && blockedExcluded && pwAndBattleExcluded &&
    preventionOk && infectAndNoLifeOk && timingOk

-- =============================================================================
-- 3. Iconic Official Gatherer Prowl Cards & Official Rulings
-- =============================================================================

#guard
  let gRog0 := prAddPerm prMain prPureRogue ⟨0⟩ ⟨0⟩
  let gBase := prDealUnblockedCombat gRog0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gRog0 "Synthetic Pure Rogue").id]
  -- (a) Morsel Theft ({2}{B}{B}, Prowl {1}{B}):
  --     (i) Prowled: drains 3 life, draws a card, preserves printed stack MV = 4 (CR 202.3)!
  let gMt0 := addToHand (prWithC (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 1) prMorselTheft ⟨0⟩
  let gMt1 := mustApply (mustApply gMt0 ⟨0⟩ (.cast (handCardNamed gMt0 ⟨0⟩ "Morsel Theft").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gMt2 := mustApply (mustApply gMt1 ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let mtMv4 :=
    match gMt2.stack.back?.bind (fun e => gMt2.findObject? e.objectId) with
    | some sp => gMt2.objectManaValue sp == 4
    | none => false
  let gMtDone := Idle.settle (passBoth gMt2) 40
  let mtProwledOk :=
    mtMv4 &&
    (gMtDone.player ⟨1⟩).life == (gMt0.player ⟨1⟩).life - 3 &&
    (gMtDone.player ⟨0⟩).life == (gMt0.player ⟨0⟩).life + 3 &&
    (gMtDone.player ⟨0⟩).hand.size == 1 &&
    (gMtDone.player ⟨0⟩).manaPool.black == 0 && (gMtDone.player ⟨0⟩).manaPool.colorless == 0
  --     (ii) Declining Prowl pays printed {2}{B}{B}, drains 3 life, draws NO card!
  let gMtN0 := addToHand (prWithC (withMana gBase ⟨0⟩ .black 2) ⟨0⟩ 2) prMorselTheft ⟨0⟩
  let gMtN1 := mustApply (mustApply (mustApply (mustApply gMtN0 ⟨0⟩
    (.cast (handCardNamed gMtN0 ⟨0⟩ "Morsel Theft").id)) ⟨0⟩
    (.announceAlternativeCast false)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gMtNDone := Idle.settle (passBoth gMtN1) 40
  let mtNormalOk :=
    (gMtNDone.player ⟨1⟩).life == (gMtN0.player ⟨1⟩).life - 3 &&
    (gMtNDone.player ⟨0⟩).life == (gMtN0.player ⟨0⟩).life + 3 &&
    (gMtNDone.player ⟨0⟩).hand.size == 0
  --     (iii) CR 707.10: stack copy of prowled Morsel Theft also counts as prowled & draws a card!
  let gMtCp0 := addToHand (addToHand (prWithC (withMana (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ .blue 2) ⟨0⟩ 1) prMorselTheft ⟨0⟩) prTwincast ⟨0⟩
  let gMtCp1 := mustApply (mustApply (mustApply (mustApply gMtCp0 ⟨0⟩
    (.cast (handCardNamed gMtCp0 ⟨0⟩ "Morsel Theft").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let mtStackId := gMtCp1.stack.back!.objectId
  let gMtCp2 := mustApply (mustApply (mustApply gMtCp1 ⟨0⟩
    (.cast (handCardNamed gMtCp1 ⟨0⟩ prTwincast.name).id)) ⟨0⟩
    (.targets #[.card mtStackId])) ⟨0⟩ .pay
  let gMtCpCopy := passBoth gMtCp2 -- Twincast resolves, copy of Morsel Theft on top of stack!
  let gMtCpCopy2 :=
    if gMtCpCopy.pending != .none then mustApply gMtCpCopy ⟨0⟩ .decline else gMtCpCopy
  let copyStackId := gMtCpCopy2.stack.back!.objectId
  let copyCountsAsProwled :=
    copyStackId != mtStackId && GameEvent.castForProwl gMtCpCopy2.events copyStackId
  let gMtCpAfterCopy := passBoth gMtCpCopy2 -- Copy resolves -> draws 1 card!
  let gMtCpDone := Idle.settle (passBoth gMtCpAfterCopy) 40 -- Original resolves -> draws 2nd card!
  let mtCopyOk :=
    copyCountsAsProwled &&
    (gMtCpAfterCopy.player ⟨0⟩).hand.size == 1 &&
    (gMtCpDone.player ⟨0⟩).hand.size == 2 &&
    (gMtCpDone.player ⟨1⟩).life == (gMtCp0.player ⟨1⟩).life - 6
  -- (b) Notorious Throng ({3}{U}, Prowl {5}{U}):
  --     Prowled creates 2 Faerie Rogue tokens (from 2 Rogue combat damage) AND takes an extra turn!
  let gNt0 := addToHand (prWithC (withMana gBase ⟨0⟩ .blue 1) ⟨0⟩ 5) prNotoriousThrong ⟨0⟩
  let gNt1 := mustApply (mustApply (mustApply gNt0 ⟨0⟩
    (.cast (handCardNamed gNt0 ⟨0⟩ "Notorious Throng").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gNtDone := Idle.settle (passBoth gNt1) 40
  let ntTokens := gNtDone.battlefield.filter fun o =>
    o.printed.isToken && gNtDone.hasSubtype o .faerie && gNtDone.hasSubtype o .rogue
  let gNtNextTurn := skipTo (skipTo gNtDone .end 80) .precombatMain 80
  let ntProwledOk :=
    ntTokens.size == 2 &&
    ntTokens.all (fun o => gNtDone.power o == 1 && gNtDone.toughness o == 1 &&
      gNtDone.hasFlying o && gNtDone.colors o == ColorSet.singleton .black) &&
    gNtNextTurn.activePlayer == ⟨0⟩ -- Extra turn taken by P0!
  --     Normal cast {3}{U}: creates 2 tokens, NO extra turn (turn passes to P1)!
  let gNtN0 := addToHand (prWithC (withMana gBase ⟨0⟩ .blue 1) ⟨0⟩ 3) prNotoriousThrong ⟨0⟩
  let gNtN1 := mustApply (mustApply (mustApply gNtN0 ⟨0⟩
    (.cast (handCardNamed gNtN0 ⟨0⟩ "Notorious Throng").id)) ⟨0⟩
    (.announceAlternativeCast false)) ⟨0⟩ .pay
  let gNtNDone := Idle.settle (passBoth gNtN1) 40
  let gNtNNextTurn := skipTo (skipTo gNtNDone .end 80) .precombatMain 80
  let ntNormalOk :=
    (gNtNDone.battlefield.filter fun o => o.printed.isToken && gNtNDone.hasSubtype o .faerie).size == 2 &&
    gNtNNextTurn.activePlayer == ⟨1⟩
  -- (c) Latchkey Faerie ({3}{U}, Prowl {2}{U}):
  --     Prowled ETB draws 1 card; normal cast, direct entry, Clone, bounce-recast-normal draw 0;
  --     mid-stack kill before ETB resolves still draws 1 via CR 400.7d LKI!
  let gLf0 := addToHand (prWithC (withMana gBase ⟨0⟩ .blue 1) ⟨0⟩ 2) prLatchkeyFaerie ⟨0⟩
  let gLf1 := mustApply (mustApply (mustApply gLf0 ⟨0⟩
    (.cast (handCardNamed gLf0 ⟨0⟩ "Latchkey Faerie").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gLfDone := Idle.settle (passBoth gLf1) 40
  let lfProwledOk := onBattlefield gLfDone "Latchkey Faerie" && (gLfDone.player ⟨0⟩).hand.size == 1
  let gLfN0 := addToHand (prWithC (withMana gBase ⟨0⟩ .blue 1) ⟨0⟩ 3) prLatchkeyFaerie ⟨0⟩
  let gLfN1 := mustApply (mustApply (mustApply gLfN0 ⟨0⟩
    (.cast (handCardNamed gLfN0 ⟨0⟩ "Latchkey Faerie").id)) ⟨0⟩
    (.announceAlternativeCast false)) ⟨0⟩ .pay
  let gLfNDone := Idle.settle (passBoth gLfN1) 40
  let lfNormalOk := onBattlefield gLfNDone "Latchkey Faerie" && (gLfNDone.player ⟨0⟩).hand.size == 0
  let (gLfDir0, dirObj) := gBase.allocObject prLatchkeyFaerie ⟨0⟩ (.hand ⟨0⟩) none
  let gLfDirDone := Idle.settle ((gLfDir0.move dirObj.id .battlefield (some ⟨0⟩)).1) 40
  let lfDirectOk := onBattlefield gLfDirDone "Latchkey Faerie" && (gLfDirDone.player ⟨0⟩).hand.size == 0
  -- Clone of prowled Latchkey Faerie: Clone was NOT prowled -> draws 0!
  let cloneCard : CardDef := fromOracle [
    "Synthetic Clone", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]
  let gClBase := emptyHand gLfDone ⟨0⟩
  let lfBfId := (namedPermanent gClBase "Latchkey Faerie").id
  let gCl0 := addToHand (prWithC (withMana gClBase ⟨0⟩ .blue 1) ⟨0⟩ 3) cloneCard ⟨0⟩
  let gCl1 := mustApply (mustApply gCl0 ⟨0⟩ (.cast (handCardNamed gCl0 ⟨0⟩ "Synthetic Clone").id)) ⟨0⟩ .pay
  let gCl2 := passBoth gCl1
  let gClDone : Game :=
    match gCl2.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      match choices.find? (fun (c : ReplacementId) =>
          c.kind == ReplacementEffectKind.entersAsCopy && c.grantor == some lfBfId) with
      | some cId => Idle.settle (mustApply gCl2 ⟨0⟩ (.chooseReplacement cId)) 40
      | none => Idle.settle gCl2 40
    | _ => Idle.settle gCl2 40
  let lfCloneOk :=
    (gClDone.battlefield.filter (fun o => gClDone.name o == "Latchkey Faerie")).size == 2 &&
    (gClDone.player ⟨0⟩).hand.size == 0
  -- Bounce & recast normally (CR 400.7): draws 0!
  let gBr0 := addToHand (withMana gClBase ⟨0⟩ .blue 1) prBounce ⟨0⟩
  let gBr1 := mustApply (mustApply (mustApply gBr0 ⟨0⟩ (.cast (handCardNamed gBr0 ⟨0⟩ prBounce.name).id))
    ⟨0⟩ (.targets #[.permanent lfBfId])) ⟨0⟩ .pay
  let gBr2 := prWithC (withMana (Idle.settle (passBoth gBr1) 40) ⟨0⟩ .blue 1) ⟨0⟩ 3
  let gBr3 := mustApply (mustApply (mustApply gBr2 ⟨0⟩
    (.cast (handCardNamed gBr2 ⟨0⟩ "Latchkey Faerie").id)) ⟨0⟩
    (.announceAlternativeCast false)) ⟨0⟩ .pay
  let gBrDone := Idle.settle (passBoth gBr3) 40
  let lfBounceRecastOk := onBattlefield gBrDone "Latchkey Faerie" && (gBrDone.player ⟨0⟩).hand.size == 0
  -- Mid-stack kill of prowled Latchkey Faerie before ETB resolves -> still draws 1 (CR 400.7d LKI)!
  let gLfK0 := addToHand (addToHand (withMana (prWithC (withMana gBase ⟨0⟩ .blue 1) ⟨0⟩ 2) ⟨1⟩ .black 1) prLatchkeyFaerie ⟨0⟩) prKill ⟨1⟩
  let gLfK1 := mustApply (mustApply (mustApply gLfK0 ⟨0⟩
    (.cast (handCardNamed gLfK0 ⟨0⟩ "Latchkey Faerie").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gLfKOnBf := passBoth gLfK1
  let lfLiveId := (namedPermanent gLfKOnBf "Latchkey Faerie").id
  let gLfK2 := mustApply gLfKOnBf ⟨0⟩ .pass
  let gLfK3 := mustApply (mustApply (mustApply gLfK2 ⟨1⟩
    (.cast (handCardNamed gLfK2 ⟨1⟩ prKill.name).id)) ⟨1⟩ (.targets #[.permanent lfLiveId])) ⟨1⟩ .pay
  let gLfKDone := Idle.settle (passBoth (Idle.settle (passBoth gLfK3) 40)) 40
  let lfLkiKillOk := !onBattlefield gLfKDone "Latchkey Faerie" && (gLfKDone.player ⟨0⟩).hand.size == 1
  -- (d) Earwig Squad ({3}{B}{B}, Prowl {2}{B}): prowled exiles 3 cards face up from opponent's library;
  --     normal cast does not trigger!
  let gEs0 := addToHand (prWithC (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 2) prEarwigSquad ⟨0⟩
  let oppLibBefore := (gEs0.player ⟨1⟩).library.size
  let gEs1 := mustApply (mustApply (mustApply gEs0 ⟨0⟩
    (.cast (handCardNamed gEs0 ⟨0⟩ "Earwig Squad").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gEsEtb := passBoth gEs1
  let gEsTgt := mustApply gEsEtb ⟨0⟩ (.targets #[.player ⟨1⟩])
  let gEsSearch := passBoth gEsTgt
  let oppTop3 := (gEsSearch.player ⟨1⟩).library.extract 0 3
  let gEsDone := Idle.settle (mustApply gEsSearch ⟨0⟩ (.choosePermanents oppTop3)) 40
  let esProwledOk :=
    onBattlefield gEsDone "Earwig Squad" &&
    (gEsDone.player ⟨1⟩).library.size == oppLibBefore - 3 &&
    (gEsDone.zoneObjects .exile).size == 3 &&
    (gEsDone.zoneObjects .exile).all (!·.status.faceDown) -- Gatherer ruling 2013-06-07: face up!
  let gEsN0 := addToHand (prWithC (withMana gBase ⟨0⟩ .black 2) ⟨0⟩ 3) prEarwigSquad ⟨0⟩
  let gEsN1 := mustApply (mustApply (mustApply gEsN0 ⟨0⟩
    (.cast (handCardNamed gEsN0 ⟨0⟩ "Earwig Squad").id)) ⟨0⟩
    (.announceAlternativeCast false)) ⟨0⟩ .pay
  let gEsNDone := Idle.settle (passBoth gEsN1) 40
  let esNormalOk :=
    onBattlefield gEsNDone "Earwig Squad" && (gEsNDone.zoneObjects .exile).isEmpty
  -- (e) Auntie's Snitch (Gatherer ruling 2008-04-01):
  --     Starts in graveyard -> Goblin deals combat damage -> graveyard trigger returns it to hand
  --     -> immediately cast for its Prowl {1}{B} cost that same turn!
  let gAs0 := addToGraveyard (prAddPerm prMain prPureGoblin ⟨0⟩ ⟨0⟩) prAuntiesSnitch ⟨0⟩
  let gAsAtk := mustApply (skipToPending gAs0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[(namedPermanent gAs0 "Synthetic Pure Goblin").id] (some ⟨1⟩))
  let gAsBlk := mustApply (skipToPending gAsAtk .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gAsDmg := skipTo gAsBlk .combatDamage 40 -- trigger on stack!
  let gAsOpt := passBoth gAsDmg
  let gAsRet :=
    match gAsOpt.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => Idle.settle (mustApply gAsOpt ⟨0⟩ .accept) 40
    | _ => Idle.settle gAsOpt 40
  let gAsMain := prWithC (withMana (skipTo gAsRet .postcombatMain 40) ⟨0⟩ .black 1) ⟨0⟩ 1
  let asReturnedToHand := prInHand gAsMain ⟨0⟩ "Auntie's Snitch"
  let gAsCast := mustApply (mustApply (mustApply gAsMain ⟨0⟩
    (.cast (handCardNamed gAsMain ⟨0⟩ "Auntie's Snitch").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gAsDone := Idle.settle (passBoth gAsCast) 40
  let auntiesSnitchOk :=
    asReturnedToHand && onBattlefield gAsDone "Auntie's Snitch" &&
    (gAsDone.player ⟨0⟩).manaPool.black == 0 && (gAsDone.player ⟨0⟩).manaPool.colorless == 0
  -- (f) Enigma Thief ({5}{U}{U}, Prowl {3}{U}) preserving printed stack MV = 7 and bouncing
  --     opponent's nonland permanent, plus Stinkdrinker Bandit ({3}{B}, Prowl {1}{B}, MV = 4)!
  let gEt0 := addToHand (prAddPerm (prWithC (withMana gBase ⟨0⟩ .blue 1) ⟨0⟩ 3) prBear ⟨1⟩ ⟨1⟩) prEnigmaThief ⟨0⟩
  let gEt1 := mustApply (mustApply (mustApply gEt0 ⟨0⟩
    (.cast (handCardNamed gEt0 ⟨0⟩ "Enigma Thief").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let etMv7 :=
    match gEt1.stack.back?.bind (fun e => gEt1.findObject? e.objectId) with
    | some sp => gEt1.objectManaValue sp == 7
    | none => false
  let gEtEtb := passBoth gEt1
  let gEtTgt := mustApply gEtEtb ⟨0⟩ (.targets #[.permanent (namedPermanent gEtEtb "Synthetic Bear").id])
  let gEtDone := Idle.settle (passBoth gEtTgt) 40
  let enigmaThiefOk :=
    etMv7 && onBattlefield gEtDone "Enigma Thief" &&
    !onBattlefield gEtDone "Synthetic Bear" && prInHand gEtDone ⟨1⟩ "Synthetic Bear"
  let gSb0 := addToHand (prWithC (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 1) prStinkdrinkerBandit ⟨0⟩
  let gSb1 := mustApply (mustApply (mustApply gSb0 ⟨0⟩
    (.cast (handCardNamed gSb0 ⟨0⟩ "Stinkdrinker Bandit").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let sbMv4 :=
    match gSb1.stack.back?.bind (fun e => gSb1.findObject? e.objectId) with
    | some sp => gSb1.objectManaValue sp == 4
    | none => false
  let gSbDone := Idle.settle (passBoth gSb1) 40
  let stinkdrinkerOk := sbMv4 && onBattlefield gSbDone "Stinkdrinker Bandit"
  -- (g) Noggin Whack ({2}{B}{B}, Prowl {1}{B}): opponent reveals 3 of 4 cards in hand, P0 chooses
  --     2 of those 3 to discard (plus Gatherer ruling 2008-04-01 when opponent has 2 cards)!
  let gNw0 := addToHand (addToHand (addToHand (addToHand (addToHand
    (prWithC (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 1) prNogginWhack ⟨0⟩)
    prBear ⟨1⟩) prHillGiant ⟨1⟩) prPureGoblin ⟨1⟩) prPureFaerie ⟨1⟩
  let gNw1 := mustApply (mustApply (mustApply (mustApply gNw0 ⟨0⟩
    (.cast (handCardNamed gNw0 ⟨0⟩ "Noggin Whack").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gNwRev := passBoth gNw1 -- P1 chooses 3 cards from hand to reveal
  let p1Hand := (gNwRev.player ⟨1⟩).hand
  let gNwChoose := mustApply gNwRev ⟨1⟩ (.choosePermanents (p1Hand.extract 0 3))
  let gNwDone := Idle.settle (mustApply gNwChoose ⟨0⟩ (.choosePermanents (p1Hand.extract 0 2))) 40
  let nogginWhackOk :=
    (gNwDone.player ⟨1⟩).hand.size == 2 && (gNwDone.player ⟨1⟩).graveyard.size == 2
  mtProwledOk && mtNormalOk && mtCopyOk && ntProwledOk && ntNormalOk &&
    lfProwledOk && lfNormalOk && lfDirectOk && lfCloneOk && lfBounceRecastOk && lfLkiKillOk &&
    esProwledOk && esNormalOk && auntiesSnitchOk && enigmaThiefOk && stinkdrinkerOk &&
    nogginWhackOk

-- =============================================================================
-- 4. CR 107.3b `{X}`, Non-Mana/Mixed Prowl Costs, & Fail-Closed CR 118.3 / 701.17b
-- =============================================================================

#guard
  let gRog0 := prAddPerm prMain prPureRogue ⟨0⟩ ⟨0⟩
  let gBase := prDealUnblockedCombat gRog0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gRog0 "Synthetic Pure Rogue").id]
  -- (a) CR 107.3b: printed `{X}` spell cast for non-`{X}` Prowl cost resets `chosenX` to `0`;
  --     non-`{X}` spell cast for mana `{X}` or non-mana `Pay X life` Prowl runs late `chooseX`!
  let xPrintedCard : CardDef :=
    fromOracle ["Synthetic X Printed Prowl", "{X}{B}", "Kindred Sorcery — Rogue", "Prowl {B}", "Target player loses X life."]
  let gXr0 := addToHand (withMana gBase ⟨0⟩ .black 1) xPrintedCard ⟨0⟩
  let gXr1 := mustApply (mustApply (mustApply (mustApply (mustApply gXr0 ⟨0⟩
    (.cast (handCardNamed gXr0 ⟨0⟩ "Synthetic X Printed Prowl").id)) ⟨0⟩ (.chooseX 5)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gXrDone := Idle.settle (passBoth gXr1) 40
  let resetXOk := (gXrDone.player ⟨1⟩).life == (gXr0.player ⟨1⟩).life
  -- Late `chooseX` for mana `{X}` Prowl on a non-`{X}` spell (CR 202.3: stack MV remains printed 5)
  let lateXManaCard : CardDef :=
    fromOracle ["Synthetic Late X Mana Prowl", "{4}{B}", "Kindred Sorcery — Rogue", "Prowl {X}{B}", "Target player loses X life."]
  let gLm0 := addToHand (prWithC (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 3) lateXManaCard ⟨0⟩
  let gLm1 := mustApply (mustApply gLm0 ⟨0⟩
    (.cast (handCardNamed gLm0 ⟨0⟩ "Synthetic Late X Mana Prowl").id)) ⟨0⟩
    (.announceAlternativeCast true)
  let lateXManaPrompt := gLm1.pending == .chooseX ⟨0⟩
  let gLm2 := mustApply (mustApply (mustApply gLm1 ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let lateXManaMv5 :=
    match gLm2.stack.back?.bind (fun e => gLm2.findObject? e.objectId) with
    | some sp => gLm2.objectManaValue sp == 5
    | none => false
  let gLmDone := Idle.settle (passBoth gLm2) 40
  let lateXManaOk :=
    lateXManaPrompt && lateXManaMv5 &&
    (gLmDone.player ⟨0⟩).manaPool.black == 0 && (gLmDone.player ⟨0⟩).manaPool.colorless == 0 &&
    (gLmDone.player ⟨1⟩).life == (gLm0.player ⟨1⟩).life - 3
  -- Late `chooseX` for non-mana `Pay X life` Prowl on a non-`{X}` spell
  let lateXLifeCard : CardDef :=
    fromOracle ["Synthetic Late X Life Prowl", "{4}{B}", "Kindred Sorcery — Rogue", "Prowl—Pay X life.", "Target player loses X life."]
  let gLx0 := addToHand gBase lateXLifeCard ⟨0⟩
  let gLx1 := mustApply (mustApply (mustApply (mustApply (mustApply gLx0 ⟨0⟩
    (.cast (handCardNamed gLx0 ⟨0⟩ "Synthetic Late X Life Prowl").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.chooseX 3)) ⟨0⟩
    (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gLxDone := Idle.settle (passBoth gLx1) 40
  let lateXLifeOk :=
    (gLxDone.player ⟨0⟩).life == (gLx0.player ⟨0⟩).life - 3 &&
    (gLxDone.player ⟨1⟩).life == (gLx0.player ⟨1⟩).life - 3
  -- (b) Non-mana & mixed Prowl costs: {0}, hybrid {U/B}, Phyrexian {B/P}, mixed life, sacrifice,
  --     discard, return permanent, mill + CR 701.17b short-library guard, fail-closed CR 118.3!
  let zeroCard : CardDef := fromOracle ["Synthetic Free Prowl", "{5}{B}", "Kindred Sorcery — Rogue", "Prowl {0}", "You gain 2 life."]
  let gZ0 := addToHand gBase zeroCard ⟨0⟩
  let gZ1 := mustApply (mustApply gZ0 ⟨0⟩
    (.cast (handCardNamed gZ0 ⟨0⟩ "Synthetic Free Prowl").id)) ⟨0⟩
    (.announceAlternativeCast true)
  let gZ1 := if gZ1.pending == .activateManaAbilities ⟨0⟩ then mustApply gZ1 ⟨0⟩ .pay else gZ1
  let gZDone := Idle.settle (passBoth gZ1) 40
  let zeroCostOk := (gZDone.player ⟨0⟩).life == (gZ0.player ⟨0⟩).life + 2
  -- Hybrid {U/B} paid with {U} and with {B}
  let hybCard : CardDef := fromOracle ["Synthetic Hybrid Prowl Spell", "{4}{U}", "Kindred Sorcery — Rogue", "Prowl {U/B}", "You gain 2 life."]
  let gHyU0 := addToHand (withMana gBase ⟨0⟩ .blue 1) hybCard ⟨0⟩
  let gHyU := Idle.settle (passBoth (mustApply (mustApply (mustApply gHyU0
    ⟨0⟩ (.cast (handCardNamed gHyU0 ⟨0⟩ "Synthetic Hybrid Prowl Spell").id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let gHyB0 := addToHand (withMana gBase ⟨0⟩ .black 1) hybCard ⟨0⟩
  let gHyB := Idle.settle (passBoth (mustApply (mustApply (mustApply gHyB0
    ⟨0⟩ (.cast (handCardNamed gHyB0 ⟨0⟩ "Synthetic Hybrid Prowl Spell").id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let hybridOk :=
    (gHyU.player ⟨0⟩).life == (gBase.player ⟨0⟩).life + 2 && (gHyU.player ⟨0⟩).manaPool.blue == 0 &&
    (gHyB.player ⟨0⟩).life == (gBase.player ⟨0⟩).life + 2 && (gHyB.player ⟨0⟩).manaPool.black == 0
  -- Phyrexian {B/P} paid with 2 life vs {B}
  let phyrCard : CardDef := fromOracle ["Synthetic Phyrexian Prowl Spell", "{4}{B}", "Kindred Sorcery — Rogue", "Prowl {B/P}", "You gain 1 life."]
  let gPh0 := addToHand gBase phyrCard ⟨0⟩
  let gPh1 := mustApply (mustApply gPh0 ⟨0⟩ (.cast (handCardNamed gPh0 ⟨0⟩ "Synthetic Phyrexian Prowl Spell").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gPh2 := mustApply gPh1 ⟨0⟩ .accept -- pay 2 life
  let gPh3 := if gPh2.pending == .activateManaAbilities ⟨0⟩ then mustApply gPh2 ⟨0⟩ .pay else gPh2
  let gPhDone := Idle.settle (passBoth gPh3) 40
  let gPhM0 := addToHand (withMana gBase ⟨0⟩ .black 1) phyrCard ⟨0⟩
  let gPhM1 := mustApply (mustApply gPhM0 ⟨0⟩ (.cast (handCardNamed gPhM0 ⟨0⟩ "Synthetic Phyrexian Prowl Spell").id))
    ⟨0⟩ (.announceAlternativeCast true)
  let gPhM2 := mustApply (mustApply gPhM1 ⟨0⟩ .decline) ⟨0⟩ .pay -- pay {B}
  let gPhMDone := Idle.settle (passBoth gPhM2) 40
  let phyrexianOk :=
    (gPhDone.player ⟨0⟩).life == (gPh0.player ⟨0⟩).life - 1 &&
    (gPhMDone.player ⟨0⟩).life == (gPhM0.player ⟨0⟩).life + 1 && (gPhMDone.player ⟨0⟩).manaPool.black == 0
  -- Mixed mana + life (`Prowl—{B}, Pay 2 life.`)
  let lifeMixedCard : CardDef := fromOracle ["Synthetic Mixed Life Prowl", "{4}{B}", "Kindred Sorcery — Rogue", "Prowl—{B}, Pay 2 life.", "You gain 5 life."]
  let gLmMix0 := addToHand (withMana gBase ⟨0⟩ .black 1) lifeMixedCard ⟨0⟩
  let gLmMix1 := mustApply (mustApply (mustApply gLmMix0 ⟨0⟩
    (.cast (handCardNamed gLmMix0 ⟨0⟩ "Synthetic Mixed Life Prowl").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gLmMixDone := Idle.settle (passBoth gLmMix1) 40
  let lifeMixedOk :=
    (gLmMixDone.player ⟨0⟩).life == (gLmMix0.player ⟨0⟩).life + 3 && (gLmMixDone.player ⟨0⟩).manaPool.black == 0
  -- Sacrifice a creature + unpayable guard (when no creatures controlled)
  let sacCard : CardDef := fromOracle ["Synthetic Sac Prowl Spell", "{4}{B}", "Kindred Sorcery — Rogue", "Prowl—Sacrifice a creature.", "You gain 3 life."]
  let gSc0 := addToHand gBase sacCard ⟨0⟩
  let sacRogueId := (namedPermanent gSc0 "Synthetic Pure Rogue").id
  let gSc1 := mustApply (mustApply (mustApply gSc0 ⟨0⟩
    (.cast (handCardNamed gSc0 ⟨0⟩ "Synthetic Sac Prowl Spell").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.sacrifice sacRogueId)
  let gScDone := Idle.settle (passBoth gSc1) 40
  let sacCostOk := !onBattlefield gScDone "Synthetic Pure Rogue" && (gScDone.player ⟨0⟩).life == (gSc0.player ⟨0⟩).life + 3
  let gNoCrea := (gBase.move (namedPermanent gBase "Synthetic Pure Rogue").id (.graveyard ⟨0⟩) none).1
  let gNoSac := addToHand (prWithC (withMana gNoCrea ⟨0⟩ .black 1) ⟨0⟩ 4) sacCard ⟨0⟩
  let gNoSacCast := mustApply gNoSac ⟨0⟩ (.cast (handCardNamed gNoSac ⟨0⟩ "Synthetic Sac Prowl Spell").id)
  let unpayableSacSkipped := gNoSacCast.pending == .activateManaAbilities ⟨0⟩
  -- Discard a card (`Prowl—Discard a card.`)
  let discCard : CardDef := fromOracle ["Synthetic Disc Prowl Spell", "{4}{B}", "Kindred Sorcery — Rogue", "Prowl—Discard a card.", "You gain 3 life."]
  let gDs0 := addToHand (addToHand gBase discCard ⟨0⟩) prBear ⟨0⟩
  let gDs1 := mustApply (mustApply (mustApply gDs0 ⟨0⟩
    (.cast (handCardNamed gDs0 ⟨0⟩ "Synthetic Disc Prowl Spell").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[(handCardNamed gDs0 ⟨0⟩ "Synthetic Bear").id])
  let gDsDone := Idle.settle (passBoth gDs1) 40
  let discardCostOk := !prInHand gDsDone ⟨0⟩ "Synthetic Bear" && (gDsDone.player ⟨0⟩).life == (gDs0.player ⟨0⟩).life + 3
  -- Return a blue creature you control to its owner's hand
  let blueCreature : CardDef := fromOracle ["Synthetic Blue Merfolk", "{U}", "Creature — Merfolk", "1/1"]
  let retCard : CardDef := fromOracle ["Synthetic Bounce Prowl Spell", "{4}{U}", "Kindred Sorcery — Rogue", "Prowl—Return a blue creature you control to its owner's hand.", "You gain 3 life."]
  let gRt0 := addToHand (prAddPerm gBase blueCreature ⟨0⟩ ⟨0⟩) retCard ⟨0⟩
  let merfolkId := (namedPermanent gRt0 "Synthetic Blue Merfolk").id
  let gRt1 := mustApply (mustApply (mustApply gRt0 ⟨0⟩
    (.cast (handCardNamed gRt0 ⟨0⟩ "Synthetic Bounce Prowl Spell").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.choosePermanents #[merfolkId])
  let gRtDone := Idle.settle (passBoth gRt1) 40
  let returnCostOk :=
    !onBattlefield gRtDone "Synthetic Blue Merfolk" &&
    prInHand gRtDone ⟨0⟩ "Synthetic Blue Merfolk" &&
    (gRtDone.player ⟨0⟩).life == (gRt0.player ⟨0⟩).life + 3
  -- Mill Prowl cost + CR 701.17b short-library guard + fail-closed `{T}` (CR 118.3)
  let millCard : CardDef := fromOracle ["Synthetic Mill Prowl Spell", "{4}{U}", "Kindred Sorcery — Rogue", "Prowl—Mill two cards.", "You gain 2 life."]
  let gMl0 := addToHand gBase millCard ⟨0⟩
  let libBefore := (gMl0.player ⟨0⟩).library.size
  let gMl1 := mustApply (mustApply gMl0 ⟨0⟩
    (.cast (handCardNamed gMl0 ⟨0⟩ "Synthetic Mill Prowl Spell").id)) ⟨0⟩
    (.announceAlternativeCast true)
  let gMlDone := Idle.settle (passBoth gMl1) 40
  let millCostOk := (gMlDone.player ⟨0⟩).library.size == libBefore - 2 && (gMlDone.player ⟨0⟩).life == (gMl0.player ⟨0⟩).life + 2
  let gShort0 := (gBase.player ⟨0⟩).library.foldl (fun acc id =>
    if (acc.player ⟨0⟩).library.size > 1 then (acc.move id .exile none).1 else acc) gBase
  let gShort1 := addToHand (prWithC (withMana gShort0 ⟨0⟩ .blue 1) ⟨0⟩ 4) millCard ⟨0⟩
  let gShortCast := mustApply gShort1 ⟨0⟩ (.cast (handCardNamed gShort1 ⟨0⟩ "Synthetic Mill Prowl Spell").id)
  let shortLibOk := gShortCast.pending != .chooseAlternativeCast ⟨0⟩ .prowl
  let badTapCard : CardDef := { prMorselTheft with
    name := "Synthetic Bad Tap Prowl", keywords := #[Keyword.prowl (CostSpec.ofItem .tapSelf)] }
  let gBt0 := addToHand (prWithC (withMana gBase ⟨0⟩ .black 2) ⟨0⟩ 2) badTapCard ⟨0⟩
  let gBtCast := mustApply gBt0 ⟨0⟩ (.cast (handCardNamed gBt0 ⟨0⟩ "Synthetic Bad Tap Prowl").id)
  let failClosedOk := gBtCast.pending != .chooseAlternativeCast ⟨0⟩ .prowl
  resetXOk && lateXManaOk && lateXLifeOk && zeroCostOk && hybridOk && phyrexianOk &&
    lifeMixedOk && sacCostOk && unpayableSacSkipped && discardCostOk && returnCostOk &&
    millCostOk && shortLibOk && failClosedOk

-- =============================================================================
-- 5. Static Grants, Multi-Cost, Non-Hand Zones, Adventure, CR 118.9a/d, 118.6a & 601.2f
-- =============================================================================

#guard
  let gRog0 := prAddPerm prMain prPureRogue ⟨0⟩ ⟨0⟩
  let gBase := prDealUnblockedCombat gRog0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gRog0 "Synthetic Pure Rogue").id]
  -- (a) Static spell grant + multi-cost OptionChoiceKind.prowlCost + identical-cost deduplication
  --     Morsel Theft (printed Prowl {1}{B}) + Rogue Prowl Mentor (granted Prowl {B}) -> prompts prowlCost!
  let gMc0 := addToHand (prAddPerm (withMana gBase ⟨0⟩ .black 1) prRogueProwlGrant ⟨0⟩ ⟨0⟩) prMorselTheft ⟨0⟩
  let gMc1 := mustApply (mustApply gMc0 ⟨0⟩
    (.cast (handCardNamed gMc0 ⟨0⟩ "Morsel Theft").id)) ⟨0⟩ (.announceAlternativeCast true)
  let multiCostPrompt :=
    match gMc1.pending with
    | .resolutionChoice q (.chooseOption (.prowlCost opts)) => q == ⟨0⟩ && opts.size == 2
    | _ => false
  let gMc2 := mustApply (mustApply (mustApply gMc1 ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gMcDone := Idle.settle (passBoth gMc2) 40
  let multiCostOk :=
    multiCostPrompt &&
    (gMcDone.player ⟨0⟩).manaPool.black == 0 &&
    (gMcDone.player ⟨0⟩).hand.size == 1 && -- granted Prowl cost paid still counts as prowl cost paid!
    (gMcDone.player ⟨1⟩).life == (gMc0.player ⟨1⟩).life - 3
  -- Identical duplicate Prowl grants deduplicate (no prowlCost option prompt)
  let gDup0 := addToHand (prAddPerm (prAddPerm (withMana gBase ⟨0⟩ .blue 1) prAllSpellProwlGrant ⟨0⟩ ⟨0⟩) prAllSpellProwlGrant ⟨0⟩ ⟨0⟩) prPureRogue ⟨0⟩
  let gDup1 := mustApply (mustApply gDup0 ⟨0⟩
    (.cast (handCardNamed gDup0 ⟨0⟩ "Synthetic Pure Rogue").id)) ⟨0⟩ (.announceAlternativeCast true)
  let dedupOk := gDup1.pending == .activateManaAbilities ⟨0⟩
  -- (b) Non-hand zones: Command Zone + CR 903.8 {2} Commander Tax, Clean Exile (including opponent's
  --     card with Maskwood Nexus!), Clean Graveyard, and Adventure subface isolation!
  let cmdProwlCard : CardDef :=
    fromOracle [
      "Synthetic Prowl Commander", "{4}{B}", "Legendary Creature — Goblin Rogue", "3/3",
      "Prowl {B}"
    ]
  let (gCmd0, cmdObj) := gBase.allocObject cmdProwlCard ⟨0⟩ .command none (isCommander := true)
  let gCmd1 := withMana gCmd0 ⟨0⟩ .black 1
  let gCmd2 := mustApply (mustApply (mustApply gCmd1 ⟨0⟩ (.cast cmdObj.id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gCmdOnBf := Idle.settle (passBoth gCmd2) 40
  let cmdBfId := (namedPermanent gCmdOnBf "Synthetic Prowl Commander").id
  let (gCmdBack, _) := gCmdOnBf.move cmdBfId .command none
  let cmd2Id := (gCmdBack.zoneObjects .command |>.find? (·.name == "Synthetic Prowl Commander")).get!.id
  let gCmdTax := prWithC (withMana gCmdBack ⟨0⟩ .black 1) ⟨0⟩ 2
  let gCmdTax1 := mustApply (mustApply (mustApply gCmdTax ⟨0⟩ (.cast cmd2Id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gCmdTaxDone := Idle.settle (passBoth gCmdTax1) 40
  let cmdTaxOk :=
    onBattlefield gCmdTaxDone "Synthetic Prowl Commander" &&
    (gCmdTaxDone.player ⟨0⟩).manaPool.black == 0 && (gCmdTaxDone.player ⟨0⟩).manaPool.colorless == 0
  -- Clean exile impulse permission -> Prowl ALLOWED (including opponent's Bear-Prowl card via Maskwood Nexus!)
  let (gEx0, exSbObj) := gBase.allocObject prStinkdrinkerBandit ⟨0⟩ .exile (some ⟨0⟩)
  let gEx1 := prWithC (withMana (gEx0.createEffect
    (.permission (some ⟨0⟩) (.playFromExile exSbObj.id { player := ⟨0⟩ }) .untilEndOfTurn)) ⟨0⟩ .black 1) ⟨0⟩ 1
  let exCleanPrio := gEx1.hasGameStatePriorityAction ⟨0⟩
  let gEx2 := mustApply gEx1 ⟨0⟩ (.cast exSbObj.id)
  let gExDone := Idle.settle (passBoth (mustApply (mustApply gEx2 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let oppBearProwl : CardDef :=
    fromOracle ["Synthetic Opp Bear Prowl", "{4}{G}", "Creature — Bear", "4/4", "Prowl {G}"]
  let (gExOpp0, exOppObj) := (prAddPerm gBase prMaskwoodNexus ⟨0⟩ ⟨0⟩).allocObject oppBearProwl ⟨1⟩ .exile (some ⟨0⟩)
  let gExOpp1 := withMana (gExOpp0.createEffect
    (.permission (some ⟨0⟩) (.playFromExile exOppObj.id { player := ⟨0⟩ }) .untilEndOfTurn)) ⟨0⟩ .green 1
  let exOppMaskPrio := gExOpp1.hasGameStatePriorityAction ⟨0⟩
  let gExOpp2 := mustApply gExOpp1 ⟨0⟩ (.cast exOppObj.id)
  let gExOppDone := Idle.settle (passBoth (mustApply (mustApply gExOpp2 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let exileCleanOk :=
    exCleanPrio && gEx2.pending == .chooseAlternativeCast ⟨0⟩ .prowl &&
    onBattlefield gExDone "Stinkdrinker Bandit" &&
    exOppMaskPrio && gExOpp2.pending == .chooseAlternativeCast ⟨0⟩ .prowl &&
    onBattlefield gExOppDone "Synthetic Opp Bear Prowl"
  -- Clean graveyard permission -> Prowl ALLOWED!
  let cleanGyPerm : CardDef := fromOracle [
    "Synthetic Clean GY Perm", "{2}{B}", "Enchantment",
    "You may play cards from your graveyard."
  ]
  let gGy0 := addToGraveyard (prAddPerm (prWithC (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 1) cleanGyPerm ⟨0⟩ ⟨0⟩) prStinkdrinkerBandit ⟨0⟩
  let gySbId := (namedGraveyardCard gGy0 ⟨0⟩ "Stinkdrinker Bandit").id
  let gyCleanPrio := gGy0.hasGameStatePriorityAction ⟨0⟩
  let gGy1 := mustApply gGy0 ⟨0⟩ (.cast gySbId)
  let gGyDone := Idle.settle (passBoth (mustApply (mustApply gGy1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let gyCleanOk :=
    gyCleanPrio && gGy1.pending == .chooseAlternativeCast ⟨0⟩ .prowl &&
    onBattlefield gGyDone "Stinkdrinker Bandit"
  -- Adventure subface isolation: front-face Prowl does NOT leak to Adventure;
  -- Kindred Rogue Adventure granted Prowl DOES work!
  let advProwlCard : CardDef := fromOracle [
    "Synthetic Prowl Adventurer", "{4}{B}", "Creature — Goblin Rogue", "3/3",
    "Prowl {1}{B}",
    "//ADV//",
    "Quick Rogue Peek", "{2}{U}", "Kindred Instant — Rogue Adventure",
    "Draw a card."
  ]
  let gAdv0 := addToHand (withMana gBase ⟨0⟩ .blue 3) advProwlCard ⟨0⟩
  let gAdvCast := mustApply gAdv0 ⟨0⟩ (.castAdventure (handCardNamed gAdv0 ⟨0⟩ "Synthetic Prowl Adventurer").id)
  let advNoLeak := gAdvCast.pending != .chooseAlternativeCast ⟨0⟩ .prowl
  let gAdvG0 := addToHand (prAddPerm (withMana gBase ⟨0⟩ .black 1) prRogueProwlGrant ⟨0⟩ ⟨0⟩) advProwlCard ⟨0⟩
  let advGrantPrio := gAdvG0.hasGameStatePriorityAction ⟨0⟩
  let gAdvG1 := mustApply gAdvG0 ⟨0⟩ (.castAdventure (handCardNamed gAdvG0 ⟨0⟩ "Synthetic Prowl Adventurer").id)
  let gAdvGDone := Idle.settle (passBoth (mustApply (mustApply gAdvG1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let advOk :=
    advNoLeak && advGrantPrio && gAdvG1.pending == .chooseAlternativeCast ⟨0⟩ .prowl &&
    (gAdvGDone.player ⟨0⟩).manaPool.black == 0 && (gAdvGDone.player ⟨0⟩).hand.size == 1
  -- (c) CR 118.6a: No-mana-cost Suspend Kindred Rogue spell granted Prowl {B} can be cast for
  --     Prowl after Rogue combat damage, blocked before, and declining throws CR 118.6 error!
  let noCostCard : CardDef :=
    fromOracle [
      "Synthetic No Cost Prowl Rogue", "", "Kindred Sorcery — Rogue",
      "Suspend 2—{B}",
      "You gain 3 life."
    ]
  let gNcBefore := addToHand (prAddPerm (withMana prMain ⟨0⟩ .black 1) prRogueProwlGrant ⟨0⟩ ⟨0⟩) noCostCard ⟨0⟩
  let noCostBlockedBefore := prIsErr (gNcBefore.apply ⟨0⟩ (.cast (handCardNamed gNcBefore ⟨0⟩ "Synthetic No Cost Prowl Rogue").id))
  let gNc0 := addToHand (prAddPerm (withMana gBase ⟨0⟩ .black 1) prRogueProwlGrant ⟨0⟩ ⟨0⟩) noCostCard ⟨0⟩
  let gNc1 := mustApply gNc0 ⟨0⟩ (.cast (handCardNamed gNc0 ⟨0⟩ "Synthetic No Cost Prowl Rogue").id)
  let noCostDeclErr := prIsErr (gNc1.apply ⟨0⟩ (.announceAlternativeCast false))
  let gNc2 := mustApply (mustApply gNc1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gNcDone := Idle.settle (passBoth gNc2) 40
  let noCostOk := noCostBlockedBefore && noCostDeclErr && (gNcDone.player ⟨0⟩).life == (gNc0.player ⟨0⟩).life + 3
  -- (d) CR 118.9a exclusivity: forced free cast, Flashback, & Escape cannot also use Prowl!
  let (gFree0, freeSbObj) := gBase.allocObject prStinkdrinkerBandit ⟨0⟩ .exile (some ⟨0⟩)
  let gFree1 := gFree0.createEffect
    (.permission (some ⟨0⟩) (.playFromExile freeSbObj.id { player := ⟨0⟩, withoutManaCost := true }) .untilEndOfTurn)
  let gFreeCast := mustApply gFree1 ⟨0⟩ (.cast freeSbObj.id)
  let freeExclusiveOk := gFreeCast.pending != .chooseAlternativeCast ⟨0⟩ .prowl
  let fbProwlCard : CardDef :=
    fromOracle [
      "Synthetic Flashback Prowl", "{4}{B}", "Kindred Sorcery — Rogue",
      "Prowl {B}", "Flashback {2}{B}", "You gain 2 life."
    ]
  let (gFb0, fbObj) := gBase.allocObject fbProwlCard ⟨0⟩ (.graveyard ⟨0⟩) none
  let gFb1 := prWithC (withMana gFb0 ⟨0⟩ .black 1) ⟨0⟩ 2
  let gFb2 := mustApply gFb1 ⟨0⟩ (.cast fbObj.id)
  let fbExclusiveOk := gFb2.pending == .activateManaAbilities ⟨0⟩
  let escProwlCard : CardDef :=
    fromOracle [
      "Synthetic Escape Prowl", "{4}{B}", "Creature — Goblin Rogue", "3/3",
      "Prowl {B}", "Escape—{2}{B}, Exile two other cards from your graveyard."
    ]
  let (gEsc0, escObj) := (addToGraveyard (addToGraveyard gBase prBear ⟨0⟩) prHillGiant ⟨0⟩).allocObject escProwlCard ⟨0⟩ (.graveyard ⟨0⟩) none
  let gEsc1 := prWithC (withMana gEsc0 ⟨0⟩ .black 1) ⟨0⟩ 2
  let gEsc2 := mustApply gEsc1 ⟨0⟩ (.cast escObj.id)
  let escExclusiveOk := gEsc2.pending != .chooseAlternativeCast ⟨0⟩ .prowl
  -- (e) CR 601.2f cost increase (+{1}) & reduction (-{1}, Frogtosser Banneret style — reduced
  --     Prowl cost STILL satisfies "if this spell's prowl cost was paid"!) + CR 118.9d Kicker!
  let taxPerm : CardDef := fromOracle [
    "Synthetic Thalia Tax", "{1}{W}", "Creature — Human Soldier", "2/1",
    "Noncreature spells your opponents cast cost {1} more to cast."
  ]
  let gTax0 := addToHand (prAddPerm (prWithC (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 2) taxPerm ⟨1⟩ ⟨1⟩) prMorselTheft ⟨0⟩
  let gTax1 := mustApply (mustApply (mustApply (mustApply gTax0 ⟨0⟩
    (.cast (handCardNamed gTax0 ⟨0⟩ "Morsel Theft").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gTaxDone := Idle.settle (passBoth gTax1) 40
  let costIncOk :=
    (gTaxDone.player ⟨0⟩).hand.size == 1 &&
    (gTaxDone.player ⟨0⟩).manaPool.black == 0 && (gTaxDone.player ⟨0⟩).manaPool.colorless == 0
  let banneretPerm : CardDef := fromOracle [
    "Synthetic Frogtosser Banneret", "{1}{B}", "Creature — Goblin Rogue", "1/1",
    "Goblin spells and Rogue spells you cast cost {1} less to cast."
  ]
  let gRed0 := addToHand (prAddPerm (withMana gBase ⟨0⟩ .black 1) banneretPerm ⟨0⟩ ⟨0⟩) prMorselTheft ⟨0⟩
  let gRed1 := mustApply (mustApply (mustApply (mustApply gRed0 ⟨0⟩
    (.cast (handCardNamed gRed0 ⟨0⟩ "Morsel Theft").id)) ⟨0⟩ (.announceAlternativeCast true))
    ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gRedDone := Idle.settle (passBoth gRed1) 40
  let costRedOk :=
    (gRedDone.player ⟨0⟩).hand.size == 1 && (gRedDone.player ⟨0⟩).manaPool.black == 0
  let kickProwlCard : CardDef :=
    fromOracle [
      "Synthetic Kicker Prowl", "{4}{B}", "Kindred Sorcery — Rogue",
      "Prowl {B}", "Kicker {1}",
      "You gain 2 life. If this spell was kicked, you gain 3 life instead."
    ]
  let gKp0 := addToHand (prWithC (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 1) kickProwlCard ⟨0⟩
  let gKp1 := mustApply (mustApply (mustApply (mustApply gKp0 ⟨0⟩
    (.cast (handCardNamed gKp0 ⟨0⟩ "Synthetic Kicker Prowl").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ (.announceKicker true)) ⟨0⟩ .pay
  let gKpDone := Idle.settle (passBoth gKp1) 40
  let kickerWithProwlOk :=
    (gKpDone.player ⟨0⟩).life == (gKp0.player ⟨0⟩).life + 3 &&
    (gKpDone.player ⟨0⟩).manaPool.black == 0 && (gKpDone.player ⟨0⟩).manaPool.colorless == 0
  multiCostOk && dedupOk && cmdTaxOk && exileCleanOk && gyCleanOk && advOk &&
    noCostOk && freeExclusiveOk && fbExclusiveOk && escExclusiveOk &&
    costIncOk && costRedOk && kickerWithProwlOk

-- =============================================================================
-- 6. Layers 3 & 6, CR 734.1 Reversal, 2HG & 3-Player FFA, Agent & Replay
-- =============================================================================

#guard
  let gRog0 := prAddPerm prMain prPureRogue ⟨0⟩ ⟨0⟩
  let gBase := prDealUnblockedCombat gRog0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gRog0 "Synthetic Pure Rogue").id]
  -- (a) Layer 6: wildcard & selective `loseKeywords`, `cantHaveKeywords`,
  --     "with prowl" / "without prowl" predicates, Max speed — Prowl {B} (CR 702.178a–b)
  let gL6 := prAddPerm (prAddPerm gBase prStinkdrinkerBandit ⟨0⟩ ⟨0⟩) prBear ⟨0⟩ ⟨0⟩
  let sbObj := namedPermanent gL6 "Stinkdrinker Bandit"
  let bearObj := namedPermanent gL6 "Synthetic Bear"
  let withPr := EvalExpr.evalObjectPred gL6 { controller := ⟨0⟩ } (.live sbObj) (.hasKeyword (.param .prowl))
  let withoutPr := !EvalExpr.evalObjectPred gL6 { controller := ⟨0⟩ } (.live bearObj) (.hasKeyword (.param .prowl))
  let gWildLose := gL6.createEffect
    (.layered (.objects #[sbObj.id]) (.abilities {} (.loseKeywords #[Keyword.prowl {}])) .untilEndOfTurn)
  let wildLoseOk := !gWildLose.hasProwl (namedPermanent gWildLose "Stinkdrinker Bandit")
  let blackCost : CostSpec := CostSpec.ofMana { symbols := #[.colored .black] }
  let dualProwlCard : CardDef := { prStinkdrinkerBandit with
    name := "Synthetic Dual Prowl Goblin"
    keywords := prStinkdrinkerBandit.keywords.push (Keyword.prowl blackCost) }
  let gSel0 := prAddPerm gBase dualProwlCard ⟨0⟩ ⟨0⟩
  let dualId := (namedPermanent gSel0 "Synthetic Dual Prowl Goblin").id
  let gSel1 := gSel0.createEffect
    (.layered (.objects #[dualId]) (.abilities {} (.loseKeywords #[Keyword.prowl blackCost])) .untilEndOfTurn)
  let selLoseOk :=
    (gSel0.prowlCosts (namedPermanent gSel0 "Synthetic Dual Prowl Goblin")).size == 2 &&
    (gSel1.prowlCosts (namedPermanent gSel1 "Synthetic Dual Prowl Goblin")).size == 1 &&
    gSel1.hasProwl (namedPermanent gSel1 "Synthetic Dual Prowl Goblin")
  let gCant := gL6.createEffect
    (.gameRule (.cantHaveKeywords ⟨1⟩ { zones := .battlefield, pred := .anyObject } #[Keyword.prowl {}]) .untilEndOfTurn)
  let cantHaveOk := !gCant.hasProwl (namedPermanent gCant "Stinkdrinker Bandit")
  let maxSpeedProwl : CardDef :=
    fromOracle [
      "Synthetic Max Speed Prowl", "{4}{B}", "Creature — Goblin Rogue", "3/3",
      "Start your engines!",
      "Max speed — Prowl {B}"
    ]
  let gMsLow := addToHand (prWithSpeed (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 3) maxSpeedProwl ⟨0⟩
  let msLowNo := !gMsLow.hasProwl (handCardNamed gMsLow ⟨0⟩ "Synthetic Max Speed Prowl")
  let gMsHigh := addToHand (prWithSpeed (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 4) maxSpeedProwl ⟨0⟩
  let msHighYes := gMsHigh.hasProwl (handCardNamed gMsHigh ⟨0⟩ "Synthetic Max Speed Prowl")
  let gMsCast := mustApply (mustApply (mustApply gMsHigh ⟨0⟩
    (.cast (handCardNamed gMsHigh ⟨0⟩ "Synthetic Max Speed Prowl").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gMsDone := Idle.settle (passBoth gMsCast) 40
  let maxSpeedOk := msLowNo && msHighYes && onBattlefield gMsDone "Synthetic Max Speed Prowl"
  -- (b) Layer 3 text change on Rogue Prowl Mentor (`Rogue → Bear`): grants Prowl {B} to Bears!
  let gBearDmg0 := prAddPerm prMain prBear ⟨0⟩ ⟨0⟩
  let gBearDmg := prDealUnblockedCombat gBearDmg0 ⟨0⟩ ⟨1⟩ #[(namedPermanent gBearDmg0 "Synthetic Bear").id]
  let gTc0 := prAddPerm gBearDmg prRogueProwlGrant ⟨0⟩ ⟨0⟩
  let mentorId := (namedPermanent gTc0 "Synthetic Rogue Prowl Mentor").id
  let gTc1 := gTc0.createEffect
    (.layered (.objects #[mentorId]) (.text (.replaceCreatureType .rogue .bear)) .untilEndOfTurn)
  let gTc2 := addToHand (withMana gTc1 ⟨0⟩ .black 1) prBear ⟨0⟩
  let gTc3 := mustApply gTc2 ⟨0⟩ (.cast (handCardNamed gTc2 ⟨0⟩ "Synthetic Bear").id)
  let gTc4 := mustApply (mustApply gTc3 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gTcDone := Idle.settle (passBoth gTc4) 40
  let layer3Ok := gTc3.pending == .chooseAlternativeCast ⟨0⟩ .prowl && onBattlefield gTcDone "Synthetic Bear"
  -- (c) CR 734.1 illegal-cast reversal when choosing Prowl {1}{B} with only {B} available
  let gRev0 := addToHand (withMana gBase ⟨0⟩ .black 1) prStinkdrinkerBandit ⟨0⟩
  let gRev1 := mustApply (mustApply gRev0 ⟨0⟩
    (.cast (handCardNamed gRev0 ⟨0⟩ "Stinkdrinker Bandit").id)) ⟨0⟩ (.announceAlternativeCast true)
  let gRev2 := mustApply gRev1 ⟨0⟩ .pay
  let reversalOk :=
    gRev2.pending == .none && gRev2.stack.isEmpty &&
    prInHand gRev2 ⟨0⟩ "Stinkdrinker Bandit" && (gRev2.player ⟨0⟩).manaPool.black == 1
  -- (d) Two-Headed Giant per-player controller isolation (CR 702.76a / 102.3 / 109.5 / 810.5):
  --     `h0`'s Rogue dealing combat damage unlocks Prowl for `h0`, NOT for teammate `mate` or
  --     opposing heads!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let h0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != h0 && g2h0.areTeammates h0 pl.id).get!.id
  let opps := g2h0.livingPlayers.filter fun pl => pl.id != h0 && !g2h0.areTeammates h0 pl.id
  let opp0 := opps[0]!.id
  let opp1 := opps[1]!.id
  let g2h1 := prAddPerm g2h0 prPureRogue h0 h0
  let g2hAtk := skipToPending g2h1 .declareAttackers 40
  let g2hDecl := mustApply g2hAtk h0
    (.declareAttackers #[(namedPermanent g2hAtk "Synthetic Pure Rogue").id] (some opp0))
  let g2hBlk := skipToPending g2hDecl .declareBlockers 40
  let g2hNoBlk := mustApply g2hBlk (g2hBlk.actor.getD opp0) (.declareBlockers #[])
  let g2hPost := skipTo g2hNoBlk .postcombatMain 80
  let twoHgOk :=
    g2hPost.prowlConditionMet h0 (prStackView h0 prMorselTheft) &&
    !g2hPost.prowlConditionMet mate (prStackView mate prMorselTheft) &&
    !g2hPost.prowlConditionMet opp0 (prStackView opp0 prMorselTheft) &&
    !g2hPost.prowlConditionMet opp1 (prStackView opp1 prMorselTheft)
  -- (e) 3-player FFA:
  --     (i) Dealing combat damage to Opponent 1 who then leaves the game STILL unlocks Prowl
  --         (CR 800.4i / Enigma Thief ruling 2020-09-25) AND counts for Notorious Throng X!
  --     (ii) CR 800.4a departure mid-`.prowlCost` prompt cleanly clears pending!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0 := g3p0.activePlayer
  let pOthers := g3p0.apnapOrder.filter (· != p0)
  let p1 := pOthers[0]!
  let p2 := pOthers[1]!
  let g3p1 := prAddPerm g3p0 prPureRogue p0 p0
  let g3pAtk := mustApply (skipToPending g3p1 .declareAttackers 40) p0
    (.declareAttackers #[(namedPermanent g3p1 "Synthetic Pure Rogue").id] (some p1))
  let g3pBlk := mustApply (skipToPending g3pAtk .declareBlockers 40) p1 (.declareBlockers #[])
  let g3pPost := skipTo g3pBlk .postcombatMain 80
  let g3pAfterLeave := mustApply g3pPost p1 .concede -- p1 leaves the game!
  let ffaDepartedOk :=
    g3pAfterLeave.prowlConditionMet p0 (prStackView p0 prMorselTheft) &&
    !g3pAfterLeave.prowlConditionMet p2 (prStackView p2 prMorselTheft)
  let g3pMc := addToHand (prAddPerm (withMana g3pAfterLeave p0 .black 1) prRogueProwlGrant p0 p0) prMorselTheft p0
  let g3pOpt := mustApply (mustApply g3pMc p0
    (.cast (handCardNamed g3pMc p0 "Morsel Theft").id)) p0 (.announceAlternativeCast true)
  let g3pConc := mustApply g3pOpt p0 .concede
  let ffaLeavePromptOk :=
    (match g3pOpt.pending with | .resolutionChoice q (.chooseOption (.prowlCost _)) => q == p0 | _ => false) &&
    g3pConc.pending == .none
  -- (f) `Agent.choose` handling `.chooseAlternativeCast _ .prowl` and `.prowlCost`!
  let gAg0 := addToHand (prWithC (withMana gBase ⟨0⟩ .black 1) ⟨0⟩ 1) prStinkdrinkerBandit ⟨0⟩
  let gAg1 := mustApply gAg0 ⟨0⟩ (.cast (handCardNamed gAg0 ⟨0⟩ "Stinkdrinker Bandit").id)
  let agentAltOk :=
    match Agent.choose gAg1 ⟨0⟩ with
    | some (.announceAlternativeCast true) => true
    | _ => false
  let gAgMc := addToHand (prAddPerm (withMana gBase ⟨0⟩ .black 1) prRogueProwlGrant ⟨0⟩ ⟨0⟩) prMorselTheft ⟨0⟩
  let gAgMc1 := mustApply (mustApply gAgMc ⟨0⟩
    (.cast (handCardNamed gAgMc ⟨0⟩ "Morsel Theft").id)) ⟨0⟩ (.announceAlternativeCast true)
  let agentMultiOk :=
    match Agent.choose gAgMc1 ⟨0⟩ with
    | some (.chooseMode 1) => true -- chooses cheaper {B} over {1}{B}
    | _ => false
  -- (g) `Game.replayEvents` determinism across Rogue combat damage + prowled Latchkey Faerie + ETB draw!
  let gRepStart := prAddPerm prMain prPureRogue ⟨0⟩ ⟨0⟩
  let gRepDmg := prDealUnblockedCombat gRepStart ⟨0⟩ ⟨1⟩ #[(namedPermanent gRepStart "Synthetic Pure Rogue").id]
  let gRep1 := addToHand (prWithC (withMana gRepDmg ⟨0⟩ .blue 1) ⟨0⟩ 2) prLatchkeyFaerie ⟨0⟩
  let gRep2 := mustApply (mustApply (mustApply gRep1 ⟨0⟩
    (.cast (handCardNamed gRep1 ⟨0⟩ "Latchkey Faerie").id)) ⟨0⟩
    (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gRepDone := Idle.settle (passBoth gRep2) 40
  let replayed := gRepStart.replayEvents (gRepDone.events.extract gRepStart.events.size gRepDone.events.size)
  let replayOk :=
    replayed.prowlConditionMet ⟨0⟩ (prStackView ⟨0⟩ prLatchkeyFaerie) &&
    onBattlefield replayed "Latchkey Faerie" &&
    (replayed.player ⟨0⟩).hand.size == 1 &&
    replayed.events.size == gRepDone.events.size
  withPr && withoutPr && wildLoseOk && selLoseOk && cantHaveOk && maxSpeedOk && layer3Ok &&
    reversalOk && twoHgOk && ffaDepartedOk && ffaLeavePromptOk &&
    agentAltOk && agentMultiOk && replayOk

end Mtg.Engine.Tests.Prowl
