import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Descended (CR 700.11)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 700.11** (*"descended this turn"* / *"the number of times [a player]
descended this turn"*):

1. **Parser, AST (`EventPattern.descended` / `PlayerMetric.timesDescendedThisTurn`),
   `HasTextChange`, Negative Parse Guards, & Canonical `ToOracle` Round-Trips**:
   - Official Gatherer paper CR 700.11 cards from *The Lost Caverns of Ixalan*
     (with and without reminder text): *Stalactite Stalker*, *The Mycotyrant*,
     *Molten Collapse*, *Ruin-Lurker Bat*, *Deep Goblin Skulltaker*,
     *Enterprising Scallywag*, *Broodrage Mycoid*, *Canonized in Blood*,
     *Corpses of the Lost*, and *Child of the Volcano*
   - Synthetic grammatical forms: negated conditions (`"if you haven't descended
     this turn"`, `"if no player descended this turn"`, `"if no opponent
     descended this turn"`), contraction (`"if you've descended this turn"`),
     count thresholds (`"two or more times"`), last-turn queries (`"if you
     descended last turn"`), `"for each time you/you've descended this turn"`,
     `"the number of times that player descended this turn"`, player filters
     (`"Each player who descended this turn"`, `"Each opponent who didn't
     descend this turn"`, `"for each player who descended this turn"`),
     activation restrictions (`"Activate only if you descended this turn"`),
     and Layer-4 / Layer-6/7 static conditions
   - Layer-3 `HasTextChange` invariance and negative parse guards
2. **Core CR 700.11 Semantics — Permanent Types, Origin Zones, Multi-Card Moves,
   Graveyard-Exit Persistence, & Turn-Boundary Reset**:
   - All six CR 110.4a permanent types (Artifact, Battle, Creature, Enchantment,
     Land, Planeswalker) plus Kindred Enchantment vs. Instant, Sorcery, Kindred
     Instant, and Kindred Sorcery
   - Every origin zone (*"from anywhere"*): battlefield (destroy, sacrifice,
     0-toughness SBA, lethal damage SBA, legend rule SBA), hand (discard),
     library (mill, surveil), stack (countered permanent spell vs. countered
     instant spell), and exile (declined Madness permanent card vs. declined
     Madness instant card)
   - Simultaneous multi-card moves (*Wrath of God*), CR 700.11 sentence 4
     persistence after leaving the graveyard (exiled / bounced / reanimated /
     shuffled away), and turn-boundary reset (including `"last turn"`)
3. **Exclusions & Special Card/Zone Rules**:
   - CR 108.2b / 111.6 tokens (creature tokens, Treasure tokens), CR 108.2 /
     707.10 non-card spell copies (countered permanent or instant spell copy on
     stack), CR 707.10f / 111.6 resolved permanent-spell copy dying as a token,
     and physical *Clone* copying a creature or token dying (`1`)
   - CR 614.1 / 614.6 replacement effects (*Rest in Peace*, finality counter,
     *Path to Exile*), CR 400.3 stolen opponent permanent dying (owner descends,
     controller does not)
   - CR 708.2a / 708.9 face-down manifested/cloaked Instant (`0`) vs. Creature/Land (`1`)
   - CR 712.6a MDFC back-face lands dying: *Sink into Stupor // Soporific
     Springs* (`0`) vs. *Witch Enchanter // Witch-Blessed Meadow* (`1`)
   - CR 716.4 / 721.4 Adventurer & Omen cards (countered on stack → `1`;
     resolving into exile/library → `0`)
   - CR 713.8e melded permanent dying (*Fang, Fearless l'Cie* + *Vanille,
     Cheerful l'Cie* melded into *Ragnarok, Divine Deliverance* → `2`)
4. **Live Paper Cards, Timing Rulings, Static Layers, Multiplayer, & Replay**:
   - *Stalactite Stalker* (official 2023-11-10 rulings: mid-turn arrival in Main 2
     still triggers, multiple descents trigger only once, descending during the
     end step does not retroactively trigger under CR 603.4)
   - *The Mycotyrant* (exact `X` 1/1 Fungus tokens with `"This token can't
     block"`, graveyard-exit persistence before end step, dynamic CDA P/T)
   - *Molten Collapse* (1 mode before descend, 1 or both modes after descend)
   - *Ruin-Lurker Bat*, *Enterprising Scallywag*, *Canonized in Blood*,
     *Corpses of the Lost*, activation restriction, Layer-4 & Layer-6/7 static
     abilities, negated condition, player filter
   - 3-player FFA (per-opponent individual threshold never pooled across
     opponents, CR 800.4a departure does not descend), Two-Headed Giant CR 810.5
     per-player graveyard isolation, and `Game.replayEvents` exact determinism
-/

namespace Mtg.Engine.Tests.Descended

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def descMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def descEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def descRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def descPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:16] do
    if cur.pending != .none || cur.stack.isEmpty || cur.over then break
    match cur.actor with
    | some p => cur := mustApply cur p .pass
    | none => break
  return cur

private def descAdvanceToStep (g : Game) (step : Step) (maxSteps : Nat := 80) : Game := Id.run do
  let mut cur := g
  for _ in [0:maxSteps] do
    if cur.step == step || cur.over then break
    match cur.pending with
    | .none =>
      match cur.actor with
      | some p => cur := mustApply cur p .pass
      | none => break
    | .declareAttackers | .declareBlockers => cur := applyIdle cur
    | _ => break
  return cur

private def descAdvanceToNextTurnMain (g : Game) (maxSteps : Nat := 160) : Game := Id.run do
  let startTurn := g.turnNumber
  let mut cur := g
  for _ in [0:maxSteps] do
    if cur.turnNumber > startTurn && cur.step == .precombatMain then break
    if cur.over then break
    match cur.pending with
    | .none =>
      match cur.actor with
      | some p => cur := mustApply cur p .pass
      | none => break
    | .declareAttackers | .declareBlockers => cur := applyIdle cur
    | _ => break
  return cur

private def descAddPerm (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) (summoningSick : Bool := false)
    (faceDown : Bool := false) (manifested : Bool := false)
    (transformed : Bool := false) (counters : CounterBag := #[])
    (protector : Option PlayerId := none) : Game × ObjectId :=
  let (g1, obj) := g.allocObject card owner .battlefield (some controller)
    (status := { summoningSick, faceDown, manifested, transformed, counters, protector })
  (g1, obj.id)

private def descPayIfNeeded (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .activateManaAbilities _ => mustApply g p .pay
  | _ => g

private def descCastNoTarget (g : Game) (p : PlayerId) (cardName : String) : Game :=
  let id := (handCardNamed g p cardName).id
  let g1 := mustApply g p (.cast id)
  let g2 := descPayIfNeeded g1 p
  descPassAll g2

private def descCastOneTarget (g : Game) (p : PlayerId) (cardName : String) (t : Target) : Game :=
  let id := (handCardNamed g p cardName).id
  let g1 := mustApply g p (.cast id)
  let g2 := mustApply g1 p (.target t)
  let g3 := descPayIfNeeded g2 p
  descPassAll g3

/-! ### 1. Official Gatherer LCI Paper Cards & Synthetic Fixtures -/

/-- Official Gatherer *Stalactite Stalker* (LCI). -/
private def dStalactiteStalker : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Stalactite Stalker",
    "{B}",
    "Creature — Goblin Rogue",
    "1/1",
    "Menace",
    "At the beginning of your end step, if you descended this turn, put a +1/+1 counter on this creature. (You descended if a permanent card was put into your graveyard from anywhere.)",
    "{2}{B}, Sacrifice this creature: Target creature gets -X/-X until end of turn, where X is this creature's power."
  ])

/-- Official Gatherer *The Mycotyrant* (LCI). -/
private def dTheMycotyrant : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "The Mycotyrant",
    "{1}{B}{G}",
    "Legendary Creature — Elder Fungus",
    "*/*",
    "Trample",
    "The Mycotyrant's power and toughness are each equal to the number of creatures you control that are Fungi and/or Saprolings.",
    "At the beginning of your end step, create X 1/1 black Fungus creature tokens with \"This token can't block,\" where X is the number of times you descended this turn. (You descend each time a permanent card is put into your graveyard from anywhere.)"
  ])

/-- Official Gatherer *Molten Collapse* (LCI). -/
private def dMoltenCollapse : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Molten Collapse",
    "{B}{R}",
    "Sorcery",
    "Choose one. If you descended this turn, you may choose both instead. (You descended if a permanent card was put into your graveyard from anywhere.)",
    "• Destroy target creature or planeswalker.",
    "• Destroy target noncreature, nonland permanent with mana value 1 or less."
  ])

/-- Official Gatherer *Ruin-Lurker Bat* (LCI). -/
private def dRuinLurkerBat : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Ruin-Lurker Bat",
    "{W}",
    "Creature — Bat",
    "1/1",
    "Flying, lifelink",
    "At the beginning of your end step, if you descended this turn, scry 1. (You descended if a permanent card was put into your graveyard from anywhere.)"
  ])

/-- Official Gatherer *Deep Goblin Skulltaker* (LCI). -/
private def dDeepGoblinSkulltaker : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Deep Goblin Skulltaker",
    "{2}{B}",
    "Creature — Goblin Warrior",
    "2/2",
    "Menace",
    "At the beginning of your end step, if you descended this turn, put a +1/+1 counter on this creature. (You descended if a permanent card was put into your graveyard from anywhere.)"
  ])

/-- Official Gatherer *Enterprising Scallywag* (LCI). -/
private def dEnterprisingScallywag : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Enterprising Scallywag",
    "{1}{R}",
    "Creature — Goblin Pirate",
    "2/2",
    "At the beginning of your end step, if you descended this turn, create a Treasure token. (You descended if a permanent card was put into your graveyard from anywhere.)"
  ])

/-- Official Gatherer *Broodrage Mycoid* (LCI). -/
private def dBroodrageMycoid : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Broodrage Mycoid",
    "{3}{B}",
    "Creature — Fungus",
    "4/3",
    "At the beginning of your end step, if you descended this turn, create a 1/1 black Fungus creature token with \"This token can't block.\" (You descended if a permanent card was put into your graveyard from anywhere.)"
  ])

/-- Official Gatherer *Canonized in Blood* (LCI). -/
private def dCanonizedInBlood : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Canonized in Blood",
    "{1}{B}",
    "Enchantment",
    "At the beginning of your end step, if you descended this turn, put a +1/+1 counter on target creature you control. (You descended if a permanent card was put into your graveyard from anywhere.)",
    "{5}{B}{B}, Sacrifice this enchantment: Create a 4/3 white and black Vampire Demon creature token with flying."
  ])

/-- Official Gatherer *Corpses of the Lost* (LCI). -/
private def dCorpsesOfTheLost : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Corpses of the Lost",
    "{2}{B}",
    "Enchantment",
    "Skeletons you control get +1/+0 and have haste.",
    "When this enchantment enters, create a 2/2 black Skeleton Pirate creature token.",
    "At the beginning of your end step, if you descended this turn, you may pay 1 life. If you do, return this enchantment to its owner's hand. (You descended if a permanent card was put into your graveyard from anywhere.)"
  ])

/-- Official Gatherer *Child of the Volcano* (LCI). -/
private def dChildOfTheVolcano : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Child of the Volcano",
    "{3}{R}",
    "Creature — Elemental",
    "3/3",
    "Trample",
    "At the beginning of your end step, if you descended this turn, put a +1/+1 counter on this creature. (You descended if a permanent card was put into your graveyard from anywhere.)"
  ])

/-- Synthetic fixtures exercising every CR 700.11 grammatical form. -/
private def dIfHaventDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Negated Test",
    "{U}",
    "Sorcery",
    "If you haven't descended this turn, draw a card."
  ])

private def dIfNoPlayerDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend No Player Test",
    "{1}{W}",
    "Enchantment",
    "At the beginning of your end step, if no player descended this turn, you gain 2 life."
  ])

private def dIfNoOppDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend No Opp Test",
    "{1}{B}",
    "Sorcery",
    "If no opponent descended this turn, draw a card."
  ])

private def dIfYouveDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Youve Test",
    "{U}",
    "Sorcery",
    "If you've descended this turn, draw a card."
  ])

private def dDescendedTwoOrMore : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Threshold Test",
    "{1}{U}",
    "Sorcery",
    "If you descended two or more times this turn, draw two cards."
  ])

private def dOppDescendedTwoOrMore : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Opp Threshold Test",
    "{1}{W}",
    "Sorcery",
    "If an opponent descended two or more times this turn, you gain 3 life."
  ])

private def dDescendedLastTurn : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Last Turn Test",
    "{U}",
    "Sorcery",
    "If you descended last turn, draw a card."
  ])

private def dForEachTimeDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend For Each Time Test",
    "{2}{U}",
    "Sorcery",
    "Draw a card for each time you descended this turn."
  ])

private def dForEachTimeYouveDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Youve Token Test",
    "{2}{B}",
    "Sorcery",
    "Create a 1/1 black Fungus creature token for each time you've descended this turn."
  ])

private def dTimesTargetOppDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Target Opp Metric Test",
    "{1}{B}",
    "Sorcery",
    "Target opponent loses X life, where X is the number of times that player descended this turn."
  ])

private def dEachPlayerWhoDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Player Filter Test",
    "{1}{U}",
    "Sorcery",
    "Each player who descended this turn draws a card."
  ])

private def dEachOppWhoDidntDescend : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Opp Filter Negated Test",
    "{1}{B}",
    "Sorcery",
    "Each opponent who didn't descend this turn loses 2 life."
  ])

private def dForEachPlayerWhoDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Count Players Test",
    "{2}{U}",
    "Sorcery",
    "Draw a card for each player who descended this turn."
  ])

private def dActivateOnlyIfDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Activated Test",
    "{1}{B}",
    "Creature — Goblin",
    "2/2",
    "{T}: Draw a card. Activate only if you descended this turn."
  ])

private def dLayer4DemonIfDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Layer4 Static Test",
    "{1}{B}",
    "Creature — Human",
    "2/2",
    "As long as you descended this turn, this creature is a Demon in addition to its other types."
  ])

private def dLayer67PumpIfDescended : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Descend Layer67 Static Test",
    "{1}{B}",
    "Creature — Goblin",
    "2/2",
    "As long as you descended this turn, this creature gets +2/+2 and has menace."
  ])

/-- Small test cards covering all 6 permanent types, non-permanent types, Kindred, Madness, and utility spells. -/
private def dPlainArtifact : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Relic",
    "{1}",
    "Artifact"
  ])

private def dPlainBattle : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Siege",
    "{2}{R}",
    "Battle — Siege",
    "Defense: 4"
  ])

private def dPlainCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Grizzly",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ])

private def dLegendCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Legend",
    "{1}{W}",
    "Legendary Creature — Human",
    "2/2"
  ])

private def dPlainEnchantment : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Blessing",
    "{1}{W}",
    "Enchantment"
  ])

private def dPlainPlaneswalker : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Walker",
    "{2}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3"
  ])

private def dKindredEnchantment : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Kindred Aura",
    "{1}{B}",
    "Kindred Enchantment — Goblin"
  ])

private def dPlainInstant : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Opt",
    "{U}",
    "Instant",
    "Draw a card."
  ])

private def dPlainSorcery : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Ponder",
    "{U}",
    "Sorcery",
    "Draw a card."
  ])

private def dKindredInstant : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Kindred Instant",
    "{R}",
    "Kindred Instant — Goblin",
    "You gain 1 life."
  ])

private def dKindredSorcery : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Kindred Sorcery",
    "{B}",
    "Kindred Sorcery — Goblin",
    "You gain 1 life."
  ])

private def dMadnessCreature : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Madness Hound",
    "{2}{R}",
    "Creature — Dog",
    "2/2",
    "Madness {R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ])

private def dMadnessInstant : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Madness Bolt",
    "{1}{R}",
    "Instant",
    "You gain 1 life.",
    "Madness {R} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ])

private def dMillThree : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Mill Three",
    "{U}",
    "Sorcery",
    "Mill three cards."
  ])

private def dSurveilTwo : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Surveil Two",
    "{U}",
    "Sorcery",
    "Surveil 2."
  ])

private def dDiscardOne : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Discard One",
    "{B}",
    "Instant",
    "Discard a card."
  ])

private def dSacOutlet : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Sac Outlet",
    "{1}",
    "Artifact",
    "Sacrifice a permanent: You gain 1 life."
  ])

private def dCreateSoldierToken : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Make Token",
    "{W}",
    "Sorcery",
    "Create a 1/1 white Soldier creature token."
  ])

private def dCreateTreasureToken : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Make Treasure",
    "{R}",
    "Sorcery",
    "Create a Treasure token."
  ])

private def dCopyPermanentSpell : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Copy Perm Spell",
    "{U}",
    "Instant",
    "Copy target permanent spell you control."
  ])

private def dCopyInstantSpell : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Copy Inst Spell",
    "{U}",
    "Instant",
    "Copy target instant spell you control."
  ])

private def dExileGyCard : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Exile Gy",
    "{W}",
    "Instant",
    "Exile target card from a graveyard."
  ])

private def dReturnGyToHand : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Regrowth",
    "{G}",
    "Sorcery",
    "Return target permanent card from your graveyard to your hand."
  ])

private def dMinusTwoMinusTwo : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Weaken",
    "{B}",
    "Instant",
    "Target creature gets -2/-2 until end of turn."
  ])

private def dDealTwoDamage : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Shock",
    "{R}",
    "Instant",
    "Test Shock deals 2 damage to target creature."
  ])

private def dTestAdventure : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Adventurer",
    "{2}{G}",
    "Creature — Human",
    "3/3",
    "//ADV//",
    "Test Quest",
    "{G}",
    "Instant — Adventure",
    "You gain 1 life."
  ])

private def dTestOmen : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Omen Dragon",
    "{3}{R}",
    "Creature — Dragon",
    "4/4",
    "//OMEN//",
    "Test Portent",
    "{R}",
    "Sorcery — Omen",
    "You gain 1 life."
  ])

/-! ### Guard 1: Parser, AST, `HasTextChange`, Negative Guards, & Canonical `ToOracle` Round-Trips -/

#guard
  let officialCards : Array CardDef := #[
    dStalactiteStalker, dTheMycotyrant, dMoltenCollapse, dRuinLurkerBat,
    dDeepGoblinSkulltaker, dEnterprisingScallywag, dBroodrageMycoid,
    dCanonizedInBlood, dCorpsesOfTheLost, dChildOfTheVolcano
  ]
  let syntheticCards : Array CardDef := #[
    dIfHaventDescended, dIfNoPlayerDescended, dIfNoOppDescended, dIfYouveDescended,
    dDescendedTwoOrMore, dOppDescendedTwoOrMore, dDescendedLastTurn,
    dForEachTimeDescended, dForEachTimeYouveDescended, dTimesTargetOppDescended,
    dEachPlayerWhoDescended, dEachOppWhoDidntDescend, dForEachPlayerWhoDescended,
    dActivateOnlyIfDescended, dLayer4DemonIfDescended, dLayer67PumpIfDescended
  ]
  let allOfficialOk := officialCards.all descRoundtripOk
  let allSyntheticOk := syntheticCards.all descRoundtripOk
  -- Check exact AST shapes for iconic cards
  let stalkerAstOk :=
    match dStalactiteStalker.triggeredAbilities[0]? with
    | some ta =>
      ta.interveningIf? == some (.turnHistory (.eventOccurredThisTurn .you (.descended 1)))
    | none => false
  let mycotyrantAstOk :=
    match dTheMycotyrant.triggeredAbilities[0]? with
    | some ta =>
      match ta.effect.body with
      | .create (.tokens .you (.playerMetric .timesDescendedThisTurn .you) _ _) => true
      | _ => false
    | none => false
  let moltenAstOk :=
    match dMoltenCollapse.modalSpec? with
    | some ms =>
      ms.altCountIf? == some (.turnHistory (.eventOccurredThisTurn .you (.descended 1)), .const 1, .const 2) &&
      ms.modes.size == 2
    | none => false
  -- Layer-3 `HasTextChange` invariance on `EventPattern.descended` & `EventHistoryPred`
  let tc : Array TextChange := #[TextChange.replaceColorWord .blue .red]
  let tcOk :=
    HasTextChange.applyTextChanges tc (EventPattern.descended 1) == .descended 1 &&
    HasTextChange.applyTextChanges tc (EventPattern.descended 3) == .descended 3 &&
    HasTextChange.applyTextChanges tc
      (EventHistoryPred.eventOccurredThisTurn .you (.descended 2)) ==
      .eventOccurredThisTurn .you (.descended 2)
  -- Negative parse guards: malformed descended wordings must fail parsing
  let badWord1 :=
    !(parseOracleCard (String.intercalate "\n" [
      "Bad Descend Word",
      "{U}",
      "Sorcery",
      "If you descended foo this turn, draw a card."
    ])).isOk
  let badZero :=
    !(parseOracleCard (String.intercalate "\n" [
      "Bad Descend Zero",
      "{U}",
      "Sorcery",
      "If you descended 0 or more times this turn, draw a card."
    ])).isOk
  allOfficialOk && allSyntheticOk && stalkerAstOk && mycotyrantAstOk && moltenAstOk &&
  tcOk && badWord1 && badZero

/-! ### Guard 2: All 6 Permanent Types, Non-Permanent Types, All Origin Zones, Persistence, & Turn Reset -/

#guard
  let g0 := descEveryColor descMain ⟨0⟩ 12
  -- (a) All 6 CR 110.4a permanent types + Kindred Enchantment each increment timesDescendedThisTurn by 1
  let (g0, sacId) := descAddPerm g0 dSacOutlet ⟨0⟩ ⟨0⟩
  let (g0, artId) := descAddPerm g0 dPlainArtifact ⟨0⟩ ⟨0⟩
  let (g0, batId) := descAddPerm g0 dPlainBattle ⟨0⟩ ⟨0⟩
    (counters := #[(CounterKind.defense, 4)]) (protector := some ⟨1⟩)
  let (g0, creId) := descAddPerm g0 dPlainCreature ⟨0⟩ ⟨0⟩
  let (g0, encId) := descAddPerm g0 dPlainEnchantment ⟨0⟩ ⟨0⟩
  let (g0, lndId) := descAddPerm g0 forest ⟨0⟩ ⟨0⟩
  let (g0, pwId)  := descAddPerm g0 dPlainPlaneswalker ⟨0⟩ ⟨0⟩
    (counters := #[(CounterKind.loyalty, 3)])
  let (g0, kEnId) := descAddPerm g0 dKindredEnchantment ⟨0⟩ ⟨0⟩
  let sacOne (g : Game) (pid : ObjectId) : Game :=
    let g1 := mustApply g ⟨0⟩ (.activate sacId 0)
    let g2 := mustApply g1 ⟨0⟩ (.sacrifice pid)
    let g3 := descPayIfNeeded g2 ⟨0⟩
    descPassAll g3
  let gA1 := sacOne g0 artId
  let gA2 := sacOne gA1 batId
  let gA3 := sacOne gA2 creId
  let gA4 := sacOne gA3 encId
  let gA5 := sacOne gA4 lndId
  let gA6 := sacOne gA5 pwId
  let gA7 := sacOne gA6 kEnId
  let allSixPermTypesOk :=
    !g0.descendedThisTurn ⟨0⟩ && g0.timesDescendedThisTurn ⟨0⟩ == 0 &&
    gA1.descendedThisTurn ⟨0⟩ && gA1.timesDescendedThisTurn ⟨0⟩ == 1 &&
    gA2.timesDescendedThisTurn ⟨0⟩ == 2 &&
    gA3.timesDescendedThisTurn ⟨0⟩ == 3 &&
    gA4.timesDescendedThisTurn ⟨0⟩ == 4 &&
    gA5.timesDescendedThisTurn ⟨0⟩ == 5 &&
    gA6.timesDescendedThisTurn ⟨0⟩ == 6 &&
    gA7.timesDescendedThisTurn ⟨0⟩ == 7 &&
    !gA7.descendedThisTurn ⟨1⟩ && gA7.timesDescendedThisTurn ⟨1⟩ == 0
  -- (b) Non-permanent cards (Instant, Sorcery, Kindred Instant, Kindred Sorcery) cast & resolved -> 0
  let gNP0 := descEveryColor descMain ⟨0⟩ 12
  let gNP0 := addToHand (addToHand (addToHand (addToHand gNP0 dPlainInstant ⟨0⟩) dPlainSorcery ⟨0⟩) dKindredInstant ⟨0⟩) dKindredSorcery ⟨0⟩
  let gNP1 := descCastNoTarget gNP0 ⟨0⟩ "Test Opt"
  let gNP2 := descCastNoTarget gNP1 ⟨0⟩ "Test Ponder"
  let gNP3 := descCastNoTarget gNP2 ⟨0⟩ "Test Kindred Instant"
  let gNP4 := descCastNoTarget gNP3 ⟨0⟩ "Test Kindred Sorcery"
  let nonPermZeroOk :=
    !gNP4.descendedThisTurn ⟨0⟩ && gNP4.timesDescendedThisTurn ⟨0⟩ == 0
  -- (c) Battlefield paths: destroy (Murder), 0-toughness SBA, lethal damage SBA, legend rule SBA
  let gBf0 := descEveryColor descMain ⟨0⟩ 12
  let (gBf0, c1) := descAddPerm gBf0 dPlainCreature ⟨0⟩ ⟨0⟩
  let (gBf0, c2) := descAddPerm gBf0 dPlainCreature ⟨0⟩ ⟨0⟩
  let (gBf0, c3) := descAddPerm gBf0 dPlainCreature ⟨0⟩ ⟨0⟩
  let (gBf0, leg1) := descAddPerm gBf0 dLegendCreature ⟨0⟩ ⟨0⟩
  let gBf0 := addToHand (addToHand (addToHand (addToHand gBf0 murder ⟨0⟩) dMinusTwoMinusTwo ⟨0⟩) dDealTwoDamage ⟨0⟩) dLegendCreature ⟨0⟩
  let gBf1 := descCastOneTarget gBf0 ⟨0⟩ "Murder" (.permanent c1)
  let gBf2 := descCastOneTarget gBf1 ⟨0⟩ "Test Weaken" (.permanent c2)
  let gBf3 := descCastOneTarget gBf2 ⟨0⟩ "Test Shock" (.permanent c3)
  let gBf4 := descCastNoTarget gBf3 ⟨0⟩ "Test Legend"
  let gBf5 :=
    match gBf4.pending with
    | .chooseLegend p _ _ => descPassAll (mustApply gBf4 p (.keepLegend leg1))
    | _ => gBf4
  let bfPathsOk :=
    gBf1.timesDescendedThisTurn ⟨0⟩ == 1 &&
    gBf2.timesDescendedThisTurn ⟨0⟩ == 2 &&
    gBf3.timesDescendedThisTurn ⟨0⟩ == 3 &&
    gBf5.timesDescendedThisTurn ⟨0⟩ == 4
  -- (d) Hand (discard), Library (mill 3: 2 permanent cards + 1 instant = +2; surveil 2: 1 land to gy + 1 on top = +1)
  let gDisc0 := descEveryColor descMain ⟨0⟩ 10
  let gDisc0 := addToHand (addToHand gDisc0 dPlainCreature ⟨0⟩) dDiscardOne ⟨0⟩
  let discTarget := (handCardNamed gDisc0 ⟨0⟩ "Test Grizzly").id
  let gDisc1 := mustApply (mustApply gDisc0 ⟨0⟩ (.cast (handCardNamed gDisc0 ⟨0⟩ "Test Discard One").id)) ⟨0⟩ .pay
  let gDisc2 := descPassAll gDisc1
  let gDisc3 :=
    match gDisc2.pending with
    | .resolutionChoice p _ => descPassAll (mustApply gDisc2 p (.discard discTarget))
    | _ => gDisc2
  let gMill0 := descEveryColor descMain ⟨0⟩ 10
  let gMill0 := addToLibraryTop (addToLibraryTop (addToLibraryTop gMill0 dPlainCreature ⟨0⟩) dPlainInstant ⟨0⟩) dPlainArtifact ⟨0⟩
  let gMill0 := addToHand gMill0 dMillThree ⟨0⟩
  let gMill1 := descCastNoTarget gMill0 ⟨0⟩ "Test Mill Three"
  let gSurv0 := descEveryColor descMain ⟨0⟩ 10
  let gSurv0 := addToLibraryTop (addToLibraryTop gSurv0 dPlainInstant ⟨0⟩) forest ⟨0⟩
  let gSurv0 := addToHand gSurv0 dSurveilTwo ⟨0⟩
  let gSurv1 := descCastNoTarget gSurv0 ⟨0⟩ "Test Surveil Two"
  let gSurv2 :=
    match gSurv1.pending with
    | .surveil p n _ =>
      let looked := gSurv1.scryLookedIds p n
      let gyIds := looked.filter (fun id => (gSurv1.object! id).name == "Forest")
      let topIds := looked.filter (fun id => (gSurv1.object! id).name != "Forest")
      descPassAll (mustApply gSurv1 p (.surveil topIds gyIds))
    | _ => gSurv1
  let handLibOk :=
    gDisc3.timesDescendedThisTurn ⟨0⟩ == 1 &&
    gMill1.timesDescendedThisTurn ⟨0⟩ == 2 &&
    gSurv2.timesDescendedThisTurn ⟨0⟩ == 1
  -- (e) Stack (countered permanent spell -> 1; countered instant spell -> 0)
  let gStk0 := descEveryColor (descEveryColor descMain ⟨0⟩ 10) ⟨1⟩ 10
  let gStk0 := addToHand (addToHand gStk0 dPlainCreature ⟨0⟩) dPlainInstant ⟨0⟩
  let gStk0 := addToHand (addToHand gStk0 counterspell ⟨1⟩) counterspell ⟨1⟩
  let creHandId := (handCardNamed gStk0 ⟨0⟩ "Test Grizzly").id
  let gStk1 := mustApply (mustApply gStk0 ⟨0⟩ (.cast creHandId)) ⟨0⟩ .pay
  let creStackId := gStk1.stack.back!.objectId
  let gStk2 := mustApply gStk1 ⟨0⟩ .pass
  let cs1Id := (handCardNamed gStk2 ⟨1⟩ "Counterspell").id
  let gStk3 := descPassAll (mustApply (mustApply (mustApply gStk2 ⟨1⟩ (.cast cs1Id)) ⟨1⟩ (.target (.card creStackId))) ⟨1⟩ .pay)
  let instHandId := (handCardNamed gStk3 ⟨0⟩ "Test Opt").id
  let gStk4 := mustApply (mustApply gStk3 ⟨0⟩ (.cast instHandId)) ⟨0⟩ .pay
  let instStackId := gStk4.stack.back!.objectId
  let gStk5 := mustApply gStk4 ⟨0⟩ .pass
  let cs2Id := (handCardNamed gStk5 ⟨1⟩ "Counterspell").id
  let gStk6 := descPassAll (mustApply (mustApply (mustApply gStk5 ⟨1⟩ (.cast cs2Id)) ⟨1⟩ (.target (.card instStackId))) ⟨1⟩ .pay)
  let stackCounterOk :=
    gStk3.timesDescendedThisTurn ⟨0⟩ == 1 &&
    gStk6.timesDescendedThisTurn ⟨0⟩ == 1
  -- (f) Exile via Madness (CR 702.35a): discard to exile = 0; decline Madness creature (.exile -> .graveyard) = 1;
  --     decline Madness instant (.exile -> .graveyard) = 0!
  let gMad0 := descEveryColor descMain ⟨0⟩ 10
  let gMad0 := addToHand (addToHand gMad0 dMadnessCreature ⟨0⟩) dDiscardOne ⟨0⟩
  let madCreId := (handCardNamed gMad0 ⟨0⟩ "Test Madness Hound").id
  let gMad1 := descPassAll (mustApply (mustApply gMad0 ⟨0⟩ (.cast (handCardNamed gMad0 ⟨0⟩ "Test Discard One").id)) ⟨0⟩ .pay)
  let gMad2 :=
    match gMad1.pending with
    | .resolutionChoice p _ => mustApply gMad1 p (.discard madCreId)
    | _ => gMad1
  -- Madness trigger is on the stack, card is in exile -> still 0!
  let madInExileZero := gMad2.timesDescendedThisTurn ⟨0⟩ == 0
  let gMad3 := descPassAll gMad2
  let gMad4 :=
    match gMad3.pending with
    | .resolutionChoice p _ => descPassAll (mustApply gMad3 p .decline)
    | _ => gMad3
  let madDeclineCreOne := gMad4.timesDescendedThisTurn ⟨0⟩ == 1
  -- Now same with Madness Instant: declining puts Instant in gy -> still 0!
  let gMadI0 := descEveryColor descMain ⟨0⟩ 10
  let gMadI0 := addToHand (addToHand gMadI0 dMadnessInstant ⟨0⟩) dDiscardOne ⟨0⟩
  let madInstId := (handCardNamed gMadI0 ⟨0⟩ "Test Madness Bolt").id
  let gMadI1 := descPassAll (mustApply (mustApply gMadI0 ⟨0⟩ (.cast (handCardNamed gMadI0 ⟨0⟩ "Test Discard One").id)) ⟨0⟩ .pay)
  let gMadI2 :=
    match gMadI1.pending with
    | .resolutionChoice p _ => descPassAll (mustApply gMadI1 p (.discard madInstId))
    | _ => gMadI1
  let gMadI3 :=
    match gMadI2.pending with
    | .resolutionChoice p _ => descPassAll (mustApply gMadI2 p .decline)
    | _ => gMadI2
  let madDeclineInstZero :=
    gMadI3.timesDescendedThisTurn ⟨0⟩ == 0 &&
    (gMadI3.player ⟨0⟩).graveyard.any (fun id => (gMadI3.object! id).name == "Test Madness Bolt")
  let madnessOk := madInExileZero && madDeclineCreOne && madDeclineInstZero
  -- (g) Simultaneous multi-card move (Wrath of God): 3 own creatures + 1 opp creature -> P0=3, P1=1
  let gWr0 := descEveryColor descMain ⟨0⟩ 10
  let (gWr0, _) := descAddPerm gWr0 dPlainCreature ⟨0⟩ ⟨0⟩
  let (gWr0, _) := descAddPerm gWr0 dPlainCreature ⟨0⟩ ⟨0⟩
  let (gWr0, _) := descAddPerm gWr0 dPlainCreature ⟨0⟩ ⟨0⟩
  let (gWr0, _) := descAddPerm gWr0 dPlainCreature ⟨1⟩ ⟨1⟩
  let gWr0 := addToHand gWr0 wrathOfGod ⟨0⟩
  let gWr1 := descCastNoTarget gWr0 ⟨0⟩ "Wrath of God"
  let wrathOk :=
    gWr1.timesDescendedThisTurn ⟨0⟩ == 3 &&
    gWr1.timesDescendedThisTurn ⟨1⟩ == 1
  -- (h) CR 700.11 sentence 4 persistence: exiling / bouncing permanent cards out of gy same turn still counts!
  let gPer0 := addToHand gBf1 dExileGyCard ⟨0⟩
  let gyCreId := (namedGraveyardCard gPer0 ⟨0⟩ "Test Grizzly").id
  let gPer1 := descCastOneTarget gPer0 ⟨0⟩ "Test Exile Gy" (.card gyCreId)
  let gPer2 := descCastOneTarget (addToHand gBf2 dReturnGyToHand ⟨0⟩) ⟨0⟩ "Test Regrowth"
    (.card (namedGraveyardCard gBf2 ⟨0⟩ "Test Grizzly").id)
  let persistenceOk :=
    !(gPer1.player ⟨0⟩).graveyard.contains gyCreId &&
    gPer1.descendedThisTurn ⟨0⟩ && gPer1.timesDescendedThisTurn ⟨0⟩ == 1 &&
    gPer2.descendedThisTurn ⟨0⟩ && gPer2.timesDescendedThisTurn ⟨0⟩ == 2
  -- (i) Turn-boundary reset + "if you descended last turn"
  let gNext1 := descAdvanceToNextTurnMain gBf1
  let gNext2 := descAdvanceToNextTurnMain gNext1
  let evalLastTurn (g : Game) : Bool :=
    EvalExpr.evalCondition g { controller := ⟨0⟩ }
      (.turnHistory (.eventOccurredLastTurn .you (.descended 1)))
  let turnResetOk :=
    gNext1.turnNumber == gBf1.turnNumber + 1 &&
    !gNext1.descendedThisTurn ⟨0⟩ && gNext1.timesDescendedThisTurn ⟨0⟩ == 0 &&
    evalLastTurn gNext1 &&
    gNext2.turnNumber == gBf1.turnNumber + 2 &&
    !evalLastTurn gNext2
  allSixPermTypesOk && nonPermZeroOk && bfPathsOk && handLibOk &&
  stackCounterOk && madnessOk && wrathOk && persistenceOk && turnResetOk

/-! ### Guard 3: Exclusions & Special Card/Zone Rules (Tokens, Copies, Clone, Replacements, Ownership, Face-Down, MDFC, Adventure, Omen, Meld) -/

#guard
  -- (a) CR 111.6 Tokens dying (creature token & Treasure token) -> 0
  let gTok0 := descEveryColor descMain ⟨0⟩ 12
  let gTok0 := addToHand (addToHand gTok0 dCreateSoldierToken ⟨0⟩) murder ⟨0⟩
  let gTok1 := descCastNoTarget gTok0 ⟨0⟩ "Test Make Token"
  let tokId := (namedPermanent gTok1 "Soldier").id
  let gTok2 := descCastOneTarget gTok1 ⟨0⟩ "Murder" (.permanent tokId)
  -- Treasure token sacrificed -> 0
  let gTr0 := descCastNoTarget (addToHand gTok2 dCreateTreasureToken ⟨0⟩) ⟨0⟩ "Test Make Treasure"
  let trId := (namedPermanent gTr0 "Treasure").id
  let gTr1 := mustApply gTr0 ⟨0⟩ (.tapForMana trId (.colored .red))
  let tokensOk :=
    !gTok2.descendedThisTurn ⟨0⟩ && gTok2.timesDescendedThisTurn ⟨0⟩ == 0 &&
    !gTr1.descendedThisTurn ⟨0⟩ && gTr1.timesDescendedThisTurn ⟨0⟩ == 0
  -- (b) CR 108.2 / 707.10 non-card spell copies & CR 707.10f / 111.6 resolved permanent-spell copy token:
  --     (i) countered on stack -> 0; (ii) resolved onto battlefield (as token) then destroyed -> 0;
  --     (iii) countered instant spell copy -> 0
  let gCp0 := descEveryColor (descEveryColor descMain ⟨0⟩ 12) ⟨1⟩ 12
  let gCp0 := addToHand (addToHand gCp0 dPlainCreature ⟨0⟩) dCopyPermanentSpell ⟨0⟩
  let gCp0 := addToHand gCp0 counterspell ⟨1⟩
  let gCp1 := mustApply (mustApply gCp0 ⟨0⟩ (.cast (handCardNamed gCp0 ⟨0⟩ "Test Grizzly").id)) ⟨0⟩ .pay
  let origCreStk := gCp1.stack.back!.objectId
  let gCp2 := mustApply (mustApply (mustApply gCp1 ⟨0⟩ (.cast (handCardNamed gCp1 ⟨0⟩ "Test Copy Perm Spell").id)) ⟨0⟩ (.target (.card origCreStk))) ⟨0⟩ .pay
  -- Let Copy Permanent Spell resolve so the copy of Test Grizzly sits on top of the stack
  let gCp3 := mustApply (mustApply gCp2 ⟨0⟩ .pass) ⟨1⟩ .pass
  let copyCreStk := gCp3.stack.back!.objectId
  -- Branch 1: P1 counters the permanent spell copy -> P0 does NOT descend!
  let gCpC1 := mustApply gCp3 ⟨0⟩ .pass
  let gCpC2 := descPassAll (mustApply (mustApply (mustApply gCpC1 ⟨1⟩ (.cast (handCardNamed gCpC1 ⟨1⟩ "Counterspell").id)) ⟨1⟩ (.target (.card copyCreStk))) ⟨1⟩ .pay)
  let copyCounteredZero := !gCpC2.descendedThisTurn ⟨0⟩ && gCpC2.timesDescendedThisTurn ⟨0⟩ == 0
  -- Branch 2: Let both the copy (becomes token!) and original resolve, then destroy ONLY the token copy -> 0!
  let gCpR1 := descPassAll gCp3
  let tokCopyObj := (gCpR1.battlefield.filter (fun o => o.name == "Test Grizzly" && o.printed.isToken))[0]!
  let gCpR2 := descCastOneTarget (addToHand gCpR1 murder ⟨0⟩) ⟨0⟩ "Murder" (.permanent tokCopyObj.id)
  let copyTokenDyingZero := !gCpR2.descendedThisTurn ⟨0⟩ && gCpR2.timesDescendedThisTurn ⟨0⟩ == 0
  -- Countered instant spell copy -> 0
  let gICp0 := descEveryColor (descEveryColor descMain ⟨0⟩ 12) ⟨1⟩ 12
  let gICp0 := addToHand (addToHand gICp0 dPlainInstant ⟨0⟩) dCopyInstantSpell ⟨0⟩
  let gICp0 := addToHand gICp0 counterspell ⟨1⟩
  let gICp1 := mustApply (mustApply gICp0 ⟨0⟩ (.cast (handCardNamed gICp0 ⟨0⟩ "Test Opt").id)) ⟨0⟩ .pay
  let origInstStk := gICp1.stack.back!.objectId
  let gICp2 := mustApply (mustApply (mustApply gICp1 ⟨0⟩ (.cast (handCardNamed gICp1 ⟨0⟩ "Test Copy Inst Spell").id)) ⟨0⟩ (.target (.card origInstStk))) ⟨0⟩ .pay
  let gICp3 := mustApply (mustApply gICp2 ⟨0⟩ .pass) ⟨1⟩ .pass
  let copyInstStk := gICp3.stack.back!.objectId
  let gICp4 := mustApply gICp3 ⟨0⟩ .pass
  let gICp5 := descPassAll (mustApply (mustApply (mustApply gICp4 ⟨1⟩ (.cast (handCardNamed gICp4 ⟨1⟩ "Counterspell").id)) ⟨1⟩ (.target (.card copyInstStk))) ⟨1⟩ .pay)
  let instCopyCounteredZero := !gICp5.descendedThisTurn ⟨0⟩
  let copiesOk := copyCounteredZero && copyTokenDyingZero && instCopyCounteredZero
  -- (c) Real physical *Clone* card copying a creature TOKEN then dying -> 1!
  let gCl0 := descEveryColor descMain ⟨0⟩ 12
  let (gCl0, solTokObj) := gCl0.createToken ⟨0⟩ { name := "Soldier", types := #[.creature], power := some (.fixed 1), toughness := some (.fixed 1) }
  let solTokId := solTokObj.id
  let gCl0 := addToHand (addToHand gCl0 clone ⟨0⟩) murder ⟨0⟩
  let gCl1 := descCastNoTarget gCl0 ⟨0⟩ "Clone"
  let gCl2 :=
    match gCl1.pending with
    | .chooseReplacement p _ => descPassAll (mustApply gCl1 p (.choosePermanents #[solTokId]))
    | _ => gCl1
  let cloneBfObj := (gCl2.battlefield.filter (fun o => o.id != solTokId && !o.printed.isToken))[0]!
  let cloneCopiedSoldier := gCl2.name cloneBfObj == "Soldier"
  let gCl3 := descCastOneTarget gCl2 ⟨0⟩ "Murder" (.permanent cloneBfObj.id)
  let cloneCardOk := cloneCopiedSoldier && gCl3.descendedThisTurn ⟨0⟩ && gCl3.timesDescendedThisTurn ⟨0⟩ == 1
  -- (d) CR 614.1 / 614.6 replacement effects: Rest in Peace, finality counter, Path to Exile -> 0
  let gRip0 := descEveryColor descMain ⟨0⟩ 12
  let (gRip0, _) := descAddPerm gRip0 restInPeace ⟨1⟩ ⟨1⟩
  let (gRip0, ripCre) := descAddPerm gRip0 dPlainCreature ⟨0⟩ ⟨0⟩
  let gRip0 := addToHand gRip0 murder ⟨0⟩
  let gRip1 := descCastOneTarget gRip0 ⟨0⟩ "Murder" (.permanent ripCre)
  let gFin0 := descEveryColor descMain ⟨0⟩ 12
  let (gFin0, finCre) := descAddPerm gFin0 dPlainCreature ⟨0⟩ ⟨0⟩ (counters := #[(CounterKind.finality, 1)])
  let gFin0 := addToHand gFin0 murder ⟨0⟩
  let gFin1 := descCastOneTarget gFin0 ⟨0⟩ "Murder" (.permanent finCre)
  let gPte0 := descEveryColor descMain ⟨0⟩ 12
  let (gPte0, pteCre) := descAddPerm gPte0 dPlainCreature ⟨0⟩ ⟨0⟩
  let gPte0 := addToHand gPte0 pathToExile ⟨0⟩
  let gPte1 := descCastOneTarget gPte0 ⟨0⟩ "Path to Exile" (.permanent pteCre)
  let gPte2 :=
    match gPte1.pending with
    | .resolutionChoice p _ => descPassAll (mustApply gPte1 p .decline)
    | _ => gPte1
  let replacementsOk :=
    !gRip1.battlefield.any (·.id == ripCre) && gRip1.objects.any (fun o => o.zone == .exile && o.name == "Test Grizzly") &&
    !gRip1.descendedThisTurn ⟨0⟩ && gRip1.timesDescendedThisTurn ⟨0⟩ == 0 &&
    !gFin1.battlefield.any (·.id == finCre) && gFin1.objects.any (fun o => o.zone == .exile && o.name == "Test Grizzly") &&
    !gFin1.descendedThisTurn ⟨0⟩ && gFin1.timesDescendedThisTurn ⟨0⟩ == 0 &&
    !gPte2.battlefield.any (·.id == pteCre) && gPte2.objects.any (fun o => o.zone == .exile && o.name == "Test Grizzly") &&
    !gPte2.descendedThisTurn ⟨0⟩ && gPte2.timesDescendedThisTurn ⟨0⟩ == 0
  -- (e) CR 400.3 ownership vs. control: P0 controls P1's creature via Layer 2 -> when it dies, P1 descends (1), P0 does NOT (0)!
  let gOwn0 := descEveryColor descMain ⟨0⟩ 12
  let (gOwn0, stolenId) := descAddPerm gOwn0 dPlainCreature ⟨1⟩ ⟨1⟩
  let gOwn0 := gOwn0.createEffect (.control stolenId ⟨0⟩)
  let gOwn0 := addToHand gOwn0 murder ⟨0⟩
  let gOwn1 := descCastOneTarget gOwn0 ⟨0⟩ "Murder" (.permanent stolenId)
  let ownershipOk :=
    !gOwn1.descendedThisTurn ⟨0⟩ && gOwn1.timesDescendedThisTurn ⟨0⟩ == 0 &&
    gOwn1.descendedThisTurn ⟨1⟩ && gOwn1.timesDescendedThisTurn ⟨1⟩ == 1
  -- (f) CR 708.2a / 708.9 Face-down manifested/cloaked Instant (0) vs. Creature/Land (1) dying
  let gFd0 := descEveryColor descMain ⟨0⟩ 12
  let (gFd0, fdInst) := descAddPerm gFd0 dPlainInstant ⟨0⟩ ⟨0⟩ (faceDown := true) (manifested := true)
  let (gFd0, fdCre) := descAddPerm gFd0 dPlainCreature ⟨0⟩ ⟨0⟩ (faceDown := true) (manifested := true)
  let (gFd0, fdLnd) := descAddPerm gFd0 forest ⟨0⟩ ⟨0⟩ (faceDown := true) (manifested := true)
  let gFd0 := addToHand (addToHand (addToHand gFd0 murder ⟨0⟩) murder ⟨0⟩) murder ⟨0⟩
  let gFd1 := descCastOneTarget gFd0 ⟨0⟩ "Murder" (.permanent fdInst)
  let gFd2 := descCastOneTarget gFd1 ⟨0⟩ "Murder" (.permanent fdCre)
  let gFd3 := descCastOneTarget gFd2 ⟨0⟩ "Murder" (.permanent fdLnd)
  let faceDownOk :=
    !gFd1.descendedThisTurn ⟨0⟩ && gFd1.timesDescendedThisTurn ⟨0⟩ == 0 &&
    gFd2.timesDescendedThisTurn ⟨0⟩ == 1 &&
    gFd3.timesDescendedThisTurn ⟨0⟩ == 2
  -- (g) CR 712.6a MDFC back-face land dying:
  --     Sink into Stupor // Soporific Springs (Instant front -> 0) vs.
  --     Witch Enchanter // Witch-Blessed Meadow (Creature front -> 1)
  let gMd0 := descEveryColor descMain ⟨0⟩ 12
  let (gMd0, sacMd) := descAddPerm gMd0 dSacOutlet ⟨0⟩ ⟨0⟩
  let gMd0 := addToHand gMd0 sinkIntoStupor ⟨0⟩
  let gMd1 := mustApply gMd0 ⟨0⟩ (.playBackFaceLand (handCardNamed gMd0 ⟨0⟩ "Sink into Stupor").id)
  let gMd1 :=
    match gMd1.pending with
    | .chooseReplacement p _ | .resolutionChoice p _ => descPassAll (mustApply gMd1 p .decline)
    | _ => gMd1
  let sinkBfId := (namedPermanent gMd1 "Soporific Springs").id
  let gMd2 := descPassAll (descPayIfNeeded (mustApply (mustApply gMd1 ⟨0⟩ (.activate sacMd 0)) ⟨0⟩ (.sacrifice sinkBfId)) ⟨0⟩)
  let gMdW0 := descEveryColor descMain ⟨0⟩ 12
  let (gMdW0, sacMdW) := descAddPerm gMdW0 dSacOutlet ⟨0⟩ ⟨0⟩
  let gMdW0 := addToHand gMdW0 witchEnchanter ⟨0⟩
  let gMdW1 := mustApply gMdW0 ⟨0⟩ (.playBackFaceLand (handCardNamed gMdW0 ⟨0⟩ "Witch Enchanter").id)
  let gMdW1 :=
    match gMdW1.pending with
    | .chooseReplacement p _ | .resolutionChoice p _ => descPassAll (mustApply gMdW1 p .decline)
    | _ => gMdW1
  let witchBfId := (namedPermanent gMdW1 "Witch-Blessed Meadow").id
  let gMdW2 := descPassAll (descPayIfNeeded (mustApply (mustApply gMdW1 ⟨0⟩ (.activate sacMdW 0)) ⟨0⟩ (.sacrifice witchBfId)) ⟨0⟩)
  let mdfcOk :=
    !gMd2.descendedThisTurn ⟨0⟩ && gMd2.timesDescendedThisTurn ⟨0⟩ == 0 &&
    gMdW2.descendedThisTurn ⟨0⟩ && gMdW2.timesDescendedThisTurn ⟨0⟩ == 1
  -- (h) CR 716.4 / 721.4 Adventurer & Omen cards:
  --     resolving Adventure/Omen -> 0; countering Adventure/Omen on stack -> main face Creature -> 1!
  let gAdv0 := descEveryColor (descEveryColor descMain ⟨0⟩ 12) ⟨1⟩ 12
  let gAdv0 := addToHand (addToHand gAdv0 dTestAdventure ⟨0⟩) dTestAdventure ⟨0⟩
  let gAdv0 := addToHand gAdv0 counterspell ⟨1⟩
  let advHand1 := (handCardNamed gAdv0 ⟨0⟩ "Test Adventurer").id
  let gAdvRes := descPassAll (mustApply (mustApply gAdv0 ⟨0⟩ (.castAdventure advHand1)) ⟨0⟩ .pay)
  let advResolveZero := !gAdvRes.descendedThisTurn ⟨0⟩ && gAdvRes.timesDescendedThisTurn ⟨0⟩ == 0
  let advHand2 := (handCardNamed gAdvRes ⟨0⟩ "Test Adventurer").id
  let gAdvStk := mustApply (mustApply gAdvRes ⟨0⟩ (.castAdventure advHand2)) ⟨0⟩ .pay
  let advStkId := gAdvStk.stack.back!.objectId
  let gAdvP1 := mustApply gAdvStk ⟨0⟩ .pass
  let gAdvCtr := descPassAll (mustApply (mustApply (mustApply gAdvP1 ⟨1⟩ (.cast (handCardNamed gAdvP1 ⟨1⟩ "Counterspell").id)) ⟨1⟩ (.target (.card advStkId))) ⟨1⟩ .pay)
  let advCounteredOne := gAdvCtr.descendedThisTurn ⟨0⟩ && gAdvCtr.timesDescendedThisTurn ⟨0⟩ == 1
  let gOmen0 := descEveryColor (descEveryColor descMain ⟨0⟩ 12) ⟨1⟩ 12
  let gOmen0 := addToHand (addToHand gOmen0 dTestOmen ⟨0⟩) dTestOmen ⟨0⟩
  let gOmen0 := addToHand gOmen0 counterspell ⟨1⟩
  let omenHand1 := (handCardNamed gOmen0 ⟨0⟩ "Test Omen Dragon").id
  let gOmenRes := descPassAll (mustApply (mustApply gOmen0 ⟨0⟩ (.castOmen omenHand1)) ⟨0⟩ .pay)
  let omenResolveZero := !gOmenRes.descendedThisTurn ⟨0⟩ && gOmenRes.timesDescendedThisTurn ⟨0⟩ == 0
  let omenHand2 := (handCardNamed gOmenRes ⟨0⟩ "Test Omen Dragon").id
  let gOmenStk := mustApply (mustApply gOmenRes ⟨0⟩ (.castOmen omenHand2)) ⟨0⟩ .pay
  let omenStkId := gOmenStk.stack.back!.objectId
  let gOmenP1 := mustApply gOmenStk ⟨0⟩ .pass
  let gOmenCtr := descPassAll (mustApply (mustApply (mustApply gOmenP1 ⟨1⟩ (.cast (handCardNamed gOmenP1 ⟨1⟩ "Counterspell").id)) ⟨1⟩ (.target (.card omenStkId))) ⟨1⟩ .pay)
  let omenCounteredOne := gOmenCtr.descendedThisTurn ⟨0⟩ && gOmenCtr.timesDescendedThisTurn ⟨0⟩ == 1
  let advOmenOk := advResolveZero && advCounteredOne && omenResolveZero && omenCounteredOne
  -- (i) CR 713.8e Melded permanent dying -> counts as 2 permanent cards!
  let gMeldUp := emptyHand (emptyHand (descAdvanceToStep (skipTo started .upkeep 40) .upkeep) ⟨0⟩) ⟨1⟩
  let gMeld0 := addPermanent (addPermanent gMeldUp vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨0⟩ ⟨0⟩
  let gMeld1 := skipTo gMeld0 .precombatMain 40
  let gMeld2 := descEveryColor (descPassAll gMeld1) ⟨0⟩ 12
  let gMeld3 :=
    match gMeld2.pending with
    | .resolutionChoice p _ => descEveryColor (Idle.settle (mustApply gMeld2 p .accept) 40) ⟨0⟩ 12
    | _ => gMeld2
  let ragObj := namedPermanent gMeld3 "Ragnarok, Divine Deliverance"
  let gMeld4 := addToHand gMeld3 murder ⟨0⟩
  let gMeld5 := descCastOneTarget gMeld4 ⟨0⟩ "Murder" (.permanent ragObj.id)
  let meldOk :=
    gMeld5.descendedThisTurn ⟨0⟩ &&
    gMeld5.timesDescendedThisTurn ⟨0⟩ == 2 &&
    (gMeld5.player ⟨0⟩).graveyard.size >= 2
  tokensOk && copiesOk && cloneCardOk && replacementsOk && ownershipOk &&
  faceDownOk && mdfcOk && advOmenOk && meldOk

/-! ### Guard 4: Live Paper Cards, Official Rulings, Layers, Multiplayer (FFA / 2HG / CR 800.4a), & Replay -/

#guard
  -- (a) *Stalactite Stalker* (all 2023-11-10 official rulings!):
  --     (i) No descend -> does NOT trigger at end step
  let gSt0 := descEveryColor descMain ⟨0⟩ 10
  let (gSt0, stalker0) := descAddPerm gSt0 dStalactiteStalker ⟨0⟩ ⟨0⟩
  let gStEnd0 := descPassAll (descAdvanceToStep gSt0 .end)
  let stalkerNoDescOk := (gStEnd0.object! stalker0).status.plusOnePlusOne == 0
  --     (ii) Descend during end step (after end step began) -> does NOT retroactively trigger (CR 603.4)!
  let gStLate0 := descEveryColor gStEnd0 ⟨0⟩ 6
  let (gStLate0, lateCre) := descAddPerm gStLate0 dPlainCreature ⟨0⟩ ⟨0⟩
  let gStLate0 := addToHand gStLate0 murder ⟨0⟩
  let gStLate1 := descCastOneTarget gStLate0 ⟨0⟩ "Murder" (.permanent lateCre)
  let stalkerLateNoTrigOk :=
    gStLate1.descendedThisTurn ⟨0⟩ && (gStLate1.object! stalker0).status.plusOnePlusOne == 0
  --     (iii) Descend TWICE in Main 1, cast *Stalactite Stalker* in Main 2 -> triggers ONCE at end step (+1/+1)!
  let gStM1 := descEveryColor descMain ⟨0⟩ 10
  let (gStM1, m1c1) := descAddPerm gStM1 dPlainCreature ⟨0⟩ ⟨0⟩
  let (gStM1, m1c2) := descAddPerm gStM1 dPlainCreature ⟨0⟩ ⟨0⟩
  let gStM1 := addToHand (addToHand (addToHand gStM1 murder ⟨0⟩) murder ⟨0⟩) dStalactiteStalker ⟨0⟩
  let gStM1 := descCastOneTarget gStM1 ⟨0⟩ "Murder" (.permanent m1c1)
  let gStM1 := descCastOneTarget gStM1 ⟨0⟩ "Murder" (.permanent m1c2)
  let gStM2 := descEveryColor (descAdvanceToStep gStM1 .postcombatMain) ⟨0⟩ 6
  let gStM2 := descCastNoTarget gStM2 ⟨0⟩ "Stalactite Stalker"
  let stalkerM2Id := (namedPermanent gStM2 "Stalactite Stalker").id
  let gStM2End := descPassAll (descAdvanceToStep gStM2 .end)
  let stalkerMidTurnOnceOk :=
    gStM2End.timesDescendedThisTurn ⟨0⟩ == 2 &&
    (gStM2End.object! stalkerM2Id).status.plusOnePlusOne == 1
  -- (b) *The Mycotyrant*: descend 3 times, exile 1 card from gy before end step -> STILL creates 3 Fungus tokens
  --     with "This token can't block" and CDA P/T becomes 4/4 (The Mycotyrant + 3 Fungus tokens)!
  let gMy0 := descEveryColor descMain ⟨0⟩ 12
  let (gMy0, mycoId) := descAddPerm gMy0 dTheMycotyrant ⟨0⟩ ⟨0⟩
  let (gMy0, mc1) := descAddPerm gMy0 dPlainCreature ⟨0⟩ ⟨0⟩
  let (gMy0, mc2) := descAddPerm gMy0 dPlainArtifact ⟨0⟩ ⟨0⟩
  let (gMy0, mc3) := descAddPerm gMy0 dPlainEnchantment ⟨0⟩ ⟨0⟩
  let (gMy0, sacMy) := descAddPerm gMy0 dSacOutlet ⟨0⟩ ⟨0⟩
  let sacMyOne (g : Game) (pid : ObjectId) : Game :=
    descPassAll (descPayIfNeeded (mustApply (mustApply g ⟨0⟩ (.activate sacMy 0)) ⟨0⟩ (.sacrifice pid)) ⟨0⟩)
  let gMy1 := sacMyOne (sacMyOne (sacMyOne gMy0 mc1) mc2) mc3
  let gMy2 := descCastOneTarget (addToHand gMy1 dExileGyCard ⟨0⟩) ⟨0⟩ "Test Exile Gy"
    (.card (namedGraveyardCard gMy1 ⟨0⟩ "Test Grizzly").id)
  let gMyEnd := descPassAll (descAdvanceToStep gMy2 .end)
  let fungiTokens := gMyEnd.battlefield.filter (fun o => o.printed.isToken && o.name == "Fungus")
  let mycotyrantOk :=
    gMyEnd.timesDescendedThisTurn ⟨0⟩ == 3 &&
    fungiTokens.size == 3 &&
    gMyEnd.power (gMyEnd.object! mycoId) == 4 &&
    gMyEnd.toughness (gMyEnd.object! mycoId) == 4 &&
    fungiTokens.all (fun t => !gMyEnd.canBlock t (gMyEnd.object! mycoId))
  -- (c) *Molten Collapse*: 1 mode before descend, both modes after descend!
  let gMc0 := descEveryColor descMain ⟨0⟩ 10
  let (gMc0, oppCre) := descAddPerm gMc0 dPlainCreature ⟨1⟩ ⟨1⟩
  let (gMc0, oppArt) := descAddPerm gMc0 dPlainArtifact ⟨1⟩ ⟨1⟩
  let gMc0 := addToHand gMc0 dMoltenCollapse ⟨0⟩
  let mcBeforeMax := gMc0.maxModesFor ⟨0⟩ dMoltenCollapse
  -- Now descend once on P0's side, then cast Molten Collapse choosing BOTH modes!
  let (gMc1, ownSac) := descAddPerm gMc0 dPlainCreature ⟨0⟩ ⟨0⟩
  let (gMc1, sacMc) := descAddPerm gMc1 dSacOutlet ⟨0⟩ ⟨0⟩
  let gMc2 := descPassAll (descPayIfNeeded (mustApply (mustApply gMc1 ⟨0⟩ (.activate sacMc 0)) ⟨0⟩ (.sacrifice ownSac)) ⟨0⟩)
  let mcAfterMax := gMc2.maxModesFor ⟨0⟩ dMoltenCollapse
  let mcAfterMin := gMc2.minModesFor ⟨0⟩ dMoltenCollapse
  let mcHandId := (handCardNamed gMc2 ⟨0⟩ "Molten Collapse").id
  let gMc3 := mustApply gMc2 ⟨0⟩ (.cast mcHandId)
  let gMc4 := mustApply gMc3 ⟨0⟩ (.chooseMode 0)
  let gMc5 := mustApply gMc4 ⟨0⟩ (.chooseMode 1)
  let gMc6 := mustApply gMc5 ⟨0⟩ (.target (.permanent oppCre))
  let gMc7 := mustApply gMc6 ⟨0⟩ (.target (.permanent oppArt))
  let gMc8 := descPassAll (mustApply gMc7 ⟨0⟩ .pay)
  let moltenCollapseOk :=
    mcBeforeMax == 1 && mcAfterMax == 2 && mcAfterMin == 1 &&
    !gMc8.battlefield.any (fun o => o.id == oppCre || o.id == oppArt)
  -- (d) *Ruin-Lurker Bat* & *Enterprising Scallywag* end-step triggers
  let gBat0 := descEveryColor descMain ⟨0⟩ 10
  let (gBat0, _) := descAddPerm gBat0 dRuinLurkerBat ⟨0⟩ ⟨0⟩
  let (gBat0, _) := descAddPerm gBat0 dEnterprisingScallywag ⟨0⟩ ⟨0⟩
  let (gBat0, batSac) := descAddPerm gBat0 dPlainCreature ⟨0⟩ ⟨0⟩
  let gBat0 := addToHand gBat0 murder ⟨0⟩
  let gBat1 := descCastOneTarget gBat0 ⟨0⟩ "Murder" (.permanent batSac)
  let gBatEnd0 := descAdvanceToStep gBat1 .end
  let gBatEnd1 :=
    match gBatEnd0.pending with
    | .chooseTriggerToStack p => mustApply gBatEnd0 p (.stackTriggers #[0, 1])
    | _ => gBatEnd0
  let gBatEnd2 := descPassAll gBatEnd1
  let batScryPrompted :=
    match gBatEnd2.pending with
    | .scry _ 1 _ => true
    | _ => false
  let gBatEnd3 :=
    match gBatEnd2.pending with
    | .scry p n _ => descPassAll (mustApply gBatEnd2 p (.scry (gBatEnd2.scryLookedIds p n) #[]))
    | _ => gBatEnd2
  let batScallywagOk :=
    batScryPrompted &&
    gBatEnd3.battlefield.any (fun o => o.name == "Treasure" && o.printed.isToken)
  -- (d2) *Canonized in Blood* & *Corpses of the Lost* live end-step triggers
  let gCan0 := descEveryColor descMain ⟨0⟩ 10
  let (gCan0, _) := descAddPerm gCan0 dCanonizedInBlood ⟨0⟩ ⟨0⟩
  let (gCan0, canTarget) := descAddPerm gCan0 dPlainCreature ⟨0⟩ ⟨0⟩
  let (gCan0, canSac) := descAddPerm gCan0 dPlainCreature ⟨0⟩ ⟨0⟩
  let gCan1 := descCastOneTarget (addToHand gCan0 murder ⟨0⟩) ⟨0⟩ "Murder" (.permanent canSac)
  let gCanEnd0 := descAdvanceToStep gCan1 .end
  let gCanEnd1 :=
    match gCanEnd0.pending with
    | .chooseTargets p => descPassAll (mustApply gCanEnd0 p (.target (.permanent canTarget)))
    | _ => descPassAll gCanEnd0
  let canonizedOk := (gCanEnd1.object! canTarget).status.plusOnePlusOne == 1
  let gCor0 := descEveryColor descMain ⟨0⟩ 10
  let (gCor0, _) := descAddPerm gCor0 dCorpsesOfTheLost ⟨0⟩ ⟨0⟩
  let (gCor0, corSac) := descAddPerm gCor0 dPlainCreature ⟨0⟩ ⟨0⟩
  let gCor1 := descCastOneTarget (addToHand gCor0 murder ⟨0⟩) ⟨0⟩ "Murder" (.permanent corSac)
  let corLifePre := (gCor1.player ⟨0⟩).life
  let gCorEnd0 := descPassAll (descAdvanceToStep gCor1 .end)
  let gCorEnd1 :=
    match gCorEnd0.pending with
    | .resolutionChoice p _ => descPassAll (mustApply gCorEnd0 p .accept)
    | _ => gCorEnd0
  let corpsesOk :=
    (gCorEnd1.player ⟨0⟩).life == corLifePre - 1 &&
    !onBattlefield gCorEnd1 "Corpses of the Lost" &&
    (gCorEnd1.handObjects ⟨0⟩).any (fun o => o.name == "Corpses of the Lost")
  -- (d3) Live `"Draw a card for each time you descended this turn."` & discourse-bound
  --      `"Target opponent loses X life, where X is the number of times that player descended this turn."`
  let gDraw0 := addToHand gMy1 dForEachTimeDescended ⟨0⟩
  let drawHandPre := (gDraw0.player ⟨0⟩).hand.size
  let gDraw1 := descCastNoTarget gDraw0 ⟨0⟩ "Descend For Each Time Test"
  -- Cast 1 card (-1), drew 3 cards (+3) -> net +2!
  let forEachDrawOk := (gDraw1.player ⟨0⟩).hand.size == drawHandPre + 2
  -- (e) Activation restriction & Layer-4 / Layer-6/7 static conditions
  let gStat0 := descEveryColor descMain ⟨0⟩ 10
  let (gStat0, actId) := descAddPerm gStat0 dActivateOnlyIfDescended ⟨0⟩ ⟨0⟩
  let (gStat0, l4Id) := descAddPerm gStat0 dLayer4DemonIfDescended ⟨0⟩ ⟨0⟩
  let (gStat0, l67Id) := descAddPerm gStat0 dLayer67PumpIfDescended ⟨0⟩ ⟨0⟩
  let (gStat0, feedId) := descAddPerm gStat0 dPlainCreature ⟨0⟩ ⟨0⟩
  let gStat0 := addToHand gStat0 murder ⟨0⟩
  let actBlockedBefore := !(gStat0.apply ⟨0⟩ (.activate actId 0)).isOk
  let l4OffBefore := !gStat0.hasSubtype (gStat0.object! l4Id) (CardSubtype.ofName "Demon")
  let l67OffBefore := gStat0.power (gStat0.object! l67Id) == 2 && !gStat0.hasMenace (gStat0.object! l67Id)
  let gStat1 := descCastOneTarget gStat0 ⟨0⟩ "Murder" (.permanent feedId)
  let l4OnAfter := gStat1.hasSubtype (gStat1.object! l4Id) (CardSubtype.ofName "Demon")
  let l67OnAfter := gStat1.power (gStat1.object! l67Id) == 4 && gStat1.hasMenace (gStat1.object! l67Id)
  let gStat2 := descPassAll (descPayIfNeeded (mustApply gStat1 ⟨0⟩ (.activate actId 0)) ⟨0⟩)
  let actAllowedAfter := (gStat2.player ⟨0⟩).hand.size == (gStat1.player ⟨0⟩).hand.size + 1
  let gStatNext := descAdvanceToNextTurnMain gStat2
  let l4OffNextTurn := !gStatNext.hasSubtype (gStatNext.object! l4Id) (CardSubtype.ofName "Demon")
  let staticActOk :=
    actBlockedBefore && l4OffBefore && l67OffBefore &&
    l4OnAfter && l67OnAfter && actAllowedAfter && l4OffNextTurn
  -- (f) Negated condition ("if you haven't descended this turn") & PlayerFilter ("Each player who descended this turn")
  let gNeg0 := descEveryColor descMain ⟨0⟩ 10
  let gNeg0 := addToHand (addToHand gNeg0 dIfHaventDescended ⟨0⟩) dEachPlayerWhoDescended ⟨0⟩
  let handBeforeNeg := (gNeg0.player ⟨0⟩).hand.size
  let gNeg1 := descCastNoTarget gNeg0 ⟨0⟩ "Descend Negated Test"
  -- Drew 1 card (net hand size unchanged: -1 cast +1 draw)
  let negDrewOk := (gNeg1.player ⟨0⟩).hand.size == handBeforeNeg
  -- Now descend P0 (not P1) and cast "Each player who descended this turn draws a card."
  let (gNeg1, negSac) := descAddPerm gNeg1 dPlainCreature ⟨0⟩ ⟨0⟩
  let gNeg2 := descCastOneTarget (addToHand gNeg1 murder ⟨0⟩) ⟨0⟩ "Murder" (.permanent negSac)
  let p0HandPre := (gNeg2.player ⟨0⟩).hand.size
  let p1HandPre := (gNeg2.player ⟨1⟩).hand.size
  let gNeg3 := descCastNoTarget gNeg2 ⟨0⟩ "Descend Player Filter Test"
  let filterDrewOk :=
    (gNeg3.player ⟨0⟩).hand.size == p0HandPre && -- -1 cast +1 draw
    (gNeg3.player ⟨1⟩).hand.size == p1HandPre
  -- (g) 3-player FFA:
  --     (i) Per-opponent individual threshold (NEVER pooled across opponents!)
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opp1 := (g3p0.livingOpponents ap3)[0]!.id
  let opp2 := (g3p0.livingOpponents ap3)[1]!.id
  let g3p0 := descEveryColor g3p0 ap3 12
  let (g3p0, o1c1) := descAddPerm g3p0 dPlainCreature opp1 opp1
  let (g3p0, o1c2) := descAddPerm g3p0 dPlainCreature opp1 opp1
  let (g3p0, o2c1) := descAddPerm g3p0 dPlainCreature opp2 opp2
  let g3p0 := addToHand (addToHand (addToHand g3p0 murder ap3) murder ap3) murder ap3
  -- Kill 1 of opp1's creatures and 1 of opp2's creatures -> each descended once (total 2 across opponents, but neither ≥ 2!)
  let g3p1 := descCastOneTarget g3p0 ap3 "Murder" (.permanent o1c1)
  let g3p2 := descCastOneTarget g3p1 ap3 "Murder" (.permanent o2c1)
  let oppGe2Cond : Condition := .turnHistory (.eventOccurredThisTurn .opponent (.descended 2))
  let notPooledOk :=
    g3p2.timesDescendedThisTurn opp1 == 1 &&
    g3p2.timesDescendedThisTurn opp2 == 1 &&
    !EvalExpr.evalCondition g3p2 { controller := ap3 } oppGe2Cond
  -- Kill opp1's second creature -> now opp1 individually descended 2 times -> TRUE!
  let g3p3 := descCastOneTarget g3p2 ap3 "Murder" (.permanent o1c2)
  let indivGe2Ok :=
    g3p3.timesDescendedThisTurn opp1 == 2 &&
    EvalExpr.evalCondition g3p3 { controller := ap3 } oppGe2Cond
  --     (ib) Live discourse-bound `"Target opponent loses X life, where X is the number of times that player descended this turn."`
  let g3pOppLoss0 := addToHand g3p3 dTimesTargetOppDescended ap3
  let opp1LifePre := (g3pOppLoss0.player opp1).life
  let g3pOppLoss1 := descCastOneTarget g3pOppLoss0 ap3 "Descend Target Opp Metric Test" (.player opp1)
  let targetOppMetricOk := (g3pOppLoss1.player opp1).life == opp1LifePre - 2
  --     (ic) Live 3-player FFA `"Each opponent who didn't descend this turn loses 2 life."`:
  --          after ONLY opp1 descended (g3p1), opp2 loses 2 life and opp1 loses 0!
  let g3pFilt0 := addToHand g3p1 dEachOppWhoDidntDescend ap3
  let o1PreF := (g3pFilt0.player opp1).life
  let o2PreF := (g3pFilt0.player opp2).life
  let g3pFilt1 := descCastNoTarget g3pFilt0 ap3 "Descend Opp Filter Negated Test"
  let oppDidntFilter3pOk :=
    (g3pFilt1.player opp1).life == o1PreF &&
    (g3pFilt1.player opp2).life == o2PreF - 2
  --     (id) `"If no opponent descended this turn"`: true on g3p0, false on g3p1 (even though opp2 hasn't!)
  let noOppCond : Condition := .not (.turnHistory (.eventOccurredThisTurn .opponent (.descended 1)))
  let noOpp3pOk :=
    EvalExpr.evalCondition g3p0 { controller := ap3 } noOppCond &&
    !EvalExpr.evalCondition g3p1 { controller := ap3 } noOppCond
  --     (ii) CR 800.4a departure does NOT count as descending
  let gDep0 := skipTo miniThreePlayer .precombatMain 40
  let depOpp := (gDep0.livingOpponents gDep0.activePlayer)[0]!.id
  let (gDep0, _) := descAddPerm gDep0 dPlainCreature depOpp depOpp
  let gDep1 := mustApply gDep0 depOpp .concede
  let departureOk :=
    !gDep1.descendedThisTurn depOpp && gDep1.timesDescendedThisTurn depOpp == 0
  -- (h) Two-Headed Giant (CR 810.5): teammate's graveyard is distinct from yours!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := ((g2h0.teamMembers p0).filter (· != p0))[0]!
  let g2h0 := descEveryColor g2h0 p0 10
  let (g2h0, mateCre) := descAddPerm g2h0 dPlainCreature mate mate
  let g2h0 := addToHand g2h0 murder p0
  let g2h1 := descCastOneTarget g2h0 p0 "Murder" (.permanent mateCre)
  let twoHgOk :=
    !g2h1.descendedThisTurn p0 && g2h1.timesDescendedThisTurn p0 == 0 &&
    g2h1.descendedThisTurn mate && g2h1.timesDescendedThisTurn mate == 1
  -- (i) `Game.replayEvents` exact determinism across full live sequences!
  let replayMycoOk :=
    gMy0.replayEvents (gMyEnd.events.extract gMy0.events.size gMyEnd.events.size) == gMyEnd
  let replayMoltenOk :=
    gMc0.replayEvents (gMc8.events.extract gMc0.events.size gMc8.events.size) == gMc8
  let replay3pOk :=
    g3p0.replayEvents (g3p3.events.extract g3p0.events.size g3p3.events.size) == g3p3
  stalkerNoDescOk && stalkerLateNoTrigOk && stalkerMidTurnOnceOk &&
  mycotyrantOk && moltenCollapseOk && batScallywagOk &&
  canonizedOk && corpsesOk && forEachDrawOk &&
  staticActOk && negDrewOk && filterDrewOk &&
  notPooledOk && indivGe2Ok && targetOppMetricOk && oppDidntFilter3pOk && noOpp3pOk &&
  departureOk && twoHgOk &&
  replayMycoOk && replayMoltenOk && replay3pOk

end Mtg.Engine.Tests.Descended
