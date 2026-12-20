import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Party (CR 700.8 — CR 700.8a–d)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering **CR 700.8** (*"A player's party consists of up to one Cleric creature
that player controls, up to one Rogue creature they control, up to one Warrior
creature they control, and up to one Wizard creature they control."*), including
**CR 700.8a–d**:

1. **Parser, AST (`PlayerMetric.partySize`, `PlayerPred.hasFullParty`,
   `PlayerOp.choosePartyThenSacrificeRest`, subtype-addition CDA), Layer-3
   `HasTextChange`, Negative Parse Guards, & Canonical `ToOracle` Round-Trips**:
   - Official Gatherer paper CR 700.8 cards (with and without reminder text):
     *Archpriest of Iona*, *Spoils of Adventure*, *Deadly Alliance*,
     *Concerted Defense*, *Squad Commander*, *Stonework Packbeast*,
     *Ardent Electromancer*, *Malakir Blood-Priest*, *Cascade Seer*,
     *Thundering Sparkmage*, *Strength of Solidarity*, *Kabira Outrider*,
     *Ravager's Mace*, and *Stick Together* (CR 700.8d)
   - Synthetic grammatical forms: negated & existential full-party conditions
     (`"you don't have a full party"`, `"an opponent has a full party"`,
     `"a player has a full party"`, `"no player has a full party"`,
     `"no opponent has a full party"`), numeric party-size threshold conditions
     (`"there are two or more creatures in your party"`), player filters
     (`"Each player who has a full party"`, `"Each opponent who doesn't have a
     full party"`), possessive party-size values (`"that player's party"`),
     prefix `"For each creature in your party, ..."`, activation restrictions
     (`"Activate only if you have a full party"`), and Layer-4 / Layer-6/7
     party-gated static abilities
   - Layer-3 `HasTextChange` invariance on party AST vs. creature-type CDA
   - Negative parse guards
2. **Core CR 700.8a–c Evaluation & Optimal Bipartite Matching**:
   - Party sizes `0..4`, duplicate single-role creatures, single multi-role /
     Changeling / *Stonework Packbeast* capping at `1` (CR 700.8b), optimal
     reassignment across overlapping dual-role pairs, 3-creature Hall matching,
     4-creature augmenting-path chain, and 3/4/5 Changelings
   - Exclusions: noncreature Kindred Cleric, uncrewed vs. crewed Vehicle Cleric,
     opponent creatures, off-battlefield zones (hand/graveyard/exile/stack),
     phased-out creatures (CR 702.26b), face-down 2/2 creatures (CR 708.2a),
     and stolen opponent creatures (controller vs. owner)
3. **Layers 1a/3/4/6/7 & Live Paper Party Card Execution**:
   - Layer-1a *Clone* copying a Wizard, Layer-3 *Artificial Evolution*
     (`Cleric → Goblin`) on a Cleric creature vs. text-change immunity on a
     Party spell, Layer-4 `"all creature types"` (*Maskwood Nexus* effect) and
     `"loses all creature types"` (*Witness Protection* effect), *Stonework
     Packbeast* & subtype-less CDA creature functioning in all zones (Gatherer
     2020-09-25 ruling), Layer-4 static abilities gated by `"As long as you
     have a full party"` and `"As long as there are two or more creatures in
     your party"`
   - Live card execution: *Archpriest of Iona* (dynamic `*/2` CDA + full-party
     combat trigger), *Spoils of Adventure* & *Deadly Alliance* cost reductions
     (`0..4` generic, preserving colored mana), *Concerted Defense* taxing
     `{1}` + `{1}` per party member, *Squad Commander* ETB tokens + full-party
     combat buff, *Ardent Electromancer* mana, *Malakir Blood-Priest* drain,
     *Cascade Seer* scry, *Thundering Sparkmage* damage, *Strength of
     Solidarity* counters, *Kabira Outrider* pump, *Ravager's Mace* dynamic
     equipment pump, activation restriction, negated/filter/possessive spells
4. **Core CR 700.8d (*Stick Together*) Runtime Gameplay**:
   - Interactive APNAP ordering and simultaneous batch sacrifice (verified via
     single-batch death trigger counting)
   - Valid selections: full party (4), partial party (1–3), empty party (`#[]`
     and `.decline`), multi-type + single-type valid assignment, 4 Changelings
   - Invalid selection rejections: two pure Clerics, 5 Changelings, non-party
     Bear, opponent creature, duplicate ID
   - Zero party-eligible creatures (no prompt opened; Bears still sacrificed)
   - CR 115.10a non-targeting (Hexproof / Shroud / Protection choosable;
     Indestructible unchosen still sacrificed), CR 101.2 `cantSacrificeObject`,
     phased-out creature untouched (CR 702.26b), face-down creature sacrificed,
     noncreature Kindred Cleric untouched
   - Replacement effects (*Rest in Peace* exile replacement; two non-commuting
     zone replacements pausing & resuming cleanly via `sacrificePermanentsLoop`)
   - 3-player FFA APNAP ordering & CR 800.4a mid-prompt departure (both prompted
     player and waiting player conceding), Two-Headed Giant per-player party
     isolation (CR 810.5), CR 724 controlling another player during *Stick
     Together*, `Agent.choose` / `defaultChoiceAction` maximum-size valid party
     heuristic, and `Game.replayEvents` exact determinism
-/

namespace Mtg.Engine.Tests.Party

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def partyMain : Game :=
  emptyHand (emptyHand miniAfterDraw ⟨0⟩) ⟨1⟩

private def partyEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def partyRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def partyPassAll (g : Game) : Game := Id.run do
  let mut cur := g
  for _ in [0:16] do
    if cur.pending != .none || cur.stack.isEmpty || cur.over then break
    match cur.actor with
    | some p => cur := mustApply cur p .pass
    | none => break
  return cur

private def partyAdvanceToStep (g : Game) (step : Step) (maxSteps : Nat := 80) : Game := Id.run do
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

private def partyAddPerm (g : Game) (card : CardDef) (owner : PlayerId)
    (controller : PlayerId := owner) (summoningSick : Bool := false)
    (faceDown : Bool := false) (manifested : Bool := false)
    (phasedOut : Bool := false) : Game × ObjectId :=
  let (g1, obj) := g.allocObject card owner .battlefield (some controller)
    (status := { summoningSick, faceDown, manifested, phasedOut })
  (g1, obj.id)

private def partyPayIfNeeded (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .activateManaAbilities _ => mustApply g p .pay
  | _ => g

private def partyCastNoTarget (g : Game) (p : PlayerId) (cardName : String) : Game :=
  let id := (handCardNamed g p cardName).id
  let g1 := mustApply g p (.cast id)
  let g2 := partyPayIfNeeded g1 p
  partyPassAll g2

private def isAlive (g : Game) (id : ObjectId) : Bool :=
  (g.findObject? id).any (·.isOnBattlefield)

private def partyCastOneTarget (g : Game) (p : PlayerId) (cardName : String) (t : Target) : Game :=
  let id := (handCardNamed g p cardName).id
  let g1 := mustApply g p (.cast id)
  let g2 := mustApply g1 p (.target t)
  let g3 := partyPayIfNeeded g2 p
  partyPassAll g3

/-! ### 1. Official Gatherer CR 700.8 Paper Cards & Synthetic Fixtures -/

/-- Official Gatherer *Archpriest of Iona* (ZNR). -/
private def pArchpriestOfIona : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Archpriest of Iona",
    "{W}",
    "Creature — Human Cleric",
    "*/2",
    "Archpriest of Iona's power is equal to the number of creatures in your party. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)",
    "At the beginning of combat on your turn, if you have a full party, target creature gets +1/+1 and gains flying until end of turn."
  ])

/-- Official Gatherer *Spoils of Adventure* (ZNR). -/
private def pSpoilsOfAdventure : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Spoils of Adventure",
    "{4}{W}{U}",
    "Instant",
    "This spell costs {1} less to cast for each creature in your party. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)",
    "You gain 3 life and draw three cards."
  ])

/-- Official Gatherer *Deadly Alliance* (ZNR). -/
private def pDeadlyAlliance : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Deadly Alliance",
    "{4}{B}",
    "Instant",
    "This spell costs {1} less to cast for each creature in your party. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)",
    "Destroy target creature or planeswalker."
  ])

/-- Official Gatherer *Concerted Defense* (ZNR). -/
private def pConcertedDefense : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Concerted Defense",
    "{U}",
    "Instant",
    "Counter target noncreature spell unless its controller pays {1} plus an additional {1} for each creature in your party. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)"
  ])

/-- Official Gatherer *Squad Commander* (ZNR). -/
private def pSquadCommander : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Squad Commander",
    "{3}{W}",
    "Creature — Kor Warrior",
    "3/3",
    "When this creature enters, create a 1/1 white Kor Warrior creature token for each creature in your party. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)",
    "At the beginning of combat on your turn, if you have a full party, creatures you control get +1/+0 and gain indestructible until end of turn."
  ])

/-- Official Gatherer *Stonework Packbeast* (ZNR). -/
private def pStoneworkPackbeast : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Stonework Packbeast",
    "{2}",
    "Artifact Creature — Beast",
    "2/1",
    "Stonework Packbeast is also a Cleric, Rogue, Warrior, and Wizard.",
    "{2}: Add one mana of any color."
  ])

/-- Subtype-less artifact creature with the CR 604.3 party subtype-addition CDA
(exercises the `Layer4.hasSubtype` CDA fast-path when `bc.subtypes.isEmpty`). -/
private def pSubtypelessPartyCda : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Automaton",
    "{2}",
    "Artifact Creature",
    "2/2",
    "This card is also a Cleric, Rogue, Warrior, and Wizard."
  ])

/-- Official Gatherer *Ardent Electromancer* (ZNR). -/
private def pArdentElectromancer : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Ardent Electromancer",
    "{2}{R}",
    "Creature — Human Wizard",
    "3/2",
    "When this creature enters, add {R} for each creature in your party. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)"
  ])

/-- Official Gatherer *Malakir Blood-Priest* (ZNR). -/
private def pMalakirBloodPriest : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Malakir Blood-Priest",
    "{1}{B}",
    "Creature — Vampire Cleric",
    "2/1",
    "When this creature enters, each opponent loses X life and you gain X life, where X is the number of creatures in your party. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)"
  ])

/-- Official Gatherer *Cascade Seer* (ZNR). -/
private def pCascadeSeer : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Cascade Seer",
    "{3}{U}",
    "Creature — Merfolk Wizard",
    "3/3",
    "When this creature enters, scry X, where X is the number of creatures in your party. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)"
  ])

/-- Official Gatherer *Thundering Sparkmage* (ZNR). -/
private def pThunderingSparkmage : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Thundering Sparkmage",
    "{3}{R}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature enters, it deals X damage to target creature or planeswalker, where X is the number of creatures in your party. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)"
  ])

/-- Official Gatherer *Strength of Solidarity* (ZNR). -/
private def pStrengthOfSolidarity : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Strength of Solidarity",
    "{G}",
    "Sorcery",
    "Choose target creature you control. Put a +1/+1 counter on it for each creature in your party. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)"
  ])

/-- Official Gatherer *Kabira Outrider* (ZNR). -/
private def pKabiraOutrider : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Kabira Outrider",
    "{3}{W}",
    "Creature — Human Warrior",
    "3/3",
    "When this creature enters, target creature gets +1/+1 until end of turn for each creature in your party. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)"
  ])

/-- Official Gatherer *Ravager's Mace* (ZNR). -/
private def pRavagersMace : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Ravager's Mace",
    "{1}{B}{R}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +1/+0 for each creature in your party and has menace. (Your party consists of up to one each of Cleric, Rogue, Warrior, and Wizard.)",
    "Equip {2}{B}{R}"
  ])

/-- Official Gatherer *Stick Together* (CLB — CR 700.8d). -/
private def pStickTogether : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Stick Together",
    "{3}{W}{W}",
    "Sorcery",
    "Each player chooses a party from among creatures they control, then sacrifices the rest. (To choose a party, choose up to one each of Cleric, Rogue, Warrior, and Wizard.)"
  ])

-- Synthetic role & grammatical fixtures

private def pCleric : CardDef :=
  parseOracleCard! "Test Cleric\n{W}\nCreature — Human Cleric\n1/2"

private def pRogue : CardDef :=
  parseOracleCard! "Test Rogue\n{B}\nCreature — Elf Rogue\n2/1"

private def pWarrior : CardDef :=
  parseOracleCard! "Test Warrior\n{R}\nCreature — Goblin Warrior\n2/2"

private def pWizard : CardDef :=
  parseOracleCard! "Test Wizard\n{U}\nCreature — Merfolk Wizard\n1/3"

private def pBear : CardDef :=
  parseOracleCard! "Test Bear\n{1}{G}\nCreature — Bear\n2/2"

private def pClericWizard : CardDef :=
  parseOracleCard! "Test Cleric Wizard\n{W}{U}\nCreature — Human Cleric Wizard\n2/2"

private def pClericRogue : CardDef :=
  parseOracleCard! "Test Cleric Rogue\n{W}{B}\nCreature — Human Cleric Rogue\n2/2"

private def pRogueWarrior : CardDef :=
  parseOracleCard! "Test Rogue Warrior\n{B}{R}\nCreature — Human Rogue Warrior\n2/2"

private def pRogueWizard : CardDef :=
  parseOracleCard! "Test Rogue Wizard\n{U}{B}\nCreature — Human Rogue Wizard\n2/2"

private def pWarriorWizard : CardDef :=
  parseOracleCard! "Test Warrior Wizard\n{U}{R}\nCreature — Human Warrior Wizard\n2/2"

private def pChangeling : CardDef :=
  parseOracleCard! "Test Changeling\n{1}{U}\nCreature — Shapeshifter\n1/1\nChangeling"

private def pKindredCleric : CardDef :=
  parseOracleCard! "Test Kindred Cleric\n{1}{W}\nKindred Enchantment — Cleric"

private def pVehicleCleric : CardDef :=
  parseOracleCard! "Test Vehicle Cleric\n{2}\nArtifact — Vehicle Cleric\n3/3\nCrew 1"

private def pHexproofCleric : CardDef :=
  parseOracleCard! "Test Hexproof Cleric\n{1}{W}\nCreature — Human Cleric\n2/2\nHexproof"

private def pShroudRogue : CardDef :=
  parseOracleCard! "Test Shroud Rogue\n{1}{U}\nCreature — Human Rogue\n2/2\nShroud"

private def pProtWhiteWarrior : CardDef :=
  parseOracleCard! "Test Prot White Warrior\n{1}{B}\nCreature — Human Warrior\n2/2\nProtection from white"

private def pIndestructibleBear : CardDef :=
  parseOracleCard! "Test Indestructible Bear\n{2}{G}\nCreature — Bear\n2/2\nIndestructible"

private def pCantSacBear : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Unsacrificable Bear",
    "{2}{G}",
    "Creature — Bear",
    "2/2",
    "This creature can't be sacrificed."
  ])

private def pDeathWatcher : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Death Watcher",
    "{1}{B}",
    "Enchantment",
    "Whenever one or more creatures die, you gain 1 life."
  ])

private def pPerDeathWatcher : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Per Death Watcher",
    "{1}{B}",
    "Enchantment",
    "Whenever a creature dies, you gain 1 life."
  ])

private def pMaskwoodNexus : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test All Creature Types",
    "{4}",
    "Artifact",
    "Creatures you control are every creature type."
  ])

private def pChosenTypeGrant : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Chosen Type Grant",
    "{2}{U}",
    "Enchantment",
    "As this enchantment enters, choose a creature type.",
    "Creatures you control are the chosen type in addition to their other types."
  ])

private def pLoseCreatureTypes : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Lose Creature Types",
    "{1}{U}",
    "Sorcery",
    "Target creature loses all creature types until end of turn."
  ])

private def pClone : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Clone",
    "{3}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ])

private def pRestInPeace : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Rest in Peace",
    "{1}{W}",
    "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ])

private def pShuffleBear : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Shuffle Bear",
    "{2}{G}",
    "Creature — Bear",
    "2/2",
    "If Test Shuffle Bear would be put into a graveyard from anywhere, shuffle it into its owner's library instead."
  ])

private def pIfNotFullParty : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Negated Condition",
    "{U}",
    "Sorcery",
    "If you don't have a full party, draw a card."
  ])

private def pIfOppFullParty : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Opponent Condition",
    "{U}",
    "Sorcery",
    "If an opponent has a full party, draw a card."
  ])

private def pIfAnyPlayerFullParty : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Any Player Condition",
    "{U}",
    "Sorcery",
    "If a player has a full party, draw a card."
  ])

private def pIfNoPlayerFullParty : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party No Player Condition",
    "{U}",
    "Sorcery",
    "If no player has a full party, draw a card."
  ])

private def pIfNoOppFullParty : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party No Opponent Condition",
    "{U}",
    "Sorcery",
    "If no opponent has a full party, draw a card."
  ])

private def pPartySizeThresholdSpell : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Size Threshold",
    "{U}",
    "Sorcery",
    "If there are two or more creatures in your party, draw a card."
  ])

private def pEachPlayerFullParty : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Filter Draw",
    "{1}{U}",
    "Sorcery",
    "Each player who has a full party draws a card."
  ])

private def pEachOppNotFullParty : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Filter Negated Loss",
    "{1}{B}",
    "Sorcery",
    "Each opponent who doesn't have a full party loses 2 life."
  ])

private def pForEachPartyPrefix : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Prefix Gain",
    "{W}",
    "Sorcery",
    "For each creature in your party, you gain 2 life."
  ])

private def pTargetPlayerPartyLoss : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Target Player Metric",
    "{1}{B}",
    "Sorcery",
    "Target player loses X life, where X is the number of creatures in that player's party."
  ])

private def pFullPartyActivation : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Activator",
    "{1}{W}",
    "Artifact",
    "{1}: Draw a card. Activate only if you have a full party."
  ])

private def pLayer4FullPartyStatic : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Layer4 Angel Anthem",
    "{2}{W}",
    "Enchantment",
    "As long as you have a full party, creatures you control are Angels in addition to their other types."
  ])

private def pLayer4PartySizeStatic : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Layer4 Size Animator",
    "{2}{U}",
    "Enchantment",
    "As long as there are two or more creatures in your party, artifacts you control are creatures in addition to their other types and have base power and toughness 2/2."
  ])

private def pLayer4FullPartyLoseTypes : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Layer4 Full Lose Types",
    "{2}{U}",
    "Enchantment",
    "As long as you have a full party, creatures you control lose all creature types."
  ])

private def pLayer4PartySizeLoseTypes : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Layer4 Size Lose Types",
    "{2}{U}",
    "Enchantment",
    "As long as there are two or more creatures in your party, creatures you control lose all creature types."
  ])

private def pLayer4NotFullPartyElves : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Party Layer4 Not Full Elves",
    "{2}{G}",
    "Enchantment",
    "As long as you don't have a full party, creatures you control are Elves in addition to their other types."
  ])

private def pKindredArtifactWarrior : CardDef :=
  parseOracleCard! "Test Kindred Artifact Warrior\n{2}\nKindred Artifact — Warrior"

private def pKindredArtifactWizard : CardDef :=
  parseOracleCard! "Test Kindred Artifact Wizard\n{2}\nKindred Artifact — Wizard"

private def pNoncreatureSpell : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Test Noncreature Draw",
    "{U}",
    "Instant",
    "Draw a card."
  ])

private def pStickTogetherYou : CardDef :=
  parseOracleCard! (String.intercalate "\n" [
    "Personal Stick Together",
    "{1}{W}",
    "Sorcery",
    "Choose a party from among creatures you control, then sacrifice the rest."
  ])

-- 1a. Canonical `ToOracle` structural round-trips across all 14 official Gatherer
--     paper CR 700.8 fixtures + 14 synthetic fixtures (every card has zero
--     modellingError and round-trips identically to `CardDef`!).
#guard partyRoundtripOk pArchpriestOfIona
#guard partyRoundtripOk pSpoilsOfAdventure
#guard partyRoundtripOk pDeadlyAlliance
#guard partyRoundtripOk pConcertedDefense
#guard partyRoundtripOk pSquadCommander
#guard partyRoundtripOk pStoneworkPackbeast
#guard partyRoundtripOk pSubtypelessPartyCda
#guard partyRoundtripOk pArdentElectromancer
#guard partyRoundtripOk pMalakirBloodPriest
#guard partyRoundtripOk pCascadeSeer
#guard partyRoundtripOk pThunderingSparkmage
#guard partyRoundtripOk pStrengthOfSolidarity
#guard partyRoundtripOk pKabiraOutrider
#guard partyRoundtripOk pRavagersMace
#guard partyRoundtripOk pStickTogether
#guard partyRoundtripOk pIfNotFullParty
#guard partyRoundtripOk pIfOppFullParty
#guard partyRoundtripOk pIfAnyPlayerFullParty
#guard partyRoundtripOk pIfNoPlayerFullParty
#guard partyRoundtripOk pIfNoOppFullParty
#guard partyRoundtripOk pPartySizeThresholdSpell
#guard partyRoundtripOk pEachPlayerFullParty
#guard partyRoundtripOk pEachOppNotFullParty
#guard partyRoundtripOk pForEachPartyPrefix
#guard partyRoundtripOk pTargetPlayerPartyLoss
#guard partyRoundtripOk pFullPartyActivation
#guard partyRoundtripOk pLayer4FullPartyStatic
#guard partyRoundtripOk pLayer4PartySizeStatic
#guard partyRoundtripOk pStickTogetherYou

-- 1b. Reminder-text-free parity for official paper fixtures
#guard
  let noRem := parseOracleCard! (String.intercalate "\n" [
    "Stick Together",
    "{3}{W}{W}",
    "Sorcery",
    "Each player chooses a party from among creatures they control, then sacrifices the rest."
  ])
  noRem == pStickTogether

#guard
  let noRem := parseOracleCard! (String.intercalate "\n" [
    "Archpriest of Iona",
    "{W}",
    "Creature — Human Cleric",
    "*/2",
    "Archpriest of Iona's power is equal to the number of creatures in your party.",
    "At the beginning of combat on your turn, if you have a full party, target creature gets +1/+1 and gains flying until end of turn."
  ])
  noRem == pArchpriestOfIona

-- 1c. Exact AST verification for key CR 700.8 constructs
#guard
  pStickTogether.spellEffect ==
    some { body := .player (.choosePartyThenSacrificeRest .eachPlayer) }

#guard
  pStickTogetherYou.spellEffect ==
    some { body := .player (.choosePartyThenSacrificeRest .you) }

#guard
  pStoneworkPackbeast.staticAbilities.any fun
    | .characteristicDefining (.setTypes tm) =>
      tm.mode == .add && tm.subtypes == #[.cleric, .rogue, .warrior, .wizard]
    | _ => false

-- 1d. Layer-3 `HasTextChange` checks:
--     "party" terms are unaffected by creature-type text changes, while the
--     explicit creature types in *Stonework Packbeast*'s CDA ARE changed.
#guard
  let tcs : Array TextChange := #[.replaceCreatureType .cleric .goblin]
  HasTextChange.applyTextChanges tcs PlayerPred.hasFullParty == .hasFullParty &&
  HasTextChange.applyTextChanges tcs (ValueExpr.playerMetric .partySize .you) ==
    .playerMetric .partySize .you &&
  HasTextChange.applyTextChanges tcs (Condition.playerPred .you .hasFullParty) ==
    .playerPred .you .hasFullParty &&
  HasTextChange.applyTextChanges tcs (PlayerOp.choosePartyThenSacrificeRest .eachPlayer) ==
    .choosePartyThenSacrificeRest .eachPlayer &&
  let packCda := HasTextChange.applyTextChanges tcs pStoneworkPackbeast.staticAbilities
  packCda.any fun
    | .characteristicDefining (.setTypes tm) =>
      tm.subtypes == #[.goblin, .rogue, .warrior, .wizard]
    | _ => false

-- 1e. Negative parse guards: malformed party phrasing must fail closed
#guard !(parseOracleCard "Bad Party 1\n{U}\nSorcery\nIf you have a half party, draw a card.").isOk
#guard !(parseOracleCard "Bad Party 2\n{U}\nSorcery\nDraw a card for each creature in your partys.").isOk

/-! ### 2. Core CR 700.8a–c Evaluation & Optimal Bipartite Matching -/

#guard
  -- 2a. Sizes 0..4 and duplicate single-role creatures
  let g0 := partyMain
  let s0 := g0.partySize ⟨0⟩ == 0 && !g0.hasFullParty ⟨0⟩
  let (g1, _) := partyAddPerm g0 pCleric ⟨0⟩ ⟨0⟩
  let s1 := g1.partySize ⟨0⟩ == 1 && !g1.hasFullParty ⟨0⟩
  let (g1b, _) := partyAddPerm g1 pCleric ⟨0⟩ ⟨0⟩
  let s1Dup := g1b.partySize ⟨0⟩ == 1 && !g1b.hasFullParty ⟨0⟩
  let (g2, _) := partyAddPerm g1b pRogue ⟨0⟩ ⟨0⟩
  let s2 := g2.partySize ⟨0⟩ == 2 && !g2.hasFullParty ⟨0⟩
  let (g3, _) := partyAddPerm g2 pWarrior ⟨0⟩ ⟨0⟩
  let s3 := g3.partySize ⟨0⟩ == 3 && !g3.hasFullParty ⟨0⟩
  let (g4, _) := partyAddPerm g3 pWizard ⟨0⟩ ⟨0⟩
  let s4 := g4.partySize ⟨0⟩ == 4 && g4.hasFullParty ⟨0⟩
  -- 2b. CR 700.8b multi-type optimal assignment:
  --     - single Cleric Wizard -> 1
  --     - single Changeling -> 1
  --     - single Stonework Packbeast -> 1
  let (gCw, _) := partyAddPerm g0 pClericWizard ⟨0⟩ ⟨0⟩
  let (gCh1, _) := partyAddPerm g0 pChangeling ⟨0⟩ ⟨0⟩
  let (gPb1, _) := partyAddPerm g0 pStoneworkPackbeast ⟨0⟩ ⟨0⟩
  let singleCapOk :=
    gCw.partySize ⟨0⟩ == 1 &&
    gCh1.partySize ⟨0⟩ == 1 &&
    gPb1.partySize ⟨0⟩ == 1
  --     - Cleric + Cleric Wizard -> 2 (even regardless of insertion order!)
  let (gPairA, _) := partyAddPerm gCw pCleric ⟨0⟩ ⟨0⟩
  let (gPairB0, _) := partyAddPerm g0 pCleric ⟨0⟩ ⟨0⟩
  let (gPairB, _) := partyAddPerm gPairB0 pClericWizard ⟨0⟩ ⟨0⟩
  let pairOptOk := gPairA.partySize ⟨0⟩ == 2 && gPairB.partySize ⟨0⟩ == 2
  --     - 3-creature Hall matching: {Cleric Wizard, Rogue Wizard, Cleric Rogue} -> 3
  let (gH1, _) := partyAddPerm g0 pClericWizard ⟨0⟩ ⟨0⟩
  let (gH2, _) := partyAddPerm gH1 pRogueWizard ⟨0⟩ ⟨0⟩
  let (gH3, _) := partyAddPerm gH2 pClericRogue ⟨0⟩ ⟨0⟩
  let hall3Ok := gH3.partySize ⟨0⟩ == 3 && !gH3.hasFullParty ⟨0⟩
  --     - 4-creature augmenting-path chain: Cleric + Cleric Rogue + Rogue Warrior + Warrior Wizard -> 4!
  let (gChA, _) := partyAddPerm g0 pCleric ⟨0⟩ ⟨0⟩
  let (gChB, _) := partyAddPerm gChA pClericRogue ⟨0⟩ ⟨0⟩
  let (gChC, _) := partyAddPerm gChB pRogueWarrior ⟨0⟩ ⟨0⟩
  let (gChD, _) := partyAddPerm gChC pWarriorWizard ⟨0⟩ ⟨0⟩
  let chain4Ok := gChD.partySize ⟨0⟩ == 4 && gChD.hasFullParty ⟨0⟩
  --     - 3, 4, 5 Changelings -> 3, 4, 4 (never exceeds 4!)
  let (gC2, _) := partyAddPerm gCh1 pChangeling ⟨0⟩ ⟨0⟩
  let (gC3, _) := partyAddPerm gC2 pChangeling ⟨0⟩ ⟨0⟩
  let (gC4, _) := partyAddPerm gC3 pChangeling ⟨0⟩ ⟨0⟩
  let (gC5, _) := partyAddPerm gC4 pChangeling ⟨0⟩ ⟨0⟩
  let changelingsOk :=
    gC3.partySize ⟨0⟩ == 3 && !gC3.hasFullParty ⟨0⟩ &&
    gC4.partySize ⟨0⟩ == 4 && gC4.hasFullParty ⟨0⟩ &&
    gC5.partySize ⟨0⟩ == 4 && gC5.hasFullParty ⟨0⟩
  -- 2c. Exclusions: noncreature Kindred Cleric, uncrewed vs crewed Vehicle Cleric,
  --     opponent creatures, off-battlefield zones, phased-out, face-down, stolen creature
  let (gKin, _) := partyAddPerm g0 pKindredCleric ⟨0⟩ ⟨0⟩
  let kindredZero := gKin.partySize ⟨0⟩ == 0
  let (gVeh0, vehId) := partyAddPerm g0 pVehicleCleric ⟨0⟩ ⟨0⟩
  let (gVeh0, bearCrew) := partyAddPerm gVeh0 pBear ⟨0⟩ ⟨0⟩
  let vehUncrewedZero := gVeh0.partySize ⟨0⟩ == 0
  let gVehCrewed :=
    let gA := mustApply gVeh0 ⟨0⟩ (.activate vehId 0)
    let gB := mustApply gA ⟨0⟩ (.choosePermanents #[bearCrew])
    partyPassAll gB
  let vehCrewedOne := gVehCrewed.partySize ⟨0⟩ == 1
  -- Opponent's full party doesn't count for P0
  let (gOpp1, _) := partyAddPerm g0 pCleric ⟨1⟩ ⟨1⟩
  let (gOpp2, _) := partyAddPerm gOpp1 pRogue ⟨1⟩ ⟨1⟩
  let (gOpp3, _) := partyAddPerm gOpp2 pWarrior ⟨1⟩ ⟨1⟩
  let (gOpp4, _) := partyAddPerm gOpp3 pWizard ⟨1⟩ ⟨1⟩
  let oppIsolationOk :=
    gOpp4.partySize ⟨0⟩ == 0 && !gOpp4.hasFullParty ⟨0⟩ &&
    gOpp4.partySize ⟨1⟩ == 4 && gOpp4.hasFullParty ⟨1⟩
  -- Off-battlefield cards (hand, graveyard, exile) do not count
  let gOff0 := addToHand g0 pCleric ⟨0⟩
  let (gOff1, _) := gOff0.allocObject pRogue ⟨0⟩ (.graveyard ⟨0⟩) none
  let (gOff2, _) := gOff1.allocObject pWarrior ⟨0⟩ .exile none
  let offBfZero := gOff2.partySize ⟨0⟩ == 0
  -- Phased-out Cleric (CR 702.26b) does not count
  let (gPh, _) := partyAddPerm g0 pCleric ⟨0⟩ ⟨0⟩ (phasedOut := true)
  let phasedOutZero := gPh.partySize ⟨0⟩ == 0
  -- Face-down 2/2 Cleric (CR 708.2a) does not count
  let (gFd, _) := partyAddPerm g0 pCleric ⟨0⟩ ⟨0⟩ (faceDown := true) (manifested := true)
  let faceDownZero := gFd.partySize ⟨0⟩ == 0
  -- Stolen opponent Wizard counts for controller (P0), not owner (P1)
  let (gStolen, _) := partyAddPerm g0 pWizard ⟨1⟩ ⟨0⟩
  let stolenOk := gStolen.partySize ⟨0⟩ == 1 && gStolen.partySize ⟨1⟩ == 0
  s0 && s1 && s1Dup && s2 && s3 && s4 &&
  singleCapOk && pairOptOk && hall3Ok && chain4Ok && changelingsOk &&
  kindredZero && vehUncrewedZero && vehCrewedOne &&
  oppIsolationOk && offBfZero && phasedOutZero && faceDownZero && stolenOk

/-! ### 3. Layers 1a/3/4/6/7 & Live Paper Party Card Execution -/

#guard
  -- 3a. Stonework Packbeast & subtype-less CDA creature work in ALL zones (Gatherer 2020-09-25 ruling!)
  let g0 := partyMain
  let (gZ1, pbHand) := g0.allocObject pStoneworkPackbeast ⟨0⟩ (.hand ⟨0⟩) none
  let (gZ2, autoHand) := gZ1.allocObject pSubtypelessPartyCda ⟨0⟩ (.hand ⟨0⟩) none
  let (gZ3, autoBf) := partyAddPerm gZ2 pSubtypelessPartyCda ⟨0⟩ ⟨0⟩
  let cdaAllZonesOk :=
    gZ3.hasSubtype (gZ3.object! pbHand.id) .cleric &&
    gZ3.hasSubtype (gZ3.object! pbHand.id) .wizard &&
    gZ3.hasSubtype (gZ3.object! autoHand.id) .rogue &&
    gZ3.hasSubtype (gZ3.object! autoHand.id) .warrior &&
    gZ3.hasSubtype (gZ3.object! autoBf) .cleric &&
    gZ3.hasSubtype (gZ3.object! autoBf) .rogue &&
    gZ3.hasSubtype (gZ3.object! autoBf) .warrior &&
    gZ3.hasSubtype (gZ3.object! autoBf) .wizard &&
    gZ3.partySize ⟨0⟩ == 1
  -- 3b. Layer-1a Clone copying a Wizard contributes to party
  let gCl0 := partyEveryColor g0 ⟨0⟩ 6
  let (gCl0, wizId) := partyAddPerm gCl0 pWizard ⟨1⟩ ⟨1⟩
  let gCl0 := addToHand gCl0 pClone ⟨0⟩
  let gCl1 := mustApply gCl0 ⟨0⟩ (.cast (handCardNamed gCl0 ⟨0⟩ "Test Clone").id)
  let gCl2 := partyPayIfNeeded gCl1 ⟨0⟩
  let gCl3 := partyPassAll gCl2
  let gCl4 := mustApply gCl3 ⟨0⟩ (.choosePermanents #[wizId])
  let cloneOk := gCl4.partySize ⟨0⟩ == 1
  -- 3c. Layer-3 text change (`Cleric → Goblin`) on a Cleric drops full party 4 -> 3!
  let gL3 := partyEveryColor g0 ⟨0⟩ 6
  let (gL3, clId) := partyAddPerm gL3 pCleric ⟨0⟩ ⟨0⟩
  let (gL3, _) := partyAddPerm gL3 pRogue ⟨0⟩ ⟨0⟩
  let (gL3, _) := partyAddPerm gL3 pWarrior ⟨0⟩ ⟨0⟩
  let (gL3, _) := partyAddPerm gL3 pWizard ⟨0⟩ ⟨0⟩
  let l3Pre := gL3.partySize ⟨0⟩ == 4 && gL3.hasFullParty ⟨0⟩
  let gL3After := gL3.createEffect
    (.layered (.objects #[clId]) (.text (.replaceCreatureType .cleric .goblin)) .untilEndOfTurn)
  let l3Post := gL3After.partySize ⟨0⟩ == 3 && !gL3After.hasFullParty ⟨0⟩
  -- 3d. Layer-4 "all creature types" elevates 4 Bears to full party; "loses all creature types" removes Cleric
  let (gMx, _) := partyAddPerm g0 pBear ⟨0⟩ ⟨0⟩
  let (gMx, _) := partyAddPerm gMx pBear ⟨0⟩ ⟨0⟩
  let (gMx, _) := partyAddPerm gMx pBear ⟨0⟩ ⟨0⟩
  let (gMx, _) := partyAddPerm gMx pBear ⟨0⟩ ⟨0⟩
  let mxPre := gMx.partySize ⟨0⟩ == 0
  let (gMxOn, _) := partyAddPerm gMx pMaskwoodNexus ⟨0⟩ ⟨0⟩
  let mxPost := gMxOn.partySize ⟨0⟩ == 4 && gMxOn.hasFullParty ⟨0⟩
  let gLose0 := partyEveryColor gL3 ⟨0⟩ 6
  let gLose0 := addToHand gLose0 pLoseCreatureTypes ⟨0⟩
  let gLose1 := partyCastOneTarget gLose0 ⟨0⟩ "Test Lose Creature Types" (.permanent clId)
  let loseTypesOk := gLose1.partySize ⟨0⟩ == 3 && !gLose1.hasFullParty ⟨0⟩
  -- 3e. Layer-4 static abilities gated by `hasFullParty` and `partySize >= 2`
  let (gL4, _) := partyAddPerm g0 pLayer4FullPartyStatic ⟨0⟩ ⟨0⟩
  let (gL4, _) := partyAddPerm gL4 pLayer4PartySizeStatic ⟨0⟩ ⟨0⟩
  let (gL4, artId) := partyAddPerm gL4 pFullPartyActivation ⟨0⟩ ⟨0⟩
  let (gL4, c1) := partyAddPerm gL4 pCleric ⟨0⟩ ⟨0⟩
  let l4At1 := !gL4.isCreature (gL4.object! artId) && !gL4.hasSubtype (gL4.object! c1) .angel
  let (gL4, _) := partyAddPerm gL4 pRogue ⟨0⟩ ⟨0⟩
  let l4At2 := gL4.isCreature (gL4.object! artId) && gL4.power (gL4.object! artId) == 2 &&
               !gL4.hasSubtype (gL4.object! c1) .angel
  let (gL4, _) := partyAddPerm gL4 pWarrior ⟨0⟩ ⟨0⟩
  let (gL4, _) := partyAddPerm gL4 pWizard ⟨0⟩ ⟨0⟩
  let l4At4 := gL4.isCreature (gL4.object! artId) && gL4.hasSubtype (gL4.object! c1) .angel
  cdaAllZonesOk && cloneOk && l3Pre && l3Post && mxPre && mxPost && loseTypesOk &&
  l4At1 && l4At2 && l4At4

#guard
  -- 3e-bis. Layer-4 `partySizeL4` & party-gated Layer-4 statics with peer battlefield Layer-4 grants:
  --   (a) 4 Bears + Maskwood Nexus + full-party Angel anthem + 2+-party artifact animator (both timestamp orders!)
  let g0 := partyMain
  let (gM, b1) := partyAddPerm g0 pBear ⟨0⟩ ⟨0⟩
  let (gM, _) := partyAddPerm gM pBear ⟨0⟩ ⟨0⟩
  let (gM, _) := partyAddPerm gM pBear ⟨0⟩ ⟨0⟩
  let (gM, _) := partyAddPerm gM pBear ⟨0⟩ ⟨0⟩
  let (gM1, mxId1) := partyAddPerm gM pMaskwoodNexus ⟨0⟩ ⟨0⟩
  let (gM1, _) := partyAddPerm gM1 pLayer4FullPartyStatic ⟨0⟩ ⟨0⟩
  let (gM1, _) := partyAddPerm gM1 pLayer4PartySizeStatic ⟨0⟩ ⟨0⟩
  let maskwoodL4Ok :=
    gM1.partySize ⟨0⟩ == 4 && gM1.hasFullParty ⟨0⟩ && gM1.partySizeL4 ⟨0⟩ == 4 &&
    gM1.isCreature (gM1.object! mxId1) && gM1.power (gM1.object! mxId1) == 2 &&
    gM1.hasSubtype (gM1.object! mxId1) .angel &&
    gM1.hasSubtype (gM1.object! b1) .angel
  -- Reversed timestamp order: party statics enter BEFORE Maskwood Nexus (CR 613.8 dependency)
  let (gM2, _) := partyAddPerm gM pLayer4FullPartyStatic ⟨0⟩ ⟨0⟩
  let (gM2, _) := partyAddPerm gM2 pLayer4PartySizeStatic ⟨0⟩ ⟨0⟩
  let (gM2, mxId2) := partyAddPerm gM2 pMaskwoodNexus ⟨0⟩ ⟨0⟩
  let maskwoodRevTsOk :=
    gM2.partySize ⟨0⟩ == 4 && gM2.partySizeL4 ⟨0⟩ == 4 &&
    gM2.isCreature (gM2.object! mxId2) &&
    gM2.hasSubtype (gM2.object! mxId2) .angel &&
    gM2.hasSubtype (gM2.object! b1) .angel
  --   (b) Chained CR 613.8 party-gated Layer-4 dependency boards:
  --       (b1) Printed Cleric + Rogue + 2 plain Artifacts + partySize>=2 artifact animator +
  --            Maskwood + full-party Angel anthem: Maskwood depends on animator (animator adds
  --            objects to Maskwood's creature scope), so animator applies first -> Maskwood makes
  --            all animated artifacts every creature type -> party 4 -> full-party Angel anthem ON!
  let (gCh1, chCl) := partyAddPerm g0 pCleric ⟨0⟩ ⟨0⟩
  let (gCh1, _) := partyAddPerm gCh1 pRogue ⟨0⟩ ⟨0⟩
  let (gCh1, _) := partyAddPerm gCh1 pMaskwoodNexus ⟨0⟩ ⟨0⟩
  let (gCh1, chArt) := partyAddPerm gCh1 pFullPartyActivation ⟨0⟩ ⟨0⟩
  let (gCh1, _) := partyAddPerm gCh1 pFullPartyActivation ⟨0⟩ ⟨0⟩
  let (gCh1, _) := partyAddPerm gCh1 pLayer4PartySizeStatic ⟨0⟩ ⟨0⟩
  let (gCh1, _) := partyAddPerm gCh1 pLayer4FullPartyStatic ⟨0⟩ ⟨0⟩
  let chainedDepOk :=
    gCh1.partySize ⟨0⟩ == 4 && gCh1.partySizeL4 ⟨0⟩ == 4 &&
    gCh1.isCreature (gCh1.object! chArt) &&
    gCh1.hasSubtype (gCh1.object! chArt) .angel &&
    gCh1.hasSubtype (gCh1.object! chCl) .angel
  --       (b2) 2 Bears + Maskwood + Kindred Artifact Warrior & Wizard + animator + Angel anthem:
  --            Maskwood applies first (2 Bears -> party 2) -> animator animates Kindred Warrior &
  --            Wizard (party 4) -> full-party Angel anthem ON!
  let (gCh2, chB1) := partyAddPerm g0 pBear ⟨0⟩ ⟨0⟩
  let (gCh2, _) := partyAddPerm gCh2 pBear ⟨0⟩ ⟨0⟩
  let (gCh2, _) := partyAddPerm gCh2 pMaskwoodNexus ⟨0⟩ ⟨0⟩
  let (gCh2, chKw) := partyAddPerm gCh2 pKindredArtifactWarrior ⟨0⟩ ⟨0⟩
  let (gCh2, _) := partyAddPerm gCh2 pKindredArtifactWizard ⟨0⟩ ⟨0⟩
  let (gCh2, _) := partyAddPerm gCh2 pLayer4PartySizeStatic ⟨0⟩ ⟨0⟩
  let (gCh2, _) := partyAddPerm gCh2 pLayer4FullPartyStatic ⟨0⟩ ⟨0⟩
  let chainedKindredOk :=
    gCh2.partySize ⟨0⟩ == 4 && gCh2.partySizeL4 ⟨0⟩ == 4 &&
    gCh2.isCreature (gCh2.object! chKw) &&
    gCh2.hasSubtype (gCh2.object! chKw) .angel &&
    gCh2.hasSubtype (gCh2.object! chB1) .angel
  --       (b3) 2 Bears + Maskwood + 2 plain Artifacts + animator + Angel anthem:
  --            CR 613.7/613.8 single-pass: Maskwood applies first (party 0 -> 2), then animator
  --            animates the artifacts AFTER Maskwood already applied, so party stays 2 and
  --            `partySize == partySizeL4 == 2` with Angel anthem OFF!
  let (gCh3, _) := partyAddPerm g0 pBear ⟨0⟩ ⟨0⟩
  let (gCh3, _) := partyAddPerm gCh3 pBear ⟨0⟩ ⟨0⟩
  let (gCh3, _) := partyAddPerm gCh3 pMaskwoodNexus ⟨0⟩ ⟨0⟩
  let (gCh3, chArt3) := partyAddPerm gCh3 pFullPartyActivation ⟨0⟩ ⟨0⟩
  let (gCh3, _) := partyAddPerm gCh3 pFullPartyActivation ⟨0⟩ ⟨0⟩
  let (gCh3, _) := partyAddPerm gCh3 pLayer4PartySizeStatic ⟨0⟩ ⟨0⟩
  let (gCh3, _) := partyAddPerm gCh3 pLayer4FullPartyStatic ⟨0⟩ ⟨0⟩
  let singlePassPlainArtOk :=
    gCh3.partySize ⟨0⟩ == 2 && gCh3.partySizeL4 ⟨0⟩ == 2 &&
    gCh3.isCreature (gCh3.object! chArt3) &&
    !gCh3.hasSubtype (gCh3.object! chArt3) .angel
  --   (b4) Self-negating / oscillating party-gated Layer-4 statics (CR 613.8 single-pass: each
  --        effect applies at most once in dependency order, so `partySize == partySizeL4` always!):
  --        (i) Printed Cleric+Rogue+Warrior+Wizard + full-party lose-types + full-party Angel anthem
  --            (both timestamp orders!): lose-types applies first (party 4 -> 0), Angel anthem stays OFF!
  let (gOsc0, oCl) := partyAddPerm g0 pCleric ⟨0⟩ ⟨0⟩
  let (gOsc0, _) := partyAddPerm gOsc0 pRogue ⟨0⟩ ⟨0⟩
  let (gOsc0, _) := partyAddPerm gOsc0 pWarrior ⟨0⟩ ⟨0⟩
  let (gOsc0, _) := partyAddPerm gOsc0 pWizard ⟨0⟩ ⟨0⟩
  let (gOsc1, _) := partyAddPerm gOsc0 pLayer4FullPartyLoseTypes ⟨0⟩ ⟨0⟩
  let (gOsc1, _) := partyAddPerm gOsc1 pLayer4FullPartyStatic ⟨0⟩ ⟨0⟩
  let oscBothA :=
    gOsc1.partySize ⟨0⟩ == 0 && !gOsc1.hasFullParty ⟨0⟩ && gOsc1.partySizeL4 ⟨0⟩ == 0 &&
    !gOsc1.hasSubtype (gOsc1.object! oCl) .cleric && !gOsc1.hasSubtype (gOsc1.object! oCl) .angel
  -- Reversed timestamp: Angel anthem placed BEFORE lose-types; CR 613.8 dependency still applies lose-types first!
  let (gOsc2, _) := partyAddPerm gOsc0 pLayer4FullPartyStatic ⟨0⟩ ⟨0⟩
  let (gOsc2, _) := partyAddPerm gOsc2 pLayer4FullPartyLoseTypes ⟨0⟩ ⟨0⟩
  let oscBothB :=
    gOsc2.partySize ⟨0⟩ == 0 && !gOsc2.hasFullParty ⟨0⟩ && gOsc2.partySizeL4 ⟨0⟩ == 0 &&
    !gOsc2.hasSubtype (gOsc2.object! oCl) .cleric && !gOsc2.hasSubtype (gOsc2.object! oCl) .angel
  --        (ii) Lose-types alone (both full-party and partySize>=2) -> partySize == partySizeL4 == 0
  let (gOscSolo1, _) := partyAddPerm gOsc0 pLayer4FullPartyLoseTypes ⟨0⟩ ⟨0⟩
  let (gOscSolo2, _) := partyAddPerm gOsc0 pLayer4PartySizeLoseTypes ⟨0⟩ ⟨0⟩
  let oscSoloOk :=
    gOscSolo1.partySize ⟨0⟩ == 0 && gOscSolo1.partySizeL4 ⟨0⟩ == 0 &&
    gOscSolo2.partySize ⟨0⟩ == 0 && gOscSolo2.partySizeL4 ⟨0⟩ == 0
  --        (iii) 4 Bears + Maskwood + full-party lose-types -> Maskwood (0 -> 4) then lose-types (4 -> 0)
  let (gOscMx, oB1) := partyAddPerm gM pMaskwoodNexus ⟨0⟩ ⟨0⟩
  let (gOscMx, _) := partyAddPerm gOscMx pLayer4FullPartyLoseTypes ⟨0⟩ ⟨0⟩
  let oscMaskwoodOk :=
    gOscMx.partySize ⟨0⟩ == 0 && !gOscMx.hasFullParty ⟨0⟩ && gOscMx.partySizeL4 ⟨0⟩ == 0 &&
    !gOscMx.hasSubtype (gOscMx.object! oB1) .cleric
  --        (iv) Negated full-party static placed BEFORE Maskwood on 4 Bears -> CR 613.8 applies
  --             Maskwood first (0 -> 4), turning negated static OFF!
  let (gNegDep, _) := partyAddPerm gM pLayer4NotFullPartyElves ⟨0⟩ ⟨0⟩
  let (gNegDep, _) := partyAddPerm gNegDep pMaskwoodNexus ⟨0⟩ ⟨0⟩
  let negDepOk :=
    gNegDep.partySize ⟨0⟩ == 4 && gNegDep.partySizeL4 ⟨0⟩ == 4 &&
    gNegDep.hasSubtype (gNegDep.object! b1) .cleric
  let chainedL4Ok :=
    chainedDepOk && chainedKindredOk && singlePassPlainArtOk &&
    oscBothA && oscBothB && oscSoloOk && oscMaskwoodOk && negDepOk &&
    partyRoundtripOk pLayer4FullPartyLoseTypes &&
    partyRoundtripOk pLayer4PartySizeLoseTypes &&
    partyRoundtripOk pLayer4NotFullPartyElves
  --   (c) Leyline-style chosen creature type (Wizard) completes party for Layer-4 anthem
  let (gLey, _) := partyAddPerm g0 pCleric ⟨0⟩ ⟨0⟩
  let (gLey, _) := partyAddPerm gLey pRogue ⟨0⟩ ⟨0⟩
  let (gLey, _) := partyAddPerm gLey pWarrior ⟨0⟩ ⟨0⟩
  let (gLey, leyBear) := partyAddPerm gLey pBear ⟨0⟩ ⟨0⟩
  let (gLey, _) := partyAddPerm gLey pLayer4FullPartyStatic ⟨0⟩ ⟨0⟩
  let leyPre := gLey.partySize ⟨0⟩ == 3 && gLey.partySizeL4 ⟨0⟩ == 3 &&
                !gLey.hasSubtype (gLey.object! leyBear) .angel
  let (gLeyOn, _) := gLey.allocObject pChosenTypeGrant ⟨0⟩ .battlefield (some ⟨0⟩)
    (status := { chosenCreatureType := some .wizard })
  let leyPost := gLeyOn.partySize ⟨0⟩ == 4 && gLeyOn.partySizeL4 ⟨0⟩ == 4 &&
                 gLeyOn.hasSubtype (gLeyOn.object! leyBear) .angel
  --   (d) Active Layer-4 removal ("loses all creature types") disables party-gated Layer-4 anthem
  let gRem := partyEveryColor g0 ⟨0⟩ 6
  let (gRem, rCl) := partyAddPerm gRem pCleric ⟨0⟩ ⟨0⟩
  let (gRem, rRg) := partyAddPerm gRem pRogue ⟨0⟩ ⟨0⟩
  let (gRem, _) := partyAddPerm gRem pWarrior ⟨0⟩ ⟨0⟩
  let (gRem, _) := partyAddPerm gRem pWizard ⟨0⟩ ⟨0⟩
  let (gRem, _) := partyAddPerm gRem pLayer4FullPartyStatic ⟨0⟩ ⟨0⟩
  let remPre := gRem.partySize ⟨0⟩ == 4 && gRem.partySizeL4 ⟨0⟩ == 4 &&
                gRem.hasSubtype (gRem.object! rRg) .angel
  let gRemPost := partyCastOneTarget (addToHand gRem pLoseCreatureTypes ⟨0⟩) ⟨0⟩
    "Test Lose Creature Types" (.permanent rCl)
  let remPost := gRemPost.partySize ⟨0⟩ == 3 && gRemPost.partySizeL4 ⟨0⟩ == 3 &&
                 !gRemPost.hasSubtype (gRemPost.object! rRg) .angel
  --   (e) Crewed Vehicle Cleric completes party for Layer-4 anthem
  let (gV, vId) := partyAddPerm g0 pVehicleCleric ⟨0⟩ ⟨0⟩
  let (gV, vRg) := partyAddPerm gV pRogue ⟨0⟩ ⟨0⟩
  let (gV, _) := partyAddPerm gV pWarrior ⟨0⟩ ⟨0⟩
  let (gV, _) := partyAddPerm gV pWizard ⟨0⟩ ⟨0⟩
  let (gV, _) := partyAddPerm gV pLayer4FullPartyStatic ⟨0⟩ ⟨0⟩
  let vPre := gV.partySize ⟨0⟩ == 3 && gV.partySizeL4 ⟨0⟩ == 3 &&
              !gV.hasSubtype (gV.object! vRg) .angel
  let gVCrewed := partyPassAll (mustApply (mustApply gV ⟨0⟩ (.activate vId 0)) ⟨0⟩ (.choosePermanents #[vRg]))
  let vPost := gVCrewed.partySize ⟨0⟩ == 4 && gVCrewed.partySizeL4 ⟨0⟩ == 4 &&
               gVCrewed.hasSubtype (gVCrewed.object! vRg) .angel &&
               gVCrewed.hasSubtype (gVCrewed.object! vId) .angel
  partyRoundtripOk pChosenTypeGrant &&
  maskwoodL4Ok && maskwoodRevTsOk && chainedL4Ok &&
  leyPre && leyPost && remPre && remPost && vPre && vPost

#guard
  -- 3f. Archpriest of Iona: CDA power 0 (in hand) -> 1 -> 2 -> 3 -> 4 + full-party combat trigger!
  let g0 := partyMain
  let (gH, apHand) := g0.allocObject pArchpriestOfIona ⟨0⟩ (.hand ⟨0⟩) none
  let apHandPower0 := gH.power (gH.object! apHand.id) == 0 && gH.toughness (gH.object! apHand.id) == 2
  let (g1, apId) := partyAddPerm g0 pArchpriestOfIona ⟨0⟩ ⟨0⟩
  let p1Ok := g1.power (g1.object! apId) == 1
  let (g2, _) := partyAddPerm g1 pRogue ⟨0⟩ ⟨0⟩
  let p2Ok := g2.power (g2.object! apId) == 2
  let (g3, _) := partyAddPerm g2 pWarrior ⟨0⟩ ⟨0⟩
  let p3Ok := g3.power (g3.object! apId) == 3
  -- At party size 3, beginning of combat does NOT trigger Archpriest
  let g3Combat := partyAdvanceToStep g3 .beginningOfCombat
  let noTrigAt3 := g3Combat.stack.isEmpty && !g3Combat.hasFlying (g3Combat.object! apId)
  -- At party size 4, beginning of combat triggers Archpriest: target gets +1/+1 and flying!
  let (g4, _) := partyAddPerm g3 pWizard ⟨0⟩ ⟨0⟩
  let p4Ok := g4.power (g4.object! apId) == 4
  let g4Combat := partyAdvanceToStep g4 .beginningOfCombat
  let trigAt4Pending := g4Combat.pending != .none || !g4Combat.stack.isEmpty
  let g4After : Game :=
    match g4Combat.pending with
    | .chooseTargets .. => partyPassAll (mustApply g4Combat ⟨0⟩ (.target (.permanent apId)))
    | _ => partyPassAll g4Combat
  let trigAt4Ok :=
    trigAt4Pending &&
    g4After.power (g4After.object! apId) == 5 &&
    g4After.toughness (g4After.object! apId) == 3 &&
    g4After.hasFlying (g4After.object! apId)
  apHandPower0 && p1Ok && p2Ok && p3Ok && noTrigAt3 && p4Ok && trigAt4Ok

#guard
  -- 3g. Spoils of Adventure ({4}{W}{U}) cost reduction across party sizes 0, 2, 4
  let gSp0 := addToHand (withMana (withMana partyMain ⟨0⟩ .white 1) ⟨0⟩ .blue 1) pSpoilsOfAdventure ⟨0⟩
  let spId0 := (handCardNamed gSp0 ⟨0⟩ "Spoils of Adventure").id
  -- With only {W}{U} and party 0, cannot pay {4}{W}{U} (CR 734.1 reverses back to hand!)
  let spCantAt0 :=
    match gSp0.apply ⟨0⟩ (.cast spId0) with
    | .error _ => true
    | .ok gProp =>
      match gProp.apply ⟨0⟩ .pay with
      | .error _ => true
      | .ok gRev => gRev.stack.isEmpty && (gRev.player ⟨0⟩).hand.contains spId0
  -- With party 2 + {2}{W}{U}, CAN cast!
  let (gSp2, _) := partyAddPerm gSp0 pCleric ⟨0⟩ ⟨0⟩
  let (gSp2, _) := partyAddPerm gSp2 pRogue ⟨0⟩ ⟨0⟩
  let gSp2Mana := withMana gSp2 ⟨0⟩ .red 2
  let spLifePre := (gSp2Mana.player ⟨0⟩).life
  let spHandPre := (gSp2Mana.player ⟨0⟩).hand.size
  let gSp2Cast := partyCastNoTarget gSp2Mana ⟨0⟩ "Spoils of Adventure"
  let spOkAt2 :=
    (gSp2Cast.player ⟨0⟩).life == spLifePre + 3 &&
    (gSp2Cast.player ⟨0⟩).hand.size == spHandPre - 1 + 3
  -- With party 4 + ONLY {W}{U} (colored pips preserved!), CAN cast; with only {W}{W} (missing {U}), CR 734.1 reverses!
  let (gSp4, _) := partyAddPerm gSp2 pWarrior ⟨0⟩ ⟨0⟩
  let (gSp4, _) := partyAddPerm gSp4 pWizard ⟨0⟩ ⟨0⟩
  let gSp4Cast := partyCastNoTarget gSp4 ⟨0⟩ "Spoils of Adventure"
  let gSp4NoBlue := addToHand (withMana partyMain ⟨0⟩ .white 2) pSpoilsOfAdventure ⟨0⟩
  let (gSp4NoBlue, _) := partyAddPerm gSp4NoBlue pCleric ⟨0⟩ ⟨0⟩
  let (gSp4NoBlue, _) := partyAddPerm gSp4NoBlue pRogue ⟨0⟩ ⟨0⟩
  let (gSp4NoBlue, _) := partyAddPerm gSp4NoBlue pWarrior ⟨0⟩ ⟨0⟩
  let (gSp4NoBlue, _) := partyAddPerm gSp4NoBlue pWizard ⟨0⟩ ⟨0⟩
  let sp4NoBlueId := (handCardNamed gSp4NoBlue ⟨0⟩ "Spoils of Adventure").id
  let spColoredPreserved :=
    match gSp4NoBlue.apply ⟨0⟩ (.cast sp4NoBlueId) with
    | .error _ => true
    | .ok gProp =>
      match gProp.apply ⟨0⟩ .pay with
      | .error _ => true
      | .ok gRev => gRev.stack.isEmpty && (gRev.player ⟨0⟩).hand.contains sp4NoBlueId
  let spOkAt4 := (gSp4Cast.player ⟨0⟩).life == spLifePre + 3 && spColoredPreserved
  -- Deadly Alliance ({4}{B}) costs only {B} with a full party and destroys target creature!
  let gDa0 := addToHand (withMana partyMain ⟨0⟩ .black 1) pDeadlyAlliance ⟨0⟩
  let (gDa0, _) := partyAddPerm gDa0 pCleric ⟨0⟩ ⟨0⟩
  let (gDa0, _) := partyAddPerm gDa0 pRogue ⟨0⟩ ⟨0⟩
  let (gDa0, _) := partyAddPerm gDa0 pWarrior ⟨0⟩ ⟨0⟩
  let (gDa0, _) := partyAddPerm gDa0 pWizard ⟨0⟩ ⟨0⟩
  let (gDa0, daTarget) := partyAddPerm gDa0 pBear ⟨1⟩ ⟨1⟩
  let gDa1 := partyCastOneTarget gDa0 ⟨0⟩ "Deadly Alliance" (.permanent daTarget)
  let daOk := !isAlive gDa1 daTarget
  spCantAt0 && spOkAt2 && spOkAt4 && daOk

#guard
  -- 3h. Concerted Defense: counter unless controller pays {1} + {1} per party member
  --     Opponent has 2 mana: pays {2} at party 1 (resolves), cannot pay {3} at party 2 (countered!)
  let gCdBase := withMana (withMana partyMain ⟨0⟩ .blue 2) ⟨1⟩ .blue 3
  let gCdBase := addToHand (addToHand gCdBase pConcertedDefense ⟨0⟩) pNoncreatureSpell ⟨1⟩
  let (gCd1, _) := partyAddPerm gCdBase pCleric ⟨0⟩ ⟨0⟩
  -- Pass P0 priority so P1 casts Test Noncreature Draw ({U}), leaving P1 with 2 mana
  let gCd1P1 := mustApply gCd1 ⟨0⟩ .pass
  let drawId1 := (handCardNamed gCd1P1 ⟨1⟩ "Test Noncreature Draw").id
  let gCd1Stk := partyPayIfNeeded (mustApply gCd1P1 ⟨1⟩ (.cast drawId1)) ⟨1⟩
  let spellId1 := gCd1Stk.stack[0]!.objectId
  let gCd1P0 := mustApply gCd1Stk ⟨1⟩ .pass
  let cdId1 := (handCardNamed gCd1P0 ⟨0⟩ "Concerted Defense").id
  let gCd1Cast := partyPassAll (partyPayIfNeeded (mustApply (mustApply gCd1P0 ⟨0⟩ (.cast cdId1)) ⟨0⟩ (.target (.card spellId1))) ⟨0⟩)
  -- At party 1, tax is {2} and P1 has {U}{U} -> prompted to pay, accepts, spell resolves!
  let cd1PromptOk := match gCd1Cast.pending with | .resolutionChoice p (.chooseBool ..) => p == ⟨1⟩ | _ => false
  let p1HandPreCd1 := (gCd1Cast.player ⟨1⟩).hand.size
  let gCd1Res := partyPassAll (partyPayIfNeeded (mustApply gCd1Cast ⟨1⟩ .accept) ⟨1⟩)
  let cd1PaidOk := cd1PromptOk && (gCd1Res.player ⟨1⟩).hand.size == p1HandPreCd1 + 1
  -- Now add a Rogue (party = 2 -> tax = {3}) while P1 only has 2 mana left:
  -- prompted for {3}, attempting to accept is rejected (cannot pay {3}!), declining counters the spell!
  let (gCd2, _) := partyAddPerm gCd1 pRogue ⟨0⟩ ⟨0⟩
  let gCd2P1 := mustApply gCd2 ⟨0⟩ .pass
  let drawId2 := (handCardNamed gCd2P1 ⟨1⟩ "Test Noncreature Draw").id
  let gCd2Stk := partyPayIfNeeded (mustApply gCd2P1 ⟨1⟩ (.cast drawId2)) ⟨1⟩
  let spellId2 := gCd2Stk.stack[0]!.objectId
  let gCd2P0 := mustApply gCd2Stk ⟨1⟩ .pass
  let cdId2 := (handCardNamed gCd2P0 ⟨0⟩ "Concerted Defense").id
  let p1HandPreCd2 := (gCd2P0.player ⟨1⟩).hand.size
  let gCd2Prompt := partyPassAll (partyPayIfNeeded (mustApply (mustApply gCd2P0 ⟨0⟩ (.cast cdId2)) ⟨0⟩ (.target (.card spellId2))) ⟨0⟩)
  let cd2PromptOk := match gCd2Prompt.pending with | .resolutionChoice p (.chooseBool ..) => p == ⟨1⟩ | _ => false
  let cd2CantPay := !(gCd2Prompt.apply ⟨1⟩ .accept).isOk
  let gCd2Res := partyPassAll (mustApply gCd2Prompt ⟨1⟩ .decline)
  let cd2CounteredOk :=
    cd2PromptOk && cd2CantPay &&
    gCd2Res.pending == Pending.none && gCd2Res.stack.isEmpty &&
    (gCd2Res.player ⟨1⟩).hand.size == p1HandPreCd2
  cd1PaidOk && cd2CounteredOk

#guard
  -- 3i. Squad Commander, Ardent Electromancer, Malakir Blood-Priest, Cascade Seer,
  --     Thundering Sparkmage, Strength of Solidarity, Kabira Outrider, Ravager's Mace,
  --     activation restriction, negated/filter/prefix/possessive party spells!
  let g0 := partyEveryColor partyMain ⟨0⟩ 12
  let (g0, cl) := partyAddPerm g0 pCleric ⟨0⟩ ⟨0⟩
  let (g0, _) := partyAddPerm g0 pRogue ⟨0⟩ ⟨0⟩
  let (g0, oppBear) := partyAddPerm g0 pBear ⟨1⟩ ⟨1⟩
  -- Squad Commander enters (Cleric + Rogue + Squad Commander[Warrior] = party 3 -> creates 3 Kor Warrior tokens!),
  -- and at beginning of combat with a full party (adding a Wizard) gives +1/+0 and indestructible!
  let gSq := partyCastNoTarget (addToHand g0 pSquadCommander ⟨0⟩) ⟨0⟩ "Squad Commander"
  let korTokens := (gSq.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gSq.hasSubtype o .warrior)
  let (gSqFull, _) := partyAddPerm gSq pWizard ⟨0⟩ ⟨0⟩
  let gSqCombat := partyPassAll (partyAdvanceToStep gSqFull .beginningOfCombat)
  let squadOk :=
    korTokens.size == 3 && gSq.partySize ⟨0⟩ == 3 &&
    gSqCombat.power (gSqCombat.object! cl) == 2 &&      -- 1/2 + 1/+0 = 2/2 (NOT +1/+1!)
    gSqCombat.toughness (gSqCombat.object! cl) == 2 &&
    gSqCombat.hasIndestructible (gSqCombat.object! cl)
  -- Ardent Electromancer enters (Cleric + Rogue + Electromancer[Wizard] = party 3 -> adds {R}{R}{R}!)
  let rBefore := (g0.player ⟨0⟩).manaPool.red
  let gEl := partyCastNoTarget (addToHand g0 pArdentElectromancer ⟨0⟩) ⟨0⟩ "Ardent Electromancer"
  -- Spent {2}{R} (1 red, 2 generic from colorless/other or red) -> check total mana delta = -3 + 3 = 0
  let elPoolOk := (gEl.player ⟨0⟩).manaPool.total == (g0.player ⟨0⟩).manaPool.total &&
                  (gEl.player ⟨0⟩).manaPool.red >= rBefore - 3 + 3
  -- Malakir Blood-Priest enters (Cleric + Rogue + Blood-Priest[Cleric] = party 2 -> opp -2, you +2!)
  let p0LifePre := (g0.player ⟨0⟩).life
  let p1LifePre := (g0.player ⟨1⟩).life
  let gBp := partyCastNoTarget (addToHand g0 pMalakirBloodPriest ⟨0⟩) ⟨0⟩ "Malakir Blood-Priest"
  let bpOk := (gBp.player ⟨0⟩).life == p0LifePre + 2 && (gBp.player ⟨1⟩).life == p1LifePre - 2
  -- Cascade Seer enters (Cleric + Rogue + Seer[Wizard] = party 3 -> prompts scry 3!)
  let gCs := partyCastNoTarget (addToHand g0 pCascadeSeer ⟨0⟩) ⟨0⟩ "Cascade Seer"
  let csOk := match gCs.pending with
    | .scry p count _ => p == ⟨0⟩ && count == 3
    | _ => false
  -- Thundering Sparkmage enters (party 3 -> deals 3 damage to oppBear 2/2 -> oppBear dies!)
  let gTs0 := addToHand g0 pThunderingSparkmage ⟨0⟩
  let gTs1 := partyPassAll (partyPayIfNeeded (mustApply gTs0 ⟨0⟩ (.cast (handCardNamed gTs0 ⟨0⟩ "Thundering Sparkmage").id)) ⟨0⟩)
  let gTs2 := partyPassAll (mustApply gTs1 ⟨0⟩ (.target (.permanent oppBear)))
  let tsOk := !isAlive gTs2 oppBear
  -- Strength of Solidarity ({G} Sorcery, party 2 -> puts 2 +1/+1 counters on cl; sorcery timing!)
  let gSsExact := withMana partyMain ⟨0⟩ .green 1
  let (gSsExact, clSs) := partyAddPerm gSsExact pCleric ⟨0⟩ ⟨0⟩
  let (gSsExact, _) := partyAddPerm gSsExact pRogue ⟨0⟩ ⟨0⟩
  let gSsExact := addToHand gSsExact pStrengthOfSolidarity ⟨0⟩
  let gSs := partyCastOneTarget gSsExact ⟨0⟩ "Strength of Solidarity" (.permanent clSs)
  -- Cannot cast Sorcery while a spell is on the stack
  let gSsStack0 := withMana (addToHand (addToHand gSsExact pNoncreatureSpell ⟨0⟩) pStrengthOfSolidarity ⟨0⟩) ⟨0⟩ .blue 1
  let gSsStack1 := partyPayIfNeeded (mustApply gSsStack0 ⟨0⟩ (.cast (handCardNamed gSsStack0 ⟨0⟩ "Test Noncreature Draw").id)) ⟨0⟩
  let ssSorceryBlocked := !(gSsStack1.apply ⟨0⟩ (.cast (handCardNamed gSsStack1 ⟨0⟩ "Strength of Solidarity").id)).isOk
  let ssOk := (gSs.object! clSs).status.counterCount .plusOnePlusOne == 2 && ssSorceryBlocked
  -- Kabira Outrider ({3}{W} 3/3 enters: Cleric + Rogue + Outrider[Warrior] = party 3 -> target gets +3/+3!)
  let gKoExact := withMana (withMana partyMain ⟨0⟩ .white 1) ⟨0⟩ .red 3
  let (gKoExact, clKo) := partyAddPerm gKoExact pCleric ⟨0⟩ ⟨0⟩
  let (gKoExact, _) := partyAddPerm gKoExact pRogue ⟨0⟩ ⟨0⟩
  let gKo0 := addToHand gKoExact pKabiraOutrider ⟨0⟩
  let gKo1 := partyPassAll (partyPayIfNeeded (mustApply gKo0 ⟨0⟩ (.cast (handCardNamed gKo0 ⟨0⟩ "Kabira Outrider").id)) ⟨0⟩)
  let gKo2 := partyPassAll (mustApply gKo1 ⟨0⟩ (.target (.permanent clKo)))
  let koObj? := (gKo2.permanentsOf ⟨0⟩).find? (·.printed.name == "Kabira Outrider")
  let koStatsOk := koObj?.any (fun ko => gKo2.power ko == 3 && gKo2.toughness ko == 3)
  let koOk := koStatsOk && gKo2.power (gKo2.object! clKo) == 4 && gKo2.toughness (gKo2.object! clKo) == 5
  -- Ravager's Mace ({1}{B}{R} cast, attaches to cl on ETB: +2/+0 & Menace at party 2, +3/+0 at party 3),
  -- and Equip {2}{B}{R} moves it onto rg!
  let gRmBase := withMana (withMana (withMana partyMain ⟨0⟩ .black 1) ⟨0⟩ .red 1) ⟨0⟩ .white 1
  let (gRmBase, clRm) := partyAddPerm gRmBase pCleric ⟨0⟩ ⟨0⟩
  let (gRmBase, rgRm) := partyAddPerm gRmBase pRogue ⟨0⟩ ⟨0⟩
  let gRm0 := addToHand gRmBase pRavagersMace ⟨0⟩
  let gRm1 := partyPassAll (partyPayIfNeeded (mustApply gRm0 ⟨0⟩ (.cast (handCardNamed gRm0 ⟨0⟩ "Ravager's Mace").id)) ⟨0⟩)
  let gRm2 := partyPassAll (mustApply gRm1 ⟨0⟩ (.target (.permanent clRm)))
  let rmAt2 := gRm2.power (gRm2.object! clRm) == 3 && gRm2.hasMenace (gRm2.object! clRm) &&
               (gRm2.player ⟨0⟩).manaPool.total == 0
  let (gRm3, _) := partyAddPerm gRm2 pWarrior ⟨0⟩ ⟨0⟩
  let rmAt3 := gRm3.power (gRm3.object! clRm) == 4
  let rmEqId := ((gRm3.permanentsOf ⟨0⟩).find? (·.printed.name == "Ravager's Mace")).get!.id
  let gRmEq0 := withMana (withMana (withMana gRm3 ⟨0⟩ .black 1) ⟨0⟩ .red 1) ⟨0⟩ .white 2
  let gRmEq1 := partyPassAll (partyPayIfNeeded (mustApply (mustApply gRmEq0 ⟨0⟩ (.activate rmEqId 0)) ⟨0⟩ (.target (.permanent rgRm))) ⟨0⟩)
  let rmEquipOk :=
    gRmEq1.power (gRmEq1.object! rgRm) == 5 && -- 2/1 Rogue + 3/+0 = 5/1
    gRmEq1.hasMenace (gRmEq1.object! rgRm) &&
    gRmEq1.power (gRmEq1.object! clRm) == 1 &&
    (gRmEq1.player ⟨0⟩).manaPool.total == 0
  -- Activation restriction: blocked at party 2, legal at party 4
  let (gAct, actId) := partyAddPerm g0 pFullPartyActivation ⟨0⟩ ⟨0⟩
  let actBlocked := !(gAct.apply ⟨0⟩ (.activate actId 0)).isOk
  let (gAct4, _) := partyAddPerm gAct pWarrior ⟨0⟩ ⟨0⟩
  let (gAct4, _) := partyAddPerm gAct4 pWizard ⟨0⟩ ⟨0⟩
  let actPreHand := (gAct4.player ⟨0⟩).hand.size
  let gActRes := partyPassAll (partyPayIfNeeded (mustApply gAct4 ⟨0⟩ (.activate actId 0)) ⟨0⟩)
  let actOk := actBlocked && (gActRes.player ⟨0⟩).hand.size == actPreHand + 1
  -- Synthetic spells: negated full party, prefix "For each creature in your party",
  -- player filter ("Each player who has a full party"), and possessive ("that player's party")
  let gSyn0 := addToHand (addToHand g0 pIfNotFullParty ⟨0⟩) pForEachPartyPrefix ⟨0⟩
  let synHandPre := (gSyn0.player ⟨0⟩).hand.size
  let gSyn1 := partyCastNoTarget gSyn0 ⟨0⟩ "Party Negated Condition"
  let negCondOk := (gSyn1.player ⟨0⟩).hand.size == synHandPre -- -1 cast +1 draw
  let synLifePre := (gSyn1.player ⟨0⟩).life
  let gSyn2 := partyCastNoTarget gSyn1 ⟨0⟩ "Party Prefix Gain"
  let prefixGainOk := (gSyn2.player ⟨0⟩).life == synLifePre + 4 -- 2 party * 2 life
  -- Target player's party metric: P0 has party 2 -> targets P0 -> P0 loses 2; targets P1 (party 0) -> 0
  let gTpm := addToHand g0 pTargetPlayerPartyLoss ⟨0⟩
  let tpmLifePre := (gTpm.player ⟨0⟩).life
  let gTpmRes := partyCastOneTarget gTpm ⟨0⟩ "Party Target Player Metric" (.player ⟨0⟩)
  let tpmOk := (gTpmRes.player ⟨0⟩).life == tpmLifePre - 2
  -- Player filter: P0 has full party (4), P1 does not -> P0 draws 1, P1 draws 0
  let gFlt := addToHand gAct4 pEachPlayerFullParty ⟨0⟩
  let p0HPre := (gFlt.player ⟨0⟩).hand.size
  let p1HPre := (gFlt.player ⟨1⟩).hand.size
  let gFltRes := partyCastNoTarget gFlt ⟨0⟩ "Party Filter Draw"
  let fltOk := (gFltRes.player ⟨0⟩).hand.size == p0HPre && (gFltRes.player ⟨1⟩).hand.size == p1HPre
  squadOk && elPoolOk && bpOk && csOk && tsOk && ssOk && koOk &&
  rmAt2 && rmAt3 && rmEquipOk && actOk && negCondOk && prefixGainOk && tpmOk && fltOk

/-! ### 4. Core CR 700.8d (*Stick Together*) Runtime Gameplay -/

#guard
  -- 4a. Interactive APNAP ordering, valid & invalid selections, simultaneous batch sacrifice!
  let g0 := partyEveryColor partyMain ⟨0⟩ 10
  -- P0 has: Cleric (c0), Cleric Wizard (cw0), second Cleric (c0b), Bear (b0)
  -- P1 has: Rogue (r1), Wizard (w1), Bear (b1)
  -- Also put a batch death watcher & per-death watcher on P0's board
  let (g0, c0) := partyAddPerm g0 pCleric ⟨0⟩ ⟨0⟩
  let (g0, cw0) := partyAddPerm g0 pClericWizard ⟨0⟩ ⟨0⟩
  let (g0, c0b) := partyAddPerm g0 pCleric ⟨0⟩ ⟨0⟩
  let (g0, b0) := partyAddPerm g0 pBear ⟨0⟩ ⟨0⟩
  let (g0, r1) := partyAddPerm g0 pRogue ⟨1⟩ ⟨1⟩
  let (g0, w1) := partyAddPerm g0 pWizard ⟨1⟩ ⟨1⟩
  let (g0, b1) := partyAddPerm g0 pBear ⟨1⟩ ⟨1⟩
  let (g0, _) := partyAddPerm g0 pDeathWatcher ⟨0⟩ ⟨0⟩
  let (g0, _) := partyAddPerm g0 pPerDeathWatcher ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 pStickTogether ⟨0⟩
  let lifePre := (g0.player ⟨0⟩).life
  let gPromptP0 := partyCastNoTarget g0 ⟨0⟩ "Stick Together"
  -- APNAP: P0 (active player) is prompted FIRST with party-eligible candidates (b0 excluded!)
  let p0PromptOk := match gPromptP0.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      p == ⟨0⟩ && spec.policy == .party &&
      spec.candidates.contains c0 && spec.candidates.contains cw0 &&
      spec.candidates.contains c0b && !spec.candidates.contains b0
    | _ => false
  -- Invalid picks MUST be rejected cleanly:
  --   (i) two pure Clerics (c0 + c0b) -> rejected!
  let rejTwoClerics := !(gPromptP0.apply ⟨0⟩ (.choosePermanents #[c0, c0b])).isOk
  --   (ii) non-party Bear -> rejected!
  let rejBear := !(gPromptP0.apply ⟨0⟩ (.choosePermanents #[b0])).isOk
  --   (iii) opponent's creature -> rejected!
  let rejOpp := !(gPromptP0.apply ⟨0⟩ (.choosePermanents #[r1])).isOk
  --   (iv) duplicate ID -> rejected!
  let rejDup := !(gPromptP0.apply ⟨0⟩ (.choosePermanents #[c0, c0])).isOk
  -- Valid multi-type pick: [c0 (Cleric), cw0 (as Wizard)] -> succeeds and prompts P1!
  let gPromptP1 := mustApply gPromptP0 ⟨0⟩ (.choosePermanents #[c0, cw0])
  let p1PromptOk := match gPromptP1.pending with
    | .resolutionChoice p (.chooseObjects spec) => p == ⟨1⟩ && spec.policy == .party
    | _ => false
  -- P1 picks partial party [r1] (leaving w1 and b1 to be sacrificed!)
  let gAfterSac := mustApply gPromptP1 ⟨1⟩ (.choosePermanents #[r1])
  -- All 4 sacrificed creatures died in a SINGLE simultaneous batch -> 1 batch trigger + 4 per-death triggers = 5 waiting triggers!
  let fiveWaitingOk :=
    gAfterSac.pending == .chooseTriggerToStack ⟨0⟩ && gAfterSac.waitingTriggers.size == 5
  let gDone := partyPassAll (mustApply gAfterSac ⟨0⟩ (.stackTriggers #[0, 1, 2, 3, 4]))
  -- Survivors: P0 keeps c0, cw0 (sacrifices c0b, b0); P1 keeps r1 (sacrifices w1, b1) -> 4 total sacrificed in 1 batch!
  let boardOk :=
    fiveWaitingOk &&
    isAlive gDone c0 && isAlive gDone cw0 &&
    !isAlive gDone c0b && !isAlive gDone b0 &&
    isAlive gDone r1 &&
    !isAlive gDone w1 && !isAlive gDone b1
  -- Batch watcher fired ONCE (+1 life), per-death watcher fired FOUR TIMES (+4 life) -> total +5 life!
  let batchTriggersOk := (gDone.player ⟨0⟩).life == lifePre + 5
  -- 4b. Empty party choice (`#[]` and `.decline`) is legal ("up to one") and sacrifices ALL creatures!
  let gDecl1 := mustApply gPromptP0 ⟨0⟩ .decline
  let gDecl2 := partyPassAll (mustApply gDecl1 ⟨1⟩ (.choosePermanents #[]))
  let emptyPartyOk :=
    !isAlive gDecl2 c0 && !isAlive gDecl2 cw0 &&
    !isAlive gDecl2 c0b && !isAlive gDecl2 b0 &&
    !isAlive gDecl2 r1 && !isAlive gDecl2 w1 && !isAlive gDecl2 b1
  -- 4c. 5 Changelings: picking 5 rejected, picking 4 accepted (5th sacrificed!)
  let gCh := partyEveryColor partyMain ⟨0⟩ 8
  let (gCh, ch1) := partyAddPerm gCh pChangeling ⟨0⟩ ⟨0⟩
  let (gCh, ch2) := partyAddPerm gCh pChangeling ⟨0⟩ ⟨0⟩
  let (gCh, ch3) := partyAddPerm gCh pChangeling ⟨0⟩ ⟨0⟩
  let (gCh, ch4) := partyAddPerm gCh pChangeling ⟨0⟩ ⟨0⟩
  let (gCh, ch5) := partyAddPerm gCh pChangeling ⟨0⟩ ⟨0⟩
  let gChP := partyCastNoTarget (addToHand gCh pStickTogether ⟨0⟩) ⟨0⟩ "Stick Together"
  let rej5Ch := !(gChP.apply ⟨0⟩ (.choosePermanents #[ch1, ch2, ch3, ch4, ch5])).isOk
  let gChOk := partyPassAll (mustApply gChP ⟨0⟩ (.choosePermanents #[ch1, ch2, ch3, ch4]))
  let fourChOk :=
    rej5Ch &&
    isAlive gChOk ch1 && isAlive gChOk ch2 &&
    isAlive gChOk ch3 && isAlive gChOk ch4 &&
    !isAlive gChOk ch5
  -- 4d. Zero party-eligible creatures (only Bears): NO prompt opened, all Bears sacrificed!
  let gBear0 := partyEveryColor partyMain ⟨0⟩ 8
  let (gBear0, pb1) := partyAddPerm gBear0 pBear ⟨0⟩ ⟨0⟩
  let (gBear0, pb2) := partyAddPerm gBear0 pBear ⟨1⟩ ⟨1⟩
  let gBear1 := partyCastNoTarget (addToHand gBear0 pStickTogether ⟨0⟩) ⟨0⟩ "Stick Together"
  let noPromptBearsOk :=
    gBear1.pending == .none &&
    !isAlive gBear1 pb1 && !isAlive gBear1 pb2
  -- 4e. Agent.choose / defaultChoiceAction picks a maximum-size valid party!
  --     On gPromptP0 ({c0, cw0, c0b} where c0=Cleric, cw0=Cleric Wizard, c0b=Cleric), max size is 2!
  let agentAct := Agent.choose gPromptP0 ⟨0⟩
  let agentOk := match agentAct with
    | some (.choosePermanents ids) => ids.size == 2 && gPromptP0.isValidPartySelection ⟨0⟩ ids
    | _ => false
  -- 4f. Exact replay determinism on Stick Together!
  let replayStOk :=
    g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size) == gDone
  p0PromptOk && rejTwoClerics && rejBear && rejOpp && rejDup &&
  p1PromptOk && boardOk && batchTriggersOk && emptyPartyOk &&
  fourChOk && noPromptBearsOk && agentOk && replayStOk

#guard
  -- 4g. CR 115.10a non-targeting (Hexproof/Shroud/Protection choosable; Indestructible unchosen sacrificed),
  --     CR 101.2 cantSacrificeObject, phased-out untouched (CR 702.26b), face-down sacrificed,
  --     noncreature Kindred Cleric untouched!
  let g0 := partyEveryColor partyMain ⟨0⟩ 10
  let (g0, hexCl) := partyAddPerm g0 pHexproofCleric ⟨1⟩ ⟨1⟩
  let (g0, shrRg) := partyAddPerm g0 pShroudRogue ⟨1⟩ ⟨1⟩
  let (g0, proWr) := partyAddPerm g0 pProtWhiteWarrior ⟨1⟩ ⟨1⟩
  let (g0, indBr) := partyAddPerm g0 pIndestructibleBear ⟨1⟩ ⟨1⟩
  let (g0, csBr)  := partyAddPerm g0 pCantSacBear ⟨1⟩ ⟨1⟩
  let (g0, phBr)  := partyAddPerm g0 pBear ⟨1⟩ ⟨1⟩ (phasedOut := true)
  let (g0, fdCl)  := partyAddPerm g0 pCleric ⟨1⟩ ⟨1⟩ (faceDown := true) (manifested := true)
  let (g0, kinCl) := partyAddPerm g0 pKindredCleric ⟨1⟩ ⟨1⟩
  let g1 := partyCastNoTarget (addToHand g0 pStickTogether ⟨0⟩) ⟨0⟩ "Stick Together"
  -- P0 has no eligible creatures -> skips straight to P1!
  let p1Prompt := match g1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      p == ⟨1⟩ &&
      spec.candidates.contains hexCl && spec.candidates.contains shrRg &&
      spec.candidates.contains proWr && !spec.candidates.contains fdCl &&
      !spec.candidates.contains kinCl && !spec.candidates.contains phBr
    | _ => false
  let g2 := partyPassAll (mustApply g1 ⟨1⟩ (.choosePermanents #[hexCl, shrRg, proWr]))
  let edgeProtOk :=
    p1Prompt &&
    isAlive g2 hexCl &&
    isAlive g2 shrRg &&
    isAlive g2 proWr &&
    !isAlive g2 indBr && -- Indestructible sacrificed!
    isAlive g2 csBr &&   -- cantSacrificeObject honored!
    (g2.object! phBr).zone == .battlefield && (g2.object! phBr).status.phasedOut && -- Phased-out untouched!
    !isAlive g2 fdCl &&  -- Face-down creature sacrificed!
    isAlive g2 kinCl     -- Noncreature Kindred enchantment untouched!
  -- 4h. Replacement effects during Stick Together:
  --     (i) Rest in Peace exiles sacrificed creatures instead of graveyard
  let gRip0 := partyEveryColor partyMain ⟨0⟩ 8
  let (gRip0, _) := partyAddPerm gRip0 pRestInPeace ⟨0⟩ ⟨0⟩
  let (gRip0, ripBear) := partyAddPerm gRip0 pBear ⟨1⟩ ⟨1⟩
  let gRip1 := partyCastNoTarget (addToHand gRip0 pStickTogether ⟨0⟩) ⟨0⟩ "Stick Together"
  let ripExiledOk :=
    !isAlive gRip1 ripBear &&
    (gRip1.zoneObjects .exile).any (·.name == "Test Bear")
  --     (ii) Two non-commuting replacements (Rest in Peace + Shuffle Bear self-replacement) pause cleanly and resume!
  let gRep0 := partyEveryColor partyMain ⟨0⟩ 8
  let (gRep0, _) := partyAddPerm gRep0 pRestInPeace ⟨0⟩ ⟨0⟩
  let (gRep0, repBear1) := partyAddPerm gRep0 pShuffleBear ⟨1⟩ ⟨1⟩
  let (gRep0, repBear2) := partyAddPerm gRep0 pShuffleBear ⟨1⟩ ⟨1⟩
  let gRep1 := partyCastNoTarget (addToHand gRep0 pStickTogether ⟨0⟩) ⟨0⟩ "Stick Together"
  let (pausedRepl1, gRep3) : Bool × Game := match gRep1.pending with
    | .chooseReplacement p choices =>
      if p == ⟨1⟩ && choices.size >= 2 then
        let gA := mustApply gRep1 ⟨1⟩ (.chooseReplacement choices[0]!)
        let gB := match gA.pending with
          | .chooseReplacement p2 c2 =>
            if c2.size >= 1 then partyPassAll (mustApply gA p2 (.chooseReplacement c2[0]!))
            else partyPassAll gA
          | _ => partyPassAll gA
        (true, gB)
      else (false, gRep1)
    | _ => (false, gRep1)
  let nonCommReplOk :=
    pausedRepl1 && gRep3.pending == Pending.none &&
    !isAlive gRep3 repBear1 &&
    !isAlive gRep3 repBear2
  -- 4i. 3-player FFA APNAP ordering + CR 800.4a mid-prompt departure!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opp1 := (g3p0.livingOpponents ap3)[0]!.id
  let opp2 := (g3p0.livingOpponents ap3)[1]!.id
  let g3p0 := partyEveryColor g3p0 ap3 10
  let (g3p0, aCl) := partyAddPerm g3p0 pCleric ap3 ap3
  let (g3p0, _) := partyAddPerm g3p0 pRogue opp1 opp1
  let (g3p0, _) := partyAddPerm g3p0 pBear opp1 opp1
  let (g3p0, o2Wz) := partyAddPerm g3p0 pWizard opp2 opp2
  let (g3p0, o2Br) := partyAddPerm g3p0 pBear opp2 opp2
  let g3pP0 := partyCastNoTarget (addToHand g3p0 pStickTogether ap3) ap3 "Stick Together"
  -- Case 1: Prompted player (ap3) chooses aCl -> opp1 is prompted -> opp1 CONCEDES mid-prompt (CR 800.4a)!
  --         Engine cleanly advances to opp2, who chooses o2Wz and sacrifices o2Br!
  let g3pP1 := mustApply g3pP0 ap3 (.choosePermanents #[aCl])
  let ffaOpp1Prompt := match g3pP1.pending with
    | .resolutionChoice p (.chooseObjects ..) => p == opp1 | _ => false
  let g3pAfterDep := mustApply g3pP1 opp1 .concede
  let ffaOpp2Prompt := match g3pAfterDep.pending with
    | .resolutionChoice p (.chooseObjects ..) => p == opp2 | _ => false
  let g3pDone : Game := partyPassAll (mustApply g3pAfterDep opp2 (.choosePermanents #[o2Wz]))
  let ffaDepPromptedOk :=
    ffaOpp1Prompt && ffaOpp2Prompt && g3pDone.pending == Pending.none &&
    isAlive g3pDone aCl &&
    isAlive g3pDone o2Wz &&
    !isAlive g3pDone o2Br
  -- Case 2: Non-prompted waiting player (opp1) concedes while ap3 is choosing!
  let g3pWaitDep := mustApply g3pP0 opp1 .concede
  let g3pWait1 := mustApply g3pWaitDep ap3 (.choosePermanents #[aCl])
  let ffaSkipDeparted := match g3pWait1.pending with
    | .resolutionChoice p (.chooseObjects ..) => p == opp2 | _ => false
  let g3pWaitDone : Game := partyPassAll (mustApply g3pWait1 opp2 (.choosePermanents #[o2Wz]))
  let ffaDepWaitingOk :=
    ffaSkipDeparted && g3pWaitDone.pending == Pending.none &&
    isAlive g3pWaitDone aCl &&
    isAlive g3pWaitDone o2Wz &&
    !isAlive g3pWaitDone o2Br
  -- 4j. Two-Headed Giant (CR 810.5): per-player party isolation!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := ((g2h0.teamMembers p0).filter (· != p0))[0]!
  let (g2h0, _) := partyAddPerm g2h0 pCleric p0 p0
  let (g2h0, _) := partyAddPerm g2h0 pRogue p0 p0
  let (g2h0, _) := partyAddPerm g2h0 pWarrior mate mate
  let (g2h0, _) := partyAddPerm g2h0 pWizard mate mate
  -- Teammates have 2+2=4 across the team, but EACH player individually has party size 2 (NOT full party!)
  let twoHgIsolationOk :=
    g2h0.partySize p0 == 2 && !g2h0.hasFullParty p0 &&
    g2h0.partySize mate == 2 && !g2h0.hasFullParty mate
  -- 4k. CR 724 controlling another player during Stick Together:
  --     P0 controls P1's turn, casts Stick Together -> P0 (the turn controller!) makes P1's choice!
  let gCtrl0 := partyEveryColor partyMain ⟨0⟩ 10
  let (gCtrl0, cP1) := partyAddPerm gCtrl0 pCleric ⟨1⟩ ⟨1⟩
  let (gCtrl0, bP1) := partyAddPerm gCtrl0 pBear ⟨1⟩ ⟨1⟩
  let gCtrl0 := gCtrl0.createEffect (.playerControl ⟨0⟩ ⟨1⟩)
  let gCtrl1 := partyCastNoTarget (addToHand gCtrl0 pStickTogether ⟨0⟩) ⟨0⟩ "Stick Together"
  -- Pending chooser is P1, effective actor is P0 (controlling P1), and P1 is rejected!
  let ctrlActorOk := gCtrl1.actor == some (⟨0⟩ : PlayerId) &&
    !(gCtrl1.apply ⟨1⟩ (.choosePermanents #[cP1])).isOk
  let gCtrl2 := partyPassAll (mustApply gCtrl1 ⟨0⟩ (.choosePermanents #[cP1]))
  let ctrlResOk :=
    ctrlActorOk && isAlive gCtrl2 cP1 && !isAlive gCtrl2 bP1
  -- Verify replay determinism on 3-player FFA with departure as well!
  let replay3pOk :=
    g3p0.replayEvents (g3pDone.events.extract g3p0.events.size g3pDone.events.size) == g3pDone
  edgeProtOk && ripExiledOk && nonCommReplOk &&
  ffaDepPromptedOk && ffaDepWaitingOk && twoHgIsolationOk && ctrlResOk && replay3pOk

end Mtg.Engine.Tests.Party
