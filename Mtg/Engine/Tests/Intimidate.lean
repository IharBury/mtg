import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Intimidate (CR 702.13)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every subrule of CR 702.13 (`702.13a–c`):
- Parser, AST, `MechanicKeyword.intimidate`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.expand`, `KeywordAbility.displayOrder`, `HasTextChange` identity,
  `ColorSet.sharesColor` (CR 105.2c), negative parse guards, and `renderFullOracle`
  structural `BEq CardDef` round-trips across standalone, inline, duplicate, static/temporary
  grant, Equipment/Aura, token, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup,
  keyword-predicate, `loseKeywords`, `cantHaveKeywords`, and shared-keyword Oracle forms
- CR 702.13a–b core evasion semantics across all five colors (W, U, B, R, G), multicolored
  attackers and blockers, colorless and colored artifact blockers, colorless non-artifact
  attackers and blockers (CR 105.2c — colorless shares a color with nothing), Devoid
  (CR 702.114), face-down Morph/Manifest permanents (CR 708.2a), and Color Indicators (CR 204)
- CR 702.13c redundancy (multiple printed/granted instances collapse to one when merged in
  Layer 6, behave identically to a single instance, and are removed cleanly together)
- CR 509 Declare Blockers Step enforcement (`declareBlockers`, CR 509.1c `"must be blocked if
  able"` with `optimalMustBlockAssignments`, CR 509.1h already-blocked permanence after gaining
  intimidate or changing color/artifact type, combined Flying/Menace/Skulk/Shadow evasions,
  attacking planeswalkers, and Two-Headed Giant CR 810.7 joint blocking)
- CR 613 Layers 1a, 3, 4, 5, and 6: clones/copies (CR 707), Layer 3 text-change immunity
  (CR 612.2), Layer 4 artifact type addition/removal, Layer 5 attacker/blocker color changes,
  Layer 6 grants (Equipment, Aura, global static, Emblem, `Max speed —`, `Solved —`, `∞ —`,
  Backup, temporary spell grant & cleanup expiry, tokens, shared keywords), Layer 6 removals
  (`loseKeywords`, `loseAllAbilities`), CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`,
  CR 613.8 Layer 6 dependencies, and keyword-predicate queries (on and off battlefield)
- `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def intMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def intEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def intRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from precombat main (player `0` active) into declare blockers with `attackerIds`
attacking `defender` (or `pwId?` if attacking a planeswalker). -/
private def intAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) (pwId? : Option ObjectId := none) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let act : Action :=
    match pwId? with
    | some pwId => .declareAttackers attackerIds (planeswalkers := attackerIds.map (fun _ => some pwId))
    | none => .declareAttackers attackerIds (defender := some defender)
  let g2 := mustApply g1 p act
  skipToPending g2 .declareBlockers 40

/-- Advance through combat damage to postcombat main after declaring blockers. -/
private def intFinishCombat (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  let g1 := mustApply g bp (.declareBlockers blocks)
  skipTo g1 .postcombatMain 120

private def intNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "intNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def isExceptErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def isExceptOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST, `ColorSet.sharesColor` & Canonical `ToOracle` Round-Trip -/

private def intBlackSpirit : CardDef :=
  fromOracle [
    "Accursed Spirit Test", "{3}{B}", "Creature — Spirit", "3/2",
    "Intimidate (This creature can't be blocked except by artifact creatures and/or creatures that share a color with it.)"
  ]

private def intWhiteKnight : CardDef :=
  fromOracle [
    "Intimidating Knight Test", "{1}{W}", "Creature — Human Knight", "2/2",
    "Intimidate"
  ]

private def intBlueDrake : CardDef :=
  fromOracle [
    "Intimidating Drake Test", "{2}{U}", "Creature — Drake", "2/2",
    "Flying, intimidate"
  ]

private def intRedVampire : CardDef :=
  fromOracle [
    "Heirs of Stromkirk Test", "{2}{R}{R}", "Creature — Vampire", "2/2",
    "Haste, intimidate"
  ]

private def intGreenBeast : CardDef :=
  fromOracle [
    "Intimidating Beast Test", "{2}{G}", "Creature — Beast", "3/3",
    "Intimidate, trample"
  ]

private def intDuplicate : CardDef :=
  fromOracle [
    "Double Intimidate Test", "{2}{B}", "Creature — Horror", "2/2",
    "Intimidate, intimidate"
  ]

private def intMultiUB : CardDef :=
  fromOracle [
    "Vela Shade Test", "{2}{U}{B}", "Creature — Wizard", "3/3",
    "Intimidate"
  ]

private def intColorlessEldrazi : CardDef :=
  fromOracle [
    "Colorless Stalker Test", "{4}", "Creature — Eldrazi", "3/3",
    "Intimidate"
  ]

private def intColorlessArtifact : CardDef :=
  fromOracle [
    "Clockwork Stalker Test", "{4}", "Artifact Creature — Construct", "3/3",
    "Intimidate"
  ]

private def intDevoidStalker : CardDef :=
  fromOracle [
    "Devoid Stalker Test", "{2}{B}", "Creature — Eldrazi Drone", "3/2",
    "Devoid",
    "Intimidate"
  ]

private def intRedIndicator : CardDef :=
  fromOracle [
    "Crimson Pact Stalker Test", "Creature — Horror", "2/2", "Color indicator: Red",
    "Intimidate"
  ]

private def intGlobalLord : CardDef :=
  fromOracle [
    "Vela Banner Test", "{3}{B}", "Enchantment",
    "Creatures you control have intimidate."
  ]

private def intEquipHood : CardDef :=
  fromOracle [
    "Executioner's Hood Test", "{2}", "Artifact — Equipment",
    "Equipped creature has intimidate.",
    "Equip {2}"
  ]

private def intAuraCloak : CardDef :=
  fromOracle [
    "Shadow Cloak Test", "{1}{B}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has intimidate."
  ]

private def intGrantSpell : CardDef :=
  fromOracle [
    "Terrifying Surge Test", "{B}", "Instant",
    "Target creature gains intimidate until end of turn."
  ]

private def intPumpGrantSpell : CardDef :=
  fromOracle [
    "Dread Charge Test", "{1}{R}", "Instant",
    "Target creature gets +2/+0 and gains intimidate until end of turn."
  ]

private def intTeamGrantSpell : CardDef :=
  fromOracle [
    "Mass Terror Test", "{2}{B}", "Sorcery",
    "Creatures you control gain intimidate until end of turn."
  ]

private def intTokenSpell : CardDef :=
  fromOracle [
    "Summon Intimidator Test", "{2}{B}", "Sorcery",
    "Create a 2/2 black Zombie creature token with intimidate."
  ]

private def intMaxSpeedCard : CardDef :=
  fromOracle [
    "Speed Stalker Test", "{2}{R}", "Creature — Human Pilot", "3/2",
    "Start your engines!",
    "Max speed — This creature has intimidate."
  ]

private def intSolvedCase : CardDef :=
  fromOracle [
    "Case of the Dread Shadow Test", "{1}{B}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Creatures you control have intimidate."
  ]

private def intInfinityCard : CardDef :=
  fromOracle [
    "Infinity Stalker Test", "{2}{B}", "Creature — Mutant", "3/2",
    "∞ — This creature has intimidate."
  ]

private def intBackupCard : CardDef :=
  fromOracle [
    "Backup Stalker Test", "{2}{B}", "Creature — Human Rogue", "2/2",
    "Backup 1",
    "Intimidate"
  ]

private def intCloneCard : CardDef :=
  fromOracle [
    "Intimidate Clone Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Intimidate Clone Test enter as a copy of any creature on the battlefield."
  ]

private def intPredicateLord : CardDef :=
  fromOracle [
    "Dread Marshal Test", "{2}{B}", "Creature — Vampire", "2/2",
    "Creatures with intimidate get +1/+1."
  ]

private def intPredicateDepGrant : CardDef :=
  fromOracle [
    "Dread Lifelinker Test", "{2}{W}", "Enchantment",
    "Creatures with intimidate have lifelink."
  ]

private def intPredicateKill : CardDef :=
  fromOracle [
    "Slay Intimidator Test", "{1}{W}", "Instant",
    "Destroy target creature with intimidate."
  ]

private def intWithoutPredicate : CardDef :=
  fromOracle [
    "Only Bold Block Test", "{2}{B}", "Enchantment",
    "Creatures without intimidate can't block."
  ]

private def intLoseSpell : CardDef :=
  fromOracle [
    "Calm Nerves Test", "{W}", "Instant",
    "Target creature loses intimidate until end of turn."
  ]

private def intLoseAllSpell : CardDef :=
  fromOracle [
    "Humble Wave Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def intCantHaveRule : CardDef :=
  fromOracle [
    "Fearless Ward Test", "{1}{W}", "Enchantment",
    "Creatures your opponents control can't have intimidate."
  ]

private def intCantHaveSpell : CardDef :=
  fromOracle [
    "Arcane Fearless Test", "{1}{W}", "Instant",
    "Creatures your opponents control lose intimidate and can't have intimidate until end of turn."
  ]

private def intShareKeywords : CardDef :=
  fromOracle [
    "Concerted Terror Test", "{2}{W}{W}", "Enchantment",
    "At the beginning of each upkeep, creatures you control gain flying until end of turn if a creature you control has flying. The same is true for intimidate and trample."
  ]

-- Vanilla/colored/artifact/evasion test creatures for blocking matrices
private def blkWhite : CardDef :=
  fromOracle ["White Guard Test", "{1}{W}", "Creature — Human Soldier", "2/2"]
private def blkBlue : CardDef :=
  fromOracle ["Blue Guard Test", "{1}{U}", "Creature — Merfolk", "2/2"]
private def blkBlack : CardDef :=
  fromOracle ["Black Guard Test", "{1}{B}", "Creature — Zombie", "2/2"]
private def blkRed : CardDef :=
  fromOracle ["Red Guard Test", "{1}{R}", "Creature — Goblin", "2/2"]
private def blkGreen : CardDef :=
  fromOracle ["Green Guard Test", "{1}{G}", "Creature — Elf", "2/2"]
private def blkColorless : CardDef :=
  fromOracle ["Colorless Guard Test", "{2}", "Creature — Eldrazi", "2/2"]
private def blkArtifactColorless : CardDef :=
  fromOracle ["Iron Guard Test", "{2}", "Artifact Creature — Construct", "2/2"]
private def blkArtifactWhite : CardDef :=
  fromOracle ["Brass Knight Test", "{1}{W}", "Artifact Creature — Knight", "2/2"]
private def blkArtifactBlue : CardDef :=
  fromOracle ["Chrome Sphinxling Test", "{1}{U}", "Artifact Creature — Construct", "2/2"]
private def blkMultiWB : CardDef :=
  fromOracle ["Orzhov Guard Test", "{W}{B}", "Creature — Cleric", "2/2"]
private def blkMultiRG : CardDef :=
  fromOracle ["Gruul Guard Test", "{R}{G}", "Creature — Warrior", "2/2"]
private def blkMultiUG : CardDef :=
  fromOracle ["Simic Guard Test", "{U}{G}", "Creature — Mutant", "2/2"]
private def blkGreenReach : CardDef :=
  fromOracle ["Green Archer Test", "{1}{G}", "Creature — Elf Archer", "2/2", "Reach"]
private def blkBlackFlyer : CardDef :=
  fromOracle ["Black Bat Test", "{1}{B}", "Creature — Bat", "2/2", "Flying"]
private def blkArtifactReach : CardDef :=
  fromOracle ["Clockwork Archer Test", "{2}", "Artifact Creature — Construct", "2/2", "Reach"]
private def blkBigBlack : CardDef :=
  fromOracle ["Big Zombie Test", "{3}{B}", "Creature — Zombie", "4/4"]
private def blkSmallBlack : CardDef :=
  fromOracle ["Small Zombie Test", "{B}", "Creature — Zombie", "1/1"]
private def blkSmallGreen : CardDef :=
  fromOracle ["Small Elf Test", "{G}", "Creature — Elf", "1/1"]
private def blkSmallArtifact : CardDef :=
  fromOracle ["Small Construct Test", "{1}", "Artifact Creature — Construct", "1/1"]
private def blkBlackShadow : CardDef :=
  fromOracle ["Dauthi Shade Test", "{1}{B}", "Creature — Dauthi", "2/2", "Shadow"]
private def blkWhiteShadow : CardDef :=
  fromOracle ["Soltari Shade Test", "{1}{W}", "Creature — Soltari", "2/2", "Shadow"]
private def blkArtifactShadow : CardDef :=
  fromOracle ["Shadow Automaton Test", "{2}", "Artifact Creature — Construct", "2/2", "Shadow"]

-- Combined-evasion and requirement attackers
private def atkFlyIntimidateB : CardDef :=
  fromOracle ["Night Shade Flyer Test", "{2}{B}", "Creature — Shade", "2/2", "Flying, intimidate"]
private def atkMenaceIntimidateB : CardDef :=
  fromOracle ["Dread Menace Test", "{2}{B}", "Creature — Demon", "3/3", "Menace, intimidate"]
private def atkSkulkIntimidateB : CardDef :=
  fromOracle ["Skulking Terror Test", "{2}{B}", "Creature — Horror", "2/2", "Skulk, intimidate"]
private def atkShadowIntimidateB : CardDef :=
  fromOracle ["Shadow Terror Test", "{2}{B}", "Creature — Shade", "2/2", "Shadow, intimidate"]
private def atkLureIntimidateB : CardDef :=
  fromOracle [
    "Lured Terror Test", "{2}{B}", "Creature — Horror", "2/2",
    "Intimidate",
    "Lured Terror Test must be blocked if able."
  ]
private def atkLureMenaceIntimidateB : CardDef :=
  fromOracle [
    "Lured Menace Terror Test", "{3}{B}", "Creature — Demon", "3/3",
    "Menace, intimidate",
    "Lured Menace Terror Test must be blocked if able."
  ]
private def intTestPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker Intimidate", "{3}{W}", "Legendary Planeswalker — Jace", "Loyalty: 4",
    "+1: You gain 1 life."
  ]

#guard
  -- 1a. AST identity, parsing, tag round-trip, non-cumulative (CR 702.13c), displayOrder, HasTextChange
  SimpleKeyword.ofName? "intimidate" == some (.mechanic .intimidate) &&
  SimpleKeyword.ofName? "INTIMIDATE" == some (.mechanic .intimidate) &&
  KeywordAbility.ofSimpleName? "Intimidate" == some Keyword.intimidate &&
  KeywordTag.ofOracle? "intimidate" == some (.simple (.mechanic .intimidate)) &&
  (KeywordTag.simple (.mechanic .intimidate)).oracleName == "intimidate" &&
  !Keyword.intimidate.isCumulative &&
  KeywordAbility.expand Keyword.intimidate == ExpandedKeyword.empty &&
  Keyword.intimidate.displayOrder < (KeywordAbility.ward (CostSpec.ofGeneric 1)).displayOrder &&
  HasTextChange.applyTextChanges #[.replaceColorWord .black .green] Keyword.intimidate == Keyword.intimidate &&
  -- Negative parse guards: parameterized/malformed forms do not parse as intimidate
  Parser.parseKeywordAbility "Intimidate 2" == none &&
  Parser.parseKeywordAbility "Intimidate foo" == none &&
  -- 1b. Parsed keyword presence
  intBlackSpirit.keywords == #[Keyword.intimidate] &&
  KeywordAbility.hasIntimidate intDuplicate.keywords &&
  intBlueDrake.keywords == #[Keyword.flying, Keyword.intimidate] &&
  intRedVampire.keywords == #[Keyword.haste, Keyword.intimidate] &&
  intGreenBeast.keywords == #[Keyword.intimidate, Keyword.trample] &&
  intDevoidStalker.keywords == #[Keyword.devoid, Keyword.intimidate] &&
  intDevoidStalker.colors.isColorless &&
  intRedIndicator.colors == ColorSet.singleton .red &&
  -- 1c. Canonical `renderFullOracle` structural `BEq CardDef` round-trips
  [intBlackSpirit, intWhiteKnight, intBlueDrake, intRedVampire, intGreenBeast,
   intDuplicate, intMultiUB, intColorlessEldrazi, intColorlessArtifact,
   intDevoidStalker, intRedIndicator, intGlobalLord, intEquipHood, intAuraCloak,
   intGrantSpell, intPumpGrantSpell, intTeamGrantSpell, intTokenSpell,
   intMaxSpeedCard, intSolvedCase, intInfinityCard, intBackupCard, intCloneCard,
   intPredicateLord, intPredicateDepGrant, intPredicateKill, intWithoutPredicate,
   intLoseSpell, intLoseAllSpell, intCantHaveRule, intCantHaveSpell, intShareKeywords,
   atkFlyIntimidateB, atkMenaceIntimidateB, atkSkulkIntimidateB,
   atkShadowIntimidateB, atkLureIntimidateB, atkLureMenaceIntimidateB].all intRoundtripOk &&
  -- 1d. `ColorSet.sharesColor` (CR 105.2c)
  (ColorSet.singleton .black).sharesColor (ColorSet.singleton .black) &&
  !(ColorSet.singleton .black).sharesColor (ColorSet.singleton .red) &&
  (ColorSet.ofList [.blue, .black]).sharesColor (ColorSet.singleton .blue) &&
  (ColorSet.ofList [.blue, .black]).sharesColor (ColorSet.ofList [.black, .red]) &&
  !(ColorSet.ofList [.blue, .black]).sharesColor (ColorSet.ofList [.red, .green]) &&
  !ColorSet.empty.sharesColor ColorSet.empty &&
  !ColorSet.empty.sharesColor (ColorSet.singleton .white) &&
  !(ColorSet.singleton .white).sharesColor ColorSet.empty

/-! ### 2. CR 702.13a–b Core Evasion Across All Colors, Multicolored, Colorless, Devoid, Face-Down & Indicators -/

/-- Place `attackerCard` for player 0 and all `blockerCards` for player 1, attack into
declare blockers, and check exact `canBlock` boolean vector + `declareBlockers` acceptance/rejection. -/
private def checkIntimidateMatrix (attackerCard : CardDef) (blockers : Array (CardDef × Bool)) : Bool := Id.run do
  let mut g := intMain
  g := addPermanent g attackerCard ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g attackerCard.name).id
  let mut blkIds : Array (ObjectId × Bool) := #[]
  for (bc, expect) in blockers do
    g := addPermanent g bc ⟨1⟩ ⟨1⟩
    blkIds := blkIds.push ((namedPermanent g bc.name).id, expect)
  let gBlk := intAttackIntoBlockers g #[atkId]
  let atkObj := gBlk.object! atkId
  for (bid, expect) in blkIds do
    let bObj := gBlk.object! bid
    if gBlk.canBlock bObj atkObj != expect then
      return false
    match gBlk.declareBlockers ⟨1⟩ #[(bid, atkId)] with
    | .ok _ => if !expect then return false
    | .error _ => if expect then return false
  return true

#guard
  -- 2a. All five monocolored attackers (W, U, B, R, G)
  checkIntimidateMatrix intWhiteKnight #[
    (blkWhite, true), (blkBlue, false), (blkBlack, false), (blkRed, false), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactBlue, true),
    (blkMultiWB, true), (blkMultiRG, false)
  ] &&
  checkIntimidateMatrix
    (fromOracle ["Blue Stalker Test", "{1}{U}", "Creature — Merfolk", "2/2", "Intimidate"]) #[
    (blkWhite, false), (blkBlue, true), (blkBlack, false), (blkRed, false), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactWhite, true),
    (blkMultiUG, true), (blkMultiRG, false)
  ] &&
  checkIntimidateMatrix intBlackSpirit #[
    (blkWhite, false), (blkBlue, false), (blkBlack, true), (blkRed, false), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactWhite, true),
    (blkMultiWB, true), (blkMultiRG, false)
  ] &&
  checkIntimidateMatrix intRedVampire #[
    (blkWhite, false), (blkBlue, false), (blkBlack, false), (blkRed, true), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactBlue, true),
    (blkMultiRG, true), (blkMultiWB, false)
  ] &&
  checkIntimidateMatrix intGreenBeast #[
    (blkWhite, false), (blkBlue, false), (blkBlack, false), (blkRed, false), (blkGreen, true),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactWhite, true),
    (blkMultiRG, true), (blkMultiUG, true), (blkMultiWB, false)
  ] &&
  -- 2b. Multicolored attacker (U/B): shares color with U, B, W/B, U/G; NOT W, R, G, R/G, colorless
  checkIntimidateMatrix intMultiUB #[
    (blkWhite, false), (blkBlue, true), (blkBlack, true), (blkRed, false), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactWhite, true),
    (blkMultiWB, true), (blkMultiUG, true), (blkMultiRG, false)
  ] &&
  -- 2c. Colorless attackers (CR 105.2c: colorless shares a color with nothing, not even colorless!)
  checkIntimidateMatrix intColorlessEldrazi #[
    (blkWhite, false), (blkBlue, false), (blkBlack, false), (blkRed, false), (blkGreen, false),
    (blkColorless, false), (blkArtifactColorless, true), (blkArtifactWhite, true), (blkArtifactBlue, true)
  ] &&
  checkIntimidateMatrix intColorlessArtifact #[
    (blkWhite, false), (blkBlack, false), (blkColorless, false),
    (blkArtifactColorless, true), (blkArtifactWhite, true)
  ] &&
  -- 2d. Devoid attacker (CR 702.114): mana cost has {B}, but Layer 5 makes it colorless!
  checkIntimidateMatrix intDevoidStalker #[
    (blkBlack, false), (blkMultiWB, false), (blkColorless, false),
    (blkArtifactColorless, true), (blkArtifactWhite, true)
  ] &&
  -- 2e. Color Indicator (CR 204): zero mana cost, red color indicator
  checkIntimidateMatrix intRedIndicator #[
    (blkRed, true), (blkMultiRG, true), (blkBlack, false), (blkColorless, false),
    (blkArtifactColorless, true), (blkArtifactBlue, true)
  ] &&
  -- 2e2. Colored artifact creature with intimidate can be blocked by same-color non-artifact OR any artifact
  checkIntimidateMatrix
    (fromOracle ["Brass Stalker Test", "{1}{W}", "Artifact Creature — Knight", "2/2", "Intimidate"]) #[
    (blkWhite, true), (blkMultiWB, true), (blkBlack, false), (blkColorless, false),
    (blkArtifactColorless, true), (blkArtifactBlue, true)
  ] &&
  -- 2e3. Intimidate does NOT restrict what a creature with intimidate CAN block (unlike Shadow)
  (let g0 := addPermanent (addPermanent intMain blkGreen ⟨0⟩ ⟨0⟩) intBlackSpirit ⟨1⟩ ⟨1⟩
   let gAtkId := (namedPermanent g0 "Green Guard Test").id
   let bBlkId := (namedPermanent g0 "Accursed Spirit Test").id
   let gBlk := intAttackIntoBlockers g0 #[gAtkId]
   gBlk.canBlock (gBlk.object! bBlkId) (gBlk.object! gAtkId) &&
   isExceptOk (gBlk.declareBlockers ⟨1⟩ #[(bBlkId, gAtkId)]))

-- 2f. Face-down 2/2 Morph/Manifest creature (CR 708.2a) granted intimidate is colorless
#guard
  let g0 := addPermanent intMain blkRed ⟨0⟩ ⟨0⟩
  let fdId := (namedPermanent g0 "Red Guard Test").id
  let g1 := addPermanent g0 blkRed ⟨1⟩ ⟨1⟩
  let oppRedId := (g1.permanentsOf ⟨1⟩)[0]!.id
  let g2 := addPermanent g1 blkColorless ⟨1⟩ ⟨1⟩
  let oppClId := (namedPermanent g2 "Colorless Guard Test").id
  let g3 := addPermanent g2 blkArtifactColorless ⟨1⟩ ⟨1⟩
  let oppArtId := (namedPermanent g3 "Iron Guard Test").id
  -- Turn attacker face down (colorless 2/2) AND grant intimidate in Layer 6
  let g4 := setFaceDown g3 fdId true
  let g5 := g4.createEffect
    (.layered (.objects #[fdId]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let gBlk := intAttackIntoBlockers g5 #[fdId]
  let atk := gBlk.object! fdId
  (gBlk.colors atk).isColorless &&
  gBlk.hasIntimidate atk &&
  !gBlk.canBlock (gBlk.object! oppRedId) atk &&
  !gBlk.canBlock (gBlk.object! oppClId) atk &&
  gBlk.canBlock (gBlk.object! oppArtId) atk

/-! ### 3. CR 702.13c Redundancy & Non-Cumulative Behavior -/

#guard
  -- (a) Printed single intimidate + static lord + temporary grant deduplicates in Layer 6 (`countSimple == 1`)
  let g0 := addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g0 "Accursed Spirit Test").id
  let g1 := addPermanent g0 intGlobalLord ⟨0⟩ ⟨0⟩
  let g2 := g1.createEffect
    (.layered (.objects #[id]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let countMerged := KeywordAbility.countSimple (g2.currentKeywords (g2.object! id)) (.mechanic .intimidate)
  -- Removing intimidate in Layer 6 after all earlier grants removes it cleanly
  let g3 := g2.createEffect
    (.layered (.objects #[id]) (.abilities {} (.loseKeywords #[Keyword.intimidate])) .untilEndOfTurn)
  -- (b) Printed duplicate `"Intimidate, intimidate"` is also removed cleanly by a single `loseKeywords`
  let d0 := addPermanent intMain intDuplicate ⟨0⟩ ⟨0⟩
  let dId := (namedPermanent d0 "Double Intimidate Test").id
  let d1 := d0.createEffect
    (.layered (.objects #[dId]) (.abilities {} (.loseKeywords #[Keyword.intimidate])) .untilEndOfTurn)
  -- (c) `CardDef.withKeyword` deduplicates non-cumulative `Keyword.intimidate`
  let dedupCard := (intBlackSpirit.withKeyword Keyword.intimidate)
  countMerged == 1 &&
  g2.hasIntimidate (g2.object! id) &&
  !g3.hasIntimidate (g3.object! id) &&
  d0.hasIntimidate (d0.object! dId) &&
  !d1.hasIntimidate (d1.object! dId) &&
  dedupCard.keywords == #[Keyword.intimidate]

/-! ### 4. CR 509 Combat, CR 509.1c Requirements, CR 509.1h Already-Blocked, Combined Evasions, Planeswalkers & 2HG -/

-- 4a. Unblocked intimidate attacker deals combat damage; legal artifact block trades in combat
#guard
  let g0 := addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Accursed Spirit Test").id
  let g1 := addPermanent g0 blkGreen ⟨1⟩ ⟨1⟩
  let greenId := (namedPermanent g1 "Green Guard Test").id
  let g2 := addPermanent g1 blkArtifactColorless ⟨1⟩ ⟨1⟩
  let artId := (namedPermanent g2 "Iron Guard Test").id
  let gBlk := intAttackIntoBlockers g2 #[atkId]
  let illegalRejected := isExceptErr (gBlk.declareBlockers ⟨1⟩ #[(greenId, atkId)])
  let gUnblocked := intFinishCombat gBlk #[]
  let unblockedDmgOk := (gUnblocked.player ⟨1⟩).life == 17
  let gBlocked := intFinishCombat gBlk #[(artId, atkId)]
  let blockedTradeOk :=
    (gBlocked.player ⟨1⟩).life == 20 &&
    !onBattlefield gBlocked "Accursed Spirit Test" &&
    !onBattlefield gBlocked "Iron Guard Test"
  illegalRejected && unblockedDmgOk && blockedTradeOk

-- 4b. CR 509.1h: gaining intimidate, changing color, or removing artifact from the blocker
-- AFTER blockers are declared does NOT un-block an already-blocked creature!
#guard
  -- (i) Gaining intimidate after being legally blocked by an off-color non-artifact creature
  let g0 := addPermanent intMain blkBlack ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Black Guard Test").id
  let g1 := addPermanent g0 blkGreen ⟨1⟩ ⟨1⟩
  let blkId := (namedPermanent g1 "Green Guard Test").id
  let gBlk := intAttackIntoBlockers g1 #[atkId]
  let gAfterBlk := mustApply gBlk ⟨1⟩ (.declareBlockers #[(blkId, atkId)])
  let gMid := gAfterBlk.createEffect
    (.layered (.objects #[atkId]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let gDone := skipTo gMid .postcombatMain 120
  let gainAfterOk :=
    gMid.hasIntimidate (gMid.object! atkId) &&
    (gMid.object! atkId).status.blocked &&
    (gDone.player ⟨1⟩).life == 20 &&
    !onBattlefield gDone "Black Guard Test" &&
    !onBattlefield gDone "Green Guard Test"
  -- (ii) Attacker with intimidate blocked by a colored artifact creature, then artifact type stripped
  -- and attacker color changed in Layer 4/5: remains blocked!
  let h0 := addPermanent (addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩) blkArtifactWhite ⟨1⟩ ⟨1⟩
  let hAtk := (namedPermanent h0 "Accursed Spirit Test").id
  let hBlk := (namedPermanent h0 "Brass Knight Test").id
  let hAfter := mustApply (intAttackIntoBlockers h0 #[hAtk]) ⟨1⟩ (.declareBlockers #[(hBlk, hAtk)])
  let hShifted := hAfter.createEffect
    (.layered (.objects #[hBlk]) (.types .set #[.creature] #[] #[]) .untilEndOfTurn)
    |>.createEffect
    (.layered (.objects #[hAtk]) (.colors .set (ColorSet.singleton .green)) .untilEndOfTurn)
  let hDone := skipTo hShifted .postcombatMain 120
  let shiftAfterOk :=
    (hShifted.object! hAtk).status.blocked &&
    (hDone.player ⟨1⟩).life == 20 &&
    !onBattlefield hDone "Accursed Spirit Test" &&
    !onBattlefield hDone "Brass Knight Test"
  gainAfterOk && shiftAfterOk

-- 4c. CR 509.1c: "must be blocked if able" respects intimidate (and menace + intimidate)
#guard
  -- Case 1: Only ineligible (off-color non-artifact) blocker → 0 requirements obeyable, `#[]` legal
  let g0 := addPermanent intMain atkLureIntimidateB ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Lured Terror Test").id
  let g1 := addPermanent g0 blkGreen ⟨1⟩ ⟨1⟩
  let gBlk1 := intAttackIntoBlockers g1 #[atkId]
  let case1Ok :=
    (gBlk1.optimalMustBlockAssignments ⟨1⟩).1 == 0 &&
    isExceptOk (gBlk1.declareBlockers ⟨1⟩ #[])
  -- Case 2: Add an eligible artifact blocker → 1 requirement obeyable, `#[]` rejected, artifact block accepted
  let g2 := addPermanent g1 blkArtifactColorless ⟨1⟩ ⟨1⟩
  let artId := (namedPermanent g2 "Iron Guard Test").id
  let gBlk2 := intAttackIntoBlockers g2 #[atkId]
  let case2Ok :=
    (gBlk2.optimalMustBlockAssignments ⟨1⟩).1 == 1 &&
    isExceptErr (gBlk2.declareBlockers ⟨1⟩ #[]) &&
    isExceptOk (gBlk2.declareBlockers ⟨1⟩ #[(artId, atkId)])
  -- Case 3: Menace + Intimidate + must be blocked if able:
  -- With 1 black + 1 green non-artifact → only 1 legal blocker, menace needs 2 → 0 obeyable!
  let m0 := addPermanent intMain atkLureMenaceIntimidateB ⟨0⟩ ⟨0⟩
  let mAtkId := (namedPermanent m0 "Lured Menace Terror Test").id
  let m1 := addPermanent (addPermanent m0 blkBlack ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩
  let mBlkId := (namedPermanent m1 "Black Guard Test").id
  let mBlk1 := intAttackIntoBlockers m1 #[mAtkId]
  let case3aOk :=
    (mBlk1.optimalMustBlockAssignments ⟨1⟩).1 == 0 &&
    isExceptOk (mBlk1.declareBlockers ⟨1⟩ #[])
  -- Add a colorless artifact creature → now 2 legal blockers (black + artifact), menace satisfied, BOTH required!
  let m2 := addPermanent m1 blkArtifactColorless ⟨1⟩ ⟨1⟩
  let mArtId := (namedPermanent m2 "Iron Guard Test").id
  let mBlk2 := intAttackIntoBlockers m2 #[mAtkId]
  let case3bOk :=
    (mBlk2.optimalMustBlockAssignments ⟨1⟩).1 == 1 &&
    isExceptErr (mBlk2.declareBlockers ⟨1⟩ #[]) &&
    isExceptErr (mBlk2.declareBlockers ⟨1⟩ #[(mBlkId, mAtkId)]) &&
    isExceptOk (mBlk2.declareBlockers ⟨1⟩ #[(mBlkId, mAtkId), (mArtId, mAtkId)])
  case1Ok && case2Ok && case3aOk && case3bOk

-- 4d. Combined evasions: Flying+Intimidate, Menace+Intimidate, Skulk+Intimidate, Shadow+Intimidate
#guard
  -- Flying + Intimidate (black)
  let flyOk := checkIntimidateMatrix atkFlyIntimidateB #[
    (blkGreenReach, false), (blkBlack, false), (blkArtifactColorless, false),
    (blkBlackFlyer, true), (blkArtifactReach, true)
  ]
  -- Menace + Intimidate (black): needs >= 2 legal blockers
  let mg0 := addPermanent intMain atkMenaceIntimidateB ⟨0⟩ ⟨0⟩
  let matk := (namedPermanent mg0 "Dread Menace Test").id
  let mg1 := addPermanent (addPermanent (addPermanent mg0 blkBlack ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩) blkArtifactColorless ⟨1⟩ ⟨1⟩
  let mB := (namedPermanent mg1 "Black Guard Test").id
  let mG := (namedPermanent mg1 "Green Guard Test").id
  let mA := (namedPermanent mg1 "Iron Guard Test").id
  let mgBlk := intAttackIntoBlockers mg1 #[matk]
  let menaceOk :=
    isExceptErr (mgBlk.declareBlockers ⟨1⟩ #[(mB, matk)]) &&
    isExceptErr (mgBlk.declareBlockers ⟨1⟩ #[(mB, matk), (mG, matk)]) &&
    isExceptOk (mgBlk.declareBlockers ⟨1⟩ #[(mB, matk), (mA, matk)])
  -- Skulk + Intimidate (2/2 black)
  let skulkOk := checkIntimidateMatrix atkSkulkIntimidateB #[
    (blkBigBlack, false), (blkSmallGreen, false),
    (blkSmallBlack, true), (blkBlack, true), (blkSmallArtifact, true)
  ]
  -- Shadow + Intimidate (black)
  let shadowOk := checkIntimidateMatrix atkShadowIntimidateB #[
    (blkBlack, false), (blkWhiteShadow, false), (blkArtifactColorless, false),
    (blkBlackShadow, true), (blkArtifactShadow, true)
  ]
  flyOk && menaceOk && skulkOk && shadowOk

-- 4e. Attacking a Planeswalker with intimidate (CR 509.1b / 702.13b)
#guard
  let g0 := addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Accursed Spirit Test").id
  let g1 := FraRulingTests.enterPermanent g0 intTestPlaneswalker ⟨1⟩
  let pwId := (namedPermanent g1 "Test Walker Intimidate").id
  let g2 := addPermanent (addPermanent (addPermanent g1 blkGreen ⟨1⟩ ⟨1⟩) blkBlack ⟨1⟩ ⟨1⟩) blkArtifactColorless ⟨1⟩ ⟨1⟩
  let greenId := (namedPermanent g2 "Green Guard Test").id
  let blackId := (namedPermanent g2 "Black Guard Test").id
  let artId := (namedPermanent g2 "Iron Guard Test").id
  let gBlk := intAttackIntoBlockers g2 #[atkId] (pwId? := some pwId)
  let rejectGreen := isExceptErr (gBlk.declareBlockers ⟨1⟩ #[(greenId, atkId)])
  let acceptBlack := isExceptOk (gBlk.declareBlockers ⟨1⟩ #[(blackId, atkId)])
  let acceptArt := isExceptOk (gBlk.declareBlockers ⟨1⟩ #[(artId, atkId)])
  let gUnblk := intFinishCombat gBlk #[]
  let pwDamaged := (gUnblk.object! pwId).status.counterCount .loyalty == 1
  rejectGreen && acceptBlack && acceptArt && pwDamaged

-- 4f. Two-Headed Giant (CR 810.7) joint blocking respects intimidate across teammates
#guard
  let g0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g0.activePlayer
  let oppTeam := g0.livingPlayers.filter fun pl => pl.id != p0 && !g0.areTeammates p0 pl.id
  let oppA := oppTeam[0]!.id
  let oppB := oppTeam[1]!.id
  let g1 := addPermanent g0 intBlackSpirit p0 p0
  let atkId := (namedPermanent g1 "Accursed Spirit Test").id
  -- Put blockers on teammate `oppB` while attacking `oppA`
  let g2 := addPermanent g1 blkGreen oppB oppB
  let greenId := (namedPermanent g2 "Green Guard Test").id
  let g3 := addPermanent g2 blkBlack oppB oppB
  let blackId := (namedPermanent g3 "Black Guard Test").id
  let g4 := addPermanent g3 blkArtifactColorless oppB oppB
  let artId := (namedPermanent g4 "Iron Guard Test").id
  let gAtk := skipToPending g4 .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk p0 (.declareAttackers #[atkId] (defender := some oppA))) .declareBlockers 40
  let atk := gBlk.object! atkId
  let bp := gBlk.currentBlockersPlayer
  !gBlk.canBlock (gBlk.object! greenId) atk &&
  gBlk.canBlock (gBlk.object! blackId) atk &&
  gBlk.canBlock (gBlk.object! artId) atk &&
  isExceptErr (gBlk.declareBlockers bp #[(greenId, atkId)]) &&
  isExceptOk (gBlk.declareBlockers bp #[(blackId, atkId)]) &&
  isExceptOk (gBlk.declareBlockers bp #[(artId, atkId)])

/-! ### 5. CR 613 Layers 1a, 3, 4, 5, and 6 (Copies, Text, Types, Colors, Grants, Removals, Timestamps, Dependencies) -/

-- 5a. Layer 1a Copy (CR 707): Clone copies printed intimidate + color; copy-over with new color; temp Layer 6 grant NOT copied
#guard
  let g0 := addPermanent (addToHand (intEveryColor intMain ⟨0⟩ 8) intCloneCard ⟨0⟩) intRedVampire ⟨0⟩ ⟨0⟩
  let srcId := (namedPermanent g0 "Heirs of Stromkirk Test").id
  let g1 := addPermanent (addPermanent (addPermanent g0 blkRed ⟨1⟩ ⟨1⟩) blkBlue ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩
  let oppRedId := (namedPermanent g1 "Red Guard Test").id
  let oppBlueId := (namedPermanent g1 "Blue Guard Test").id
  let oppGreenId := (namedPermanent g1 "Green Guard Test").id
  let cloneHandId := (handCardNamed g1 ⟨0⟩ "Intimidate Clone Test").id
  let gCast := mustApply (mustApply g1 ⟨0⟩ (.cast cloneHandId)) ⟨0⟩ .pay
  let gPrompt := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gEntered : Game :=
    match gPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some srcId) with
      | some cid => Idle.settle (mustApply gPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gPrompt 20
    | _ => Idle.settle gPrompt 20
  let clonePerm? := gEntered.battlefield.find? fun o => o.id != srcId && gEntered.name o == "Heirs of Stromkirk Test"
  let directCopyOk :=
    match clonePerm? with
    | none => false
    | some cl =>
      -- Copied `Haste, intimidate` so clone can attack immediately!
      let gCopyBlk := intAttackIntoBlockers gEntered #[cl.id]
      gCopyBlk.hasIntimidate (gCopyBlk.object! cl.id) &&
      gCopyBlk.canBlock (gCopyBlk.object! oppRedId) (gCopyBlk.object! cl.id) &&
      !gCopyBlk.canBlock (gCopyBlk.object! oppBlueId) (gCopyBlk.object! cl.id) &&
      !gCopyBlk.canBlock (gCopyBlk.object! oppGreenId) (gCopyBlk.object! cl.id)
  -- Copy effect with color exception ("except it's blue")
  let gBc0 := addPermanent g1 blkGreen ⟨0⟩ ⟨0⟩
  let bcId := ((gBc0.permanentsOf ⟨0⟩).find? (·.name == "Green Guard Test")).get!.id
  let blueVampire : CardDef := { intRedVampire with colorIndicator := some (ColorSet.singleton .blue), manaCost := ManaCost.empty }
  let gBlueCopy := gBc0.createEffect (.layered (.objects #[bcId]) (.copy blueVampire) .indefinite)
  let gBlueBlk := intAttackIntoBlockers gBlueCopy #[bcId]
  let blueCopyOk :=
    gBlueBlk.hasIntimidate (gBlueBlk.object! bcId) &&
    !gBlueBlk.canBlock (gBlueBlk.object! oppRedId) (gBlueBlk.object! bcId) &&
    gBlueBlk.canBlock (gBlueBlk.object! oppBlueId) (gBlueBlk.object! bcId)
  -- Clone copying a vanilla creature that only has a temporary Layer 6 intimidate grant does NOT copy intimidate
  let gTemp0 := addPermanent (addToHand (intEveryColor intMain ⟨0⟩ 8) intCloneCard ⟨0⟩) blkRed ⟨0⟩ ⟨0⟩
  let tempSrcId := (namedPermanent gTemp0 "Red Guard Test").id
  let gTemp1 := gTemp0.createEffect
    (.layered (.objects #[tempSrcId]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let tempCloneHand := (handCardNamed gTemp1 ⟨0⟩ "Intimidate Clone Test").id
  let gTempCast := mustApply (mustApply gTemp1 ⟨0⟩ (.cast tempCloneHand)) ⟨0⟩ .pay
  let gTempPrompt := mustApply (mustApply gTempCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTempEnt : Game :=
    match gTempPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some tempSrcId) with
      | some cid => Idle.settle (mustApply gTempPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gTempPrompt 20
    | _ => Idle.settle gTempPrompt 20
  let tempClone? := gTempEnt.battlefield.find? fun o => o.id != tempSrcId && gTempEnt.name o == "Red Guard Test"
  let tempNotCopiedOk :=
    gTempEnt.hasIntimidate (gTempEnt.object! tempSrcId) &&
    match tempClone? with
    | some cl => !gTempEnt.hasIntimidate cl
    | none => false
  directCopyOk && blueCopyOk && tempNotCopiedOk

-- 5b. Layer 3 text-change immunity (CR 612.2)
#guard
  let g0 := addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Accursed Spirit Test").id
  let g1 := addPermanent (addPermanent g0 blkBlack ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩
  let blkBId := (namedPermanent g1 "Black Guard Test").id
  let blkGId := (namedPermanent g1 "Green Guard Test").id
  let gText := g1.createEffect
    (.layered (.objects #[atkId]) (.text (.replaceColorWord .black .green)) .untilEndOfTurn)
  let gBlk := intAttackIntoBlockers gText #[atkId]
  let atk := gBlk.object! atkId
  gBlk.hasIntimidate atk &&
  gBlk.canBlock (gBlk.object! blkBId) atk &&
  !gBlk.canBlock (gBlk.object! blkGId) atk

-- 5c. Layer 4 type changes (CR 613.1d): non-artifact becoming artifact CAN block; artifact losing artifact CANNOT block
#guard
  let g0 := addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Accursed Spirit Test").id
  let g1 := addPermanent (addPermanent g0 blkGreen ⟨1⟩ ⟨1⟩) blkArtifactWhite ⟨1⟩ ⟨1⟩
  let greenId := (namedPermanent g1 "Green Guard Test").id
  let artWId := (namedPermanent g1 "Brass Knight Test").id
  -- Make green non-artifact into an artifact in Layer 4, and strip artifact from white artifact creature
  let g2 := g1.createEffect
    (.layered (.objects #[greenId]) (.types .add #[.artifact] #[] #[]) .untilEndOfTurn)
  let g3 := g2.createEffect
    (.layered (.objects #[artWId]) (.types .set #[.creature] #[] #[]) .untilEndOfTurn)
  let gBlk := intAttackIntoBlockers g3 #[atkId]
  let atk := gBlk.object! atkId
  gBlk.isArtifact (gBlk.object! greenId) &&
  !gBlk.isArtifact (gBlk.object! artWId) &&
  gBlk.canBlock (gBlk.object! greenId) atk &&
  !gBlk.canBlock (gBlk.object! artWId) atk

-- 5d. Layer 5 color changes (CR 613.1e) on both attacker and blocker
#guard
  let g0 := addPermanent intMain intRedVampire ⟨0⟩ ⟨0⟩
  let atkId := (namedPermanent g0 "Heirs of Stromkirk Test").id
  let g1 := addPermanent (addPermanent (addPermanent g0 blkRed ⟨1⟩ ⟨1⟩) blkBlue ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩
  let rId := (namedPermanent g1 "Red Guard Test").id
  let uId := (namedPermanent g1 "Blue Guard Test").id
  let gId := (namedPermanent g1 "Green Guard Test").id
  -- Attacker becomes blue in Layer 5 → blue blocks, red cannot
  let gAtkBlue := g1.createEffect
    (.layered (.objects #[atkId]) (.colors .set (ColorSet.singleton .blue)) .untilEndOfTurn)
  let gBlk1 := intAttackIntoBlockers gAtkBlue #[atkId]
  let atkBlueOk :=
    !gBlk1.canBlock (gBlk1.object! rId) (gBlk1.object! atkId) &&
    gBlk1.canBlock (gBlk1.object! uId) (gBlk1.object! atkId) &&
    !gBlk1.canBlock (gBlk1.object! gId) (gBlk1.object! atkId)
  -- Attacker becomes colorless in Layer 5 → neither red nor blue nor green can block
  let gAtkCl := g1.createEffect
    (.layered (.objects #[atkId]) (.colors .set ColorSet.empty) .untilEndOfTurn)
  let gBlk2 := intAttackIntoBlockers gAtkCl #[atkId]
  let atkColorlessOk :=
    !gBlk2.canBlock (gBlk2.object! rId) (gBlk2.object! atkId) &&
    !gBlk2.canBlock (gBlk2.object! uId) (gBlk2.object! atkId) &&
    !gBlk2.canBlock (gBlk2.object! gId) (gBlk2.object! atkId)
  -- Blocker green becomes red in Layer 5, and blocker red becomes colorless → green blocks, red cannot
  let gBlkShift := g1.createEffect
    (.layered (.objects #[gId]) (.colors .set (ColorSet.singleton .red)) .untilEndOfTurn)
    |>.createEffect
    (.layered (.objects #[rId]) (.colors .set ColorSet.empty) .untilEndOfTurn)
  let gBlk3 := intAttackIntoBlockers gBlkShift #[atkId]
  let blkShiftOk :=
    !gBlk3.canBlock (gBlk3.object! rId) (gBlk3.object! atkId) &&
    gBlk3.canBlock (gBlk3.object! gId) (gBlk3.object! atkId)
  atkBlueOk && atkColorlessOk && blkShiftOk

-- 5e. Layer 6 grants: global static, Equipment, Aura, Emblem, Max speed, Solved, ∞, Backup, temp spell & expiry, token, shared keywords
#guard
  -- (i) Global static (`Creatures you control have intimidate`)
  let gs0 := addPermanent (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) intGlobalLord ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩
  let gsAtk := (namedPermanent gs0 "Red Guard Test").id
  let gsBlk := (namedPermanent gs0 "Green Guard Test").id
  let gsCbt := intAttackIntoBlockers gs0 #[gsAtk]
  let globalOk := gsCbt.hasIntimidate (gsCbt.object! gsAtk) && !gsCbt.canBlock (gsCbt.object! gsBlk) (gsCbt.object! gsAtk)
  -- (ii) Equipment (`Executioner's Hood Test`: equip onto red creature)
  let eq0 := intEveryColor (addPermanent (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) intEquipHood ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let eqHost := (namedPermanent eq0 "Red Guard Test").id
  let eqId := (namedPermanent eq0 "Executioner's Hood Test").id
  let eqBlk := (namedPermanent eq0 "Green Guard Test").id
  let eq1 := Idle.settle (mustApply (mustApply (mustApply eq0 ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent eqHost))) ⟨0⟩ .pay) 20
  let eqCbt := intAttackIntoBlockers eq1 #[eqHost]
  let equipOk := eqCbt.hasIntimidate (eqCbt.object! eqHost) && !eqCbt.canBlock (eqCbt.object! eqBlk) (eqCbt.object! eqHost)
  -- (iii) Aura (`Shadow Cloak Test`: attached to red creature)
  let au0 := addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩
  let auHost := namedPermanent au0 "Red Guard Test"
  let auBlk := (namedPermanent au0 "Green Guard Test").id
  let au1 := addAttachedAura au0 intAuraCloak auHost ⟨0⟩ ⟨0⟩
  let auCbt := intAttackIntoBlockers au1 #[auHost.id]
  let auraOk := auCbt.hasIntimidate (auCbt.object! auHost.id) && !auCbt.canBlock (auCbt.object! auBlk) (auCbt.object! auHost.id)
  -- (iv) Command-zone Emblem static grant
  let emblemDef : CardDef := {
    name := "Dread Emblem"
    types := #[]
    staticAbilities := intGlobalLord.staticAbilities
  }
  let em0 := (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩).createCommandObject ⟨0⟩ emblemDef
  let emAtk := (namedPermanent em0 "Red Guard Test").id
  let emBlk := (namedPermanent em0 "Green Guard Test").id
  let emCbt := intAttackIntoBlockers em0 #[emAtk]
  let emblemOk := emCbt.hasIntimidate (emCbt.object! emAtk) && !emCbt.canBlock (emCbt.object! emBlk) (emCbt.object! emAtk)
  -- (v) Mechanic labels: `Max speed —`, `Solved —`, `∞ —`
  let ms0 := addPermanent intMain intMaxSpeedCard ⟨0⟩ ⟨0⟩
  let msId := (namedPermanent ms0 "Speed Stalker Test").id
  let ms3 := ms0.record (GameEvent.speedSet ms0.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let ms4 := ms0.record (GameEvent.speedSet ms0.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let maxSpeedOk := !ms3.hasIntimidate (ms3.object! msId) && ms4.hasIntimidate (ms4.object! msId)
  let sv0 := addPermanent (addPermanent intMain intSolvedCase ⟨0⟩ ⟨0⟩) blkRed ⟨0⟩ ⟨0⟩
  let svCase := (namedPermanent sv0 "Case of the Dread Shadow Test").id
  let svCreat := (namedPermanent sv0 "Red Guard Test").id
  let sv1 := sv0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some svCase)
  let solvedOk := !sv0.hasIntimidate (sv0.object! svCreat) && sv1.hasIntimidate (sv1.object! svCreat)
  let inf0 := addPermanent intMain intInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent inf0 "Infinity Stalker Test").id
  let inf1 := inf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk := !inf0.hasIntimidate (inf0.object! infId) && inf1.hasIntimidate (inf1.object! infId)
  -- (vi) Backup (`Backup 1` + `Intimidate`): grants intimidate to another target creature until EOT
  let bk0 := addToHand (intEveryColor (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) intBackupCard ⟨0⟩
  let bkAlly := (namedPermanent bk0 "Red Guard Test").id
  let bkOpp := (namedPermanent bk0 "Green Guard Test").id
  let bkCardId := (handCardNamed bk0 ⟨0⟩ "Backup Stalker Test").id
  let bkCast := mustApply (mustApply bk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let bkEtb := mustApply (mustApply bkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let bkResolved :=
    match bkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply bkEtb p (.target (.permanent bkAlly))) 20
    | _ => Idle.settle bkEtb 20
  let bkCbt := intAttackIntoBlockers bkResolved #[bkAlly]
  let backupOk :=
    bkResolved.hasIntimidate (bkResolved.object! bkAlly) &&
    (bkResolved.object! bkAlly).status.plusOnePlusOne == 1 &&
    !bkCbt.canBlock (bkCbt.object! bkOpp) (bkCbt.object! bkAlly)
  -- (vii) Temporary spell grant (`Terrifying Surge Test`) + cleanup expiry
  let sp0 := addToHand (intEveryColor (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) intGrantSpell ⟨0⟩
  let spAtk := (namedPermanent sp0 "Red Guard Test").id
  let spBlk := (namedPermanent sp0 "Green Guard Test").id
  let spCardId := (handCardNamed sp0 ⟨0⟩ "Terrifying Surge Test").id
  let sp2 := Idle.settle (mustApply (proposeTargeted sp0 ⟨0⟩ spCardId (.permanent spAtk)) ⟨0⟩ .pay) 20
  let spCbt := intAttackIntoBlockers sp2 #[spAtk]
  let spNext := intNextMainOf sp2 ⟨0⟩
  let tempSpellOk :=
    sp2.hasIntimidate (sp2.object! spAtk) &&
    !spCbt.canBlock (spCbt.object! spBlk) (spCbt.object! spAtk) &&
    !spNext.hasIntimidate (spNext.object! spAtk)
  -- (viii) Token creation with intimidate (`Summon Intimidator Test`)
  let tk0 := addToHand (intEveryColor (addPermanent (addPermanent intMain blkGreen ⟨1⟩ ⟨1⟩) blkBlack ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) intTokenSpell ⟨0⟩
  let tkGreen := (namedPermanent tk0 "Green Guard Test").id
  let tkBlack := (namedPermanent tk0 "Black Guard Test").id
  let tkSpellId := (handCardNamed tk0 ⟨0⟩ "Summon Intimidator Test").id
  let tk2 := Idle.settle (mustApply (mustApply tk0 ⟨0⟩ (.cast tkSpellId)) ⟨0⟩ .pay) 20
  let tkObj? := tk2.battlefield.find? fun o => o.printed.isToken && tk2.hasSubtype o .zombie
  let tokenOk :=
    match tkObj? with
    | none => false
    | some z =>
      let tk3 := tk2.createEffect
        (.layered (.objects #[z.id]) (.abilities { keywords := #[Keyword.haste] } .none) .untilEndOfTurn)
      let tkCbt := intAttackIntoBlockers tk3 #[z.id]
      let zAtk := tkCbt.object! z.id
      tkCbt.hasIntimidate zAtk &&
      (tkCbt.colors zAtk) == ColorSet.singleton .black &&
      !tkCbt.canBlock (tkCbt.object! tkGreen) zAtk &&
      tkCbt.canBlock (tkCbt.object! tkBlack) zAtk
  -- (ix) Shared keywords (`Concerted Terror Test`: upkeep trigger shares intimidate)
  let sh0 := addPermanent (addPermanent (addPermanent intMain intShareKeywords ⟨0⟩ ⟨0⟩) intBlackSpirit ⟨0⟩ ⟨0⟩) blkRed ⟨0⟩ ⟨0⟩
  let shRed := (namedPermanent sh0 "Red Guard Test").id
  let shNext := intNextMainOf sh0 ⟨0⟩
  let shareOk :=
    !sh0.hasIntimidate (sh0.object! shRed) &&
    shNext.hasIntimidate (shNext.object! shRed)
  globalOk && equipOk && auraOk && emblemOk && maxSpeedOk && solvedOk && infinityOk &&
    backupOk && tempSpellOk && tokenOk && shareOk

-- 5f. Layer 6 removals, CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies & predicates
#guard
  -- (i) `loseKeywords` & `loseAllAbilities` allow off-color blockers again
  let r0 := intEveryColor (addPermanent (addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let rAtk := (namedPermanent r0 "Accursed Spirit Test").id
  let rBlk := (namedPermanent r0 "Green Guard Test").id
  let r1 := addToHand r0 intLoseSpell ⟨0⟩
  let loseId := (handCardNamed r1 ⟨0⟩ "Calm Nerves Test").id
  let r2 := Idle.settle (mustApply (proposeTargeted r1 ⟨0⟩ loseId (.permanent rAtk)) ⟨0⟩ .pay) 20
  let rCbt := intAttackIntoBlockers r2 #[rAtk]
  let loseKwOk := !r2.hasIntimidate (r2.object! rAtk) && rCbt.canBlock (rCbt.object! rBlk) (rCbt.object! rAtk)
  let la1 := addToHand r0 intLoseAllSpell ⟨0⟩
  let laId := (handCardNamed la1 ⟨0⟩ "Humble Wave Test").id
  let la2 := Idle.settle (mustApply (proposeTargeted la1 ⟨0⟩ laId (.permanent rAtk)) ⟨0⟩ .pay) 20
  let laCbt := intAttackIntoBlockers la2 #[rAtk]
  let loseAllOk := !la2.hasIntimidate (la2.object! rAtk) && laCbt.canBlock (laCbt.object! rBlk) (laCbt.object! rAtk)
  -- (ii) CR 613.7a timestamps: lose-all THEN grant intimidate → has intimidate; grant THEN lose intimidate → no intimidate
  let tsA := la2.createEffect
    (.layered (.objects #[rAtk]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let tsB := r0.createEffect
    (.layered (.objects #[rAtk]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
    |>.createEffect
    (.layered (.objects #[rAtk]) (.abilities {} (.loseKeywords #[Keyword.intimidate])) .untilEndOfTurn)
  let timestampsOk := tsA.hasIntimidate (tsA.object! rAtk) && !tsB.hasIntimidate (tsB.object! rAtk)
  -- (iii) CR 101.2 `cantHaveKeywords`: static and one-shot spell forms suppress both printed and
  -- later-timestamped granted intimidate (and the one-shot spell expires at cleanup)
  let ch0 := addPermanent (addPermanent (addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩) intCantHaveRule ⟨1⟩ ⟨1⟩) blkGreen ⟨1⟩ ⟨1⟩
  let chAtk := (namedPermanent ch0 "Accursed Spirit Test").id
  let chBlk := (namedPermanent ch0 "Green Guard Test").id
  let chRegrant := ch0.createEffect
    (.layered (.objects #[chAtk]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let chCbt := intAttackIntoBlockers chRegrant #[chAtk]
  let chSp0 := addToHand (intEveryColor (addPermanent (addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) ⟨1⟩ 4) intCantHaveSpell ⟨1⟩
  let chSpAtk := (namedPermanent chSp0 "Accursed Spirit Test").id
  let chSpId := (handCardNamed chSp0 ⟨1⟩ "Arcane Fearless Test").id
  let chSp1 := mustApply chSp0 ⟨0⟩ .pass
  let chSp2 := Idle.settle (mustApply (mustApply chSp1 ⟨1⟩ (.cast chSpId)) ⟨1⟩ .pay) 20
  let chSpRegrant := chSp2.createEffect
    (.layered (.objects #[chSpAtk]) (.abilities { keywords := #[Keyword.intimidate] } .none) .untilEndOfTurn)
  let chSpNext := intNextMainOf chSp2 ⟨0⟩
  let cantHaveOk :=
    !ch0.hasIntimidate (ch0.object! chAtk) &&
    !chRegrant.hasIntimidate (chRegrant.object! chAtk) &&
    chCbt.canBlock (chCbt.object! chBlk) (chCbt.object! chAtk) &&
    !chSp2.hasIntimidate (chSp2.object! chSpAtk) &&
    !chSpRegrant.hasIntimidate (chSpRegrant.object! chSpAtk) &&
    chSpNext.hasIntimidate (chSpNext.object! chSpAtk)
  -- (iv) CR 613.8 Layer 6 dependency: earlier "Creatures with intimidate have lifelink"
  -- depends on later "Creatures you control have intimidate"!
  let dp0 := addPermanent intMain intPredicateDepGrant ⟨0⟩ ⟨0⟩
  let dp1 := addPermanent dp0 blkRed ⟨0⟩ ⟨0⟩
  let dpRed := (namedPermanent dp1 "Red Guard Test").id
  let dp2 := addPermanent dp1 intGlobalLord ⟨0⟩ ⟨0⟩
  let depOk :=
    !dp1.hasIntimidate (dp1.object! dpRed) &&
    !dp1.hasLifelink (dp1.object! dpRed) &&
    dp2.hasIntimidate (dp2.object! dpRed) &&
    dp2.hasLifelink (dp2.object! dpRed)
  -- (v) Keyword predicates: lord pump, targeted destroy, "without intimidate can't block", and off-battlefield graveyard query
  let pr0 := addToHand (intEveryColor (addPermanent (addPermanent (addPermanent intMain intBlackSpirit ⟨0⟩ ⟨0⟩) intPredicateLord ⟨0⟩ ⟨0⟩) blkRed ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) intPredicateKill ⟨0⟩
  let prInt := (namedPermanent pr0 "Accursed Spirit Test").id
  let prVan := (namedPermanent pr0 "Red Guard Test").id
  let killId := (handCardNamed pr0 ⟨0⟩ "Slay Intimidator Test").id
  let lordPumpOk :=
    pr0.power (pr0.object! prInt) == 4 && pr0.toughness (pr0.object! prInt) == 3 &&
    pr0.power (pr0.object! prVan) == 2 && pr0.toughness (pr0.object! prVan) == 2
  let prProposed := mustApply pr0 ⟨0⟩ (.cast killId)
  let killTargetOk :=
    isExceptErr (prProposed.apply ⟨0⟩ (.target (.permanent prVan))) &&
    isExceptOk (prProposed.apply ⟨0⟩ (.target (.permanent prInt)))
  let pr2 := Idle.settle (mustApply (mustApply prProposed ⟨0⟩ (.target (.permanent prInt))) ⟨0⟩ .pay) 20
  let gyMatchesOk :=
    (EvalExpr.evalObjects pr2 ({ controller := ⟨0⟩ } : EvalEnv)
      (.inZones .yourGraveyard (.all #[.hasType .creature, .hasKeyword (.simple (.mechanic .intimidate))]))).size == 1
  let wo0 := addPermanent (addPermanent (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) intWithoutPredicate ⟨0⟩ ⟨0⟩) blkRed ⟨1⟩ ⟨1⟩) intRedVampire ⟨1⟩ ⟨1⟩
  let woAtk := ((wo0.permanentsOf ⟨0⟩).find? (·.name == "Red Guard Test")).get!.id
  let woVanBlk := ((wo0.permanentsOf ⟨1⟩).find? (·.name == "Red Guard Test")).get!.id
  let woIntBlk := (namedPermanent wo0 "Heirs of Stromkirk Test").id
  let woCbt := intAttackIntoBlockers wo0 #[woAtk]
  let withoutOk :=
    !woCbt.canBlock (woCbt.object! woVanBlk) (woCbt.object! woAtk) &&
    woCbt.canBlock (woCbt.object! woIntBlk) (woCbt.object! woAtk)
  loseKwOk && loseAllOk && timestampsOk && cantHaveOk && depOk &&
    lordPumpOk && killTargetOk && gyMatchesOk && withoutOk

/-! ### 6. `Game.replayEvents` Determinism -/

#guard
  let g0 := addToHand (intEveryColor (addPermanent (addPermanent (addPermanent intMain blkRed ⟨0⟩ ⟨0⟩) blkGreen ⟨1⟩ ⟨1⟩) blkArtifactColorless ⟨1⟩ ⟨1⟩) ⟨0⟩ 4) intGrantSpell ⟨0⟩
  let atkId := (namedPermanent g0 "Red Guard Test").id
  let greenId := (namedPermanent g0 "Green Guard Test").id
  let artId := (namedPermanent g0 "Iron Guard Test").id
  let spId := (handCardNamed g0 ⟨0⟩ "Terrifying Surge Test").id
  let g2 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ spId (.permanent atkId)) ⟨0⟩ .pay) 20
  let gBlk := intAttackIntoBlockers g2 #[atkId]
  let gDone := intFinishCombat gBlk #[(artId, atkId)]
  let replayedBlk := g0.replayEvents (gBlk.events.extract g0.events.size gBlk.events.size)
  let replayedDone := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  replayedBlk.hasIntimidate (replayedBlk.object! atkId) == gBlk.hasIntimidate (gBlk.object! atkId) &&
  replayedBlk.canBlock (replayedBlk.object! greenId) (replayedBlk.object! atkId) == false &&
  replayedBlk.canBlock (replayedBlk.object! artId) (replayedBlk.object! atkId) == true &&
  (replayedDone.player ⟨1⟩).life == (gDone.player ⟨1⟩).life &&
  onBattlefield replayedDone "Red Guard Test" == onBattlefield gDone "Red Guard Test" &&
  onBattlefield replayedDone "Iron Guard Test" == onBattlefield gDone "Iron Guard Test"

end Mtg.Engine.Tests
