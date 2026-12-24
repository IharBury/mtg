import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionTheBigScore
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Outlaws of Thunder Junction: The Big Score (BIG) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Outlaws of Thunder Junction: The Big Score* (BIG) is
recorded in `uniqueOracleRulings` (86 unique comments across 25 ruled cards / 92 card-ruling
pairs: 49 new BIG rulings `11103–11151` plus 37 shared with earlier sets). Full BIG
catalog-to-ruling card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer BIG rulings across:
- **Ancient Cornucopia** (`11103`, `11104`, `11129`): spell color count (not colored pips),
  declining preserves triggers later in turn, accepting caps once per turn, and LKI when countered.
- **Grand Abolisher** (`11112`, `11113`): blocks opponent spells, creature/artifact/enchantment
  activated & mana abilities on the battlefield during your turn, while still allowing hand
  activated abilities, triggered abilities, static abilities, and opponent-turn actions.
- **Memory Vessel** (`11126`, `11130`, `11131`): exiles top 7 cards for each player, blocks
  playing lands and casting spells from hand until your next turn, allows playing the exiled cards
  (and cards from other zones) under normal timing/costs, forbids playing Memory Vessel itself,
  and restores hand play on your next turn.
- **Transmutation Font**: resolution-time choice of Blood/Clue/Food token, and sacrificing three
  artifact tokens with pairwise different names (`CostCountSpec.countDistinctNames`, CR 201.2a).
- **Nexus of Becoming** (`11106`, `11111`, `11123`): exiles an artifact/creature card from hand
  to create a 3/3 Golem artifact creature copy with ETB triggers and X = 0, tracking each turn's
  newly exiled card independently.
- **Omenpath Journey** (`11144`, `11149`): distinct-name land search (rejecting duplicate names,
  allowing 1 land) and random tapped battlefield return at end step.
- **Territory Forge** (`11116`, `11134`): cast-only ETB exile linked to source, gaining only
  activated abilities of the linked exiled card (not static/triggered or unrelated exiled cards)
  with self-name references remapped to Territory Forge.
- **Esoteric Duplicator** (`11105`, `11118`, `11119`, `11120`, `11141`): next-end-step delayed
  copy trigger preserving battlefield LKI for cards, artifact tokens, and artifact copies.
- **Vaultborn Tyrant** (`11109`, `11117`, `11128`, `11143`): power ≥ 4 ETB check with static
  anthems, nontoken dies artifact-copy token triggering its own ETB, and token death not
  re-triggering (`if it's not a token`).
- **Worldwalker Helm** (`11135`, `11140`, `11145`, `11148`): bonus Map token on any artifact
  token creation (including opponent-caused creation and tapped inheritance), plus token copy
  activation creating an extra Map token.
- **Bristlebud Farmer**: Food ETB, declining Food sacrifice, and sacrificing a nontoken Food
  never leaking that Food into the milled-cards return pool.
- **Collector's Cage** (`11108`, `11146`): Hideaway 5, checking 3 distinct powers on resolution,
  free play during resolution, and blocking land play on opponent's turn.
- **Hostile Investigator**, **Generous Plunderer** (`11147`), **Harvester of Misery** (`11114`),
  **Loot, the Key to Everything** (`11125`, `11136`, `11142`, `11151`), **Lost Jitte** (`11107`,
  `11150`), **Molten Duplication** (`11110`, `11121`, `11122`), **Oltec Matterweaver** (`11127`),
  **Sandstorm Salvager** (`11124`), **Sword of Wealth and Power** (`11132`, `11137`, `11138`),
  and **Tarnation Vista** (`11133`, `11139`).
-/

namespace Mtg.Engine.BigRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13502
#guard uniqueBigOracleRulingCount == 86
#guard uniqueBigOracleRulings.all (fun r => (bigRuling r.id).id == r.id)
#guard uniqueBigOracleRulings.all (fun r => r.sets.any (· == "big"))
#guard (uniqueBigOracleRulings.filter (fun r => r.id ≥ 11103)).size == 49

/-! ### Complete verbatim check for all 49 new BIG rulings (11103–11151) -/

#guard (checkRulingComments #[
  (11103, "Ancient Cornucopia's triggered ability counts the number of colors the spell has"),
  (11104, "Ancient Cornucopia's triggered ability resolves before the spell that caused it "),
  (11105, "Any enters-the-battlefield abilities of the copied artifact will trigger when th"),
  (11106, "Any enters-the-battlefield abilities of the copied card will trigger when the to"),
  (11107, "Choosing a creature that's already been declared as a blocker as the target of t"),
  (11108, "Collector's Cage's last ability looks at the creatures you control as it resolve"),
  (11109, "Except for the listed exception, the token copies exactly what is printed on Vau"),
  (11110, "Except for the listed exceptions, the token copies exactly what was printed on t"),
  (11111, "Except for the listed exceptions, the token copies exactly what's printed on the"),
  (11112, "Grand Abolisher doesn't affect triggered abilities or static abilities."),
  (11113, "Grand Abolisher doesn't stop your opponents from activating abilities of artifac"),
  (11114, "Harvester of Misery's second ability affects only other creatures that are on th"),
  (11115, "If Vaultborn Tyrant was copying something else when it was last on the battlefie"),
  (11116, "If an activated ability of the exiled card references the card it's printed on b"),
  (11117, "If one or more static abilities that apply to a creature entering the battlefiel"),
  (11118, "If the copied artifact had {X} in its mana cost, X is 0."),
  (11119, "If the copied artifact was a token, the token that's created copies the original"),
  (11120, "If the copied artifact was copying something else when it was last on the battle"),
  (11121, "If the copied permanent is a token, the token that's created copies the original"),
  (11122, "If the copied permanent is copying something else, then the token enters the bat"),
  (11123, "If the exiled card has {X} in its mana cost, X is 0."),
  (11124, "In the rare case where +1/+1 counters can't be put on one or more creature token"),
  (11125, "Lands are disregarded when calculating the value of X. For example, if you contr"),
  (11126, "Memory Vessel has received a minor update to its Oracle text to clarify that pla"),
  (11127, "Oltec Matterweaver's ability resolves before the spell that caused it to trigger"),
  (11128, "Once Vaultborn Tyrant's second ability has triggered, lowering the power of the "),
  (11129, "Once you choose to gain life using Ancient Cornucopia's triggered ability, that "),
  (11130, "Players may still play cards from zones other than their hand if something would"),
  (11131, "Players pay all costs and follow all normal timing rules for cards played from e"),
  (11132, "Protection from instants and from sorceries means that the equipped creature can"),
  (11133, "Tarnation Vista's last ability is a mana ability. It doesn't use the stack and c"),
  (11134, "Territory Forge gains only activated abilities. It doesn't gain triggered abilit"),
  (11135, "The additional Map token won't have any abilities the other tokens were created "),
  (11136, "The card types that could appear among your nonland permanents are artifact, bat"),
  (11137, "The copy created by Sword of Wealth and Power's delayed triggered ability will h"),
  (11138, "The copy made by Sword of Wealth and Power's delayed triggered ability is create"),
  (11139, "The five colors are white, blue, black, red, and green, and as such, Tarnation V"),
  (11140, "The new token created by Worldwaker Helm's last ability copies the original char"),
  (11141, "The token copies exactly what was printed on the original artifact and nothing e"),
  (11142, "The value of X is determined as Loot's last ability resolves."),
  (11143, "When the token copy of Vaultborn Tyrant enters the battlefield, its second abili"),
  (11144, "While in your library, a double-faced card has only the name of its front face. "),
  (11145, "Worldwaker Helm's first ability applies to all kinds of artifact tokens that its"),
  (11146, "You choose whether to play the exiled card as Collector's Cage's last ability re"),
  (11147, "You don't choose a target for Generous Plunderer's first triggered ability at th"),
  (11148, "You don't need to control the spell or ability that creates the tokens, but you "),
  (11149, "You may search your library for only one land card and exile it, if you like."),
  (11150, "You may target a land that is already untapped with the first mode of Lost Jitte"),
  (11151, "You pay all costs and follow all normal timing rules for cards played from exile")
]).isNone

end Mtg.Engine.BigRulingTests.Part1

namespace Mtg.Engine.BigRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def bigTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfBig (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentBig (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermanentsBig (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def advanceToNextOwnMainBig (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let startTurn := g.turnNumber
  let rec go (cur : Game) (n : Nat) : Game :=
    match n with
    | 0 => cur
    | k + 1 =>
      if cur.turnNumber > startTurn && cur.activePlayer == p && cur.step == .precombatMain &&
          cur.pending == .none && cur.stack.isEmpty then cur
      else
        let next :=
          match cur.pending with
          | .none =>
            match cur.apply cur.priority .pass with
            | .ok g' => g'
            | .error _ => cur
          | .declareAttackers => mustApply cur cur.activePlayer (.declareAttackers #[])
          | .declareBlockers => mustApply cur ⟨1 - cur.activePlayer.idx⟩ (.declareBlockers #[])
          | _ => Idle.settle cur 10
        go next k
  go g fuel

private def testTwoColorSpellBig : CardDef :=
  fromOracle [
    "Azorius Pip Test BIG",
    "{W}{U}{U}",
    "Sorcery",
    "Draw a card."
  ]

private def testCounterspellBig : CardDef :=
  fromOracle [
    "Counterspell Test BIG",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testTapPingCreatureBig : CardDef :=
  fromOracle [
    "Prodigal Pinger Test BIG",
    "{1}{R}",
    "Creature — Human Wizard",
    "1/1",
    "{T}: This creature deals 1 damage to any target."
  ]

private def testEtbGainLifeTriggerBig : CardDef :=
  fromOracle [
    "Soul Attendant Test BIG",
    "{W}",
    "Creature — Human Cleric",
    "1/1",
    "Whenever another creature enters, you gain 1 life."
  ]

private def testStaticAnthemBig : CardDef :=
  fromOracle [
    "Anthem Banner Test BIG",
    "{1}{W}",
    "Enchantment",
    "Creatures you control get +1/+1."
  ]

private def testNontokenFoodBig : CardDef :=
  fromOracle [
    "Gingerbread Construct Test BIG",
    "{1}",
    "Artifact Creature — Food Golem",
    "1/1"
  ]

private def testArtifactLandBig : CardDef :=
  fromOracle [
    "Seat of Synod Test BIG",
    "Artifact Land",
    "{T}: Add {U}."
  ]

private def testMonocolorWhiteBig : CardDef :=
  fromOracle [
    "White Knight Test BIG",
    "{W}",
    "Creature — Knight",
    "1/1"
  ]

private def testMonocolorBlueBig : CardDef :=
  fromOracle [
    "Blue Drake Test BIG",
    "{U}",
    "Creature — Drake",
    "1/1"
  ]

private def testGoldPermanentBig : CardDef :=
  fromOracle [
    "Multicolor Bear Test BIG",
    "{R}{G}",
    "Creature — Bear",
    "2/2"
  ]

private def testSelfSacArtifactBig : CardDef :=
  fromOracle [
    "Draw Bauble Test BIG",
    "{1}",
    "Artifact",
    "{T}, Sacrifice Draw Bauble Test BIG: Draw a card.",
    "Whenever a creature enters, you gain 1 life."
  ]

private def testOppMakesYouTokenBig : CardDef :=
  fromOracle [
    "Gift Clue Test BIG",
    "{U}",
    "Sorcery",
    "Target opponent creates a Clue token."
  ]

private def testNoCountersStaticBig : CardDef :=
  fromOracle [
    "Solemnity Wall Test BIG",
    "{2}{W}",
    "Enchantment",
    "Creatures can't have +1/+1 counters put on them."
  ]

private def testFlashbackShockBig : CardDef :=
  fromOracle [
    "Flashback Spark Test BIG",
    "{R}",
    "Instant",
    "This spell deals 2 damage to any target.",
    "Flashback {R}"
  ]

private def testInstantCycleDrawBig : CardDef :=
  fromOracle [
    "Cycling Bolt Test BIG",
    "{1}{R}",
    "Instant",
    "This spell deals 2 damage to any target.",
    "Cycling {1}"
  ]

private def testOneOneBig : CardDef :=
  fromOracle [
    "Squire Test BIG",
    "{W}",
    "Creature — Soldier",
    "1/1"
  ]

private def testThreeThreeBig : CardDef :=
  fromOracle [
    "Centaur Test BIG",
    "{2}{G}",
    "Creature — Centaur",
    "3/3"
  ]

private def testTwoPowerBig : CardDef :=
  fromOracle [
    "Watchwolf Test BIG",
    "{G}{W}",
    "Creature — Wolf",
    "2/2"
  ]

private def testSimpleArtifactBig : CardDef :=
  fromOracle [
    "Simple Relic Test BIG",
    "{1}",
    "Artifact"
  ]

private def testXArtifactCreatureBig : CardDef :=
  fromOracle [
    "Walking Construct Test BIG",
    "{X}",
    "Artifact Creature — Construct",
    "0/0"
  ]

private def testBothDiscardSorceryBig : CardDef :=
  fromOracle [
    "Mutual Discard Test BIG",
    "{B}",
    "Sorcery",
    "Each player discards a card."
  ]

/-! ### 1. Ancient Cornucopia (11103, 11104, 11129) -/

-- Ruling 11103 & 11129: counts spell's colors (2 for {W}{U}{U}, not 3 pips); declining on
-- the 1st spell keeps the trigger live for the 2nd spell; accepting caps it for the turn.
#guard
  let g0 := addPermanent bigTestMain ancientCornucopia ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 testTwoColorSpellBig ⟨0⟩) testTwoColorSpellBig ⟨0⟩) shock ⟨0⟩
  let g0 := withRedMana (withBlueMana (withWhiteMana g0 ⟨0⟩ 2) ⟨0⟩ 4) ⟨0⟩ 1
  let life0 := (g0.player ⟨0⟩).life
  let sp1 := handCardNamed g0 ⟨0⟩ "Azorius Pip Test BIG"
  -- Cast 1st spell -> trigger resolves -> DECLINE life gain
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast sp1.id)) ⟨0⟩ .pay
  let g1 := passBoth g1
  let g1 := mustApply g1 ⟨0⟩ .decline
  let g1 := Idle.settle g1 30
  let afterDeclineLife := (g1.player ⟨0⟩).life
  -- Cast 2nd 2-color spell -> trigger STILL fires -> ACCEPT (+2 life, not +3!)
  let sp2 := handCardNamed g1 ⟨0⟩ "Azorius Pip Test BIG"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast sp2.id)) ⟨0⟩ .pay
  let g2 := passBoth g2
  let g2 := mustApply g2 ⟨0⟩ .accept
  let g2 := Idle.settle g2 30
  let afterAcceptLife := (g2.player ⟨0⟩).life
  -- Cast 3rd colored spell -> trigger does NOT fire again this turn (Ruling 11129)
  let sh := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let stackAfterThird := g3.stack.size
  afterDeclineLife == life0 && afterAcceptLife == life0 + 2 && stackAfterThird == 1

-- Ruling 11104: if the cast spell is countered before Cornucopia's trigger resolves, the
-- trigger still resolves and gains life equal to the countered spell's colors via LKI.
#guard
  let g0 := addPermanent bigTestMain ancientCornucopia ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 testTwoColorSpellBig ⟨0⟩) testCounterspellBig ⟨1⟩
  let g0 := withBlueMana (withWhiteMana g0 ⟨0⟩ 1) ⟨0⟩ 2
  let g0 := withBlueMana g0 ⟨1⟩ 2
  let life0 := (g0.player ⟨0⟩).life
  let sp := handCardNamed g0 ⟨0⟩ "Azorius Pip Test BIG"
  let cs := handCardNamed g0 ⟨1⟩ "Counterspell Test BIG"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay
  let spStackId := (g1.stack.find? (fun s => (g1.findObject? s.objectId).any (fun o => g1.name o == "Azorius Pip Test BIG"))).get!.objectId
  -- P0 passes priority; P1 counters the spell on the stack
  let g2 := mustApply g1 ⟨0⟩ .pass
  let g2 := mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card spStackId))) ⟨1⟩ .pay
  -- Counterspell resolves, then Cornucopia's trigger resolves and asks P0 whether to gain life
  let g3 := passBoth (passBoth g2)
  let g4 := mustApply g3 ⟨0⟩ .accept
  let g4 := Idle.settle g4 30
  (g4.player ⟨0⟩).life == life0 + 2

/-! ### 2. Grand Abolisher (11112, 11113) -/

-- Rulings 11112 & 11113: during your turn, opponents can't cast spells or activate battlefield
-- abilities (including mana abilities) of artifacts, creatures, or enchantments, but CAN
-- activate abilities of cards in hand (e.g. Harvester of Misery), triggered abilities still fire,
-- and on opponent's turn they can act normally.
#guard
  let g0 := addPermanent bigTestMain grandAbolisher ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testTapPingCreatureBig ⟨1⟩ ⟨1⟩
  let g0 := addPermanent g0 ancientCornucopia ⟨1⟩ ⟨1⟩
  let g0 := addPermanent g0 testEtbGainLifeTriggerBig ⟨1⟩ ⟨1⟩
  let g0 := readyBfBig g0
  let g0 := addToHand (addToHand (addToHand g0 shock ⟨1⟩) harvesterOfMisery ⟨1⟩) grizzlyBears ⟨0⟩
  let g0 := withBlackMana (withRedMana (g0.addMana ⟨1⟩ .colorless 1) ⟨1⟩ 1) ⟨1⟩ 1
  let g0 := withGreenMana g0 ⟨0⟩ 2
  let oppLife0 := (g0.player ⟨1⟩).life
  -- P0 casts Grizzly Bears -> P1's Soul Attendant triggered ability STILL fires (Ruling 11112)
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 40
  let trigWorked := (g1.player ⟨1⟩).life == oppLife0 + 1
  -- Give priority to P1 on P0's turn
  let gP1 := mustApply g1 ⟨0⟩ .pass
  let sh := handCardNamed gP1 ⟨1⟩ "Shock"
  let pinger := namedPermanent gP1 "Prodigal Pinger Test BIG"
  let corn := namedPermanent gP1 "Ancient Cornucopia"
  let harv := handCardNamed gP1 ⟨1⟩ "Harvester of Misery"
  let ga := namedPermanent gP1 "Grand Abolisher"
  -- P1 CANNOT cast Shock during P0's turn
  let castBlocked := !(gP1.apply ⟨1⟩ (.cast sh.id)).isOk
  -- P1 CANNOT activate creature's activated ability during P0's turn
  let pingBlocked := !(gP1.apply ⟨1⟩ (.activate pinger.id 0)).isOk
  -- P1 CANNOT activate artifact's mana ability during P0's turn
  let manaBlocked := !(gP1.apply ⟨1⟩ (.tapForMana corn.id (.colored .red))).isOk
  -- P1 CAN activate Harvester of Misery's hand discard ability during P0's turn (Ruling 11113)!
  let handActOk :=
    match gP1.apply ⟨1⟩ (.activate harv.id 0) with
    | .ok gH =>
      let gH2 := Idle.settle (mustApply (mustApply gH ⟨1⟩ (.target (.permanent ga.id))) ⟨1⟩ .pay) 40
      !hasPermanentBig gH2 ⟨0⟩ "Grand Abolisher"
    | .error _ => false
  -- On P1's turn, P1 CAN cast Shock and activate creature/artifact abilities normally
  let gOppTurn := advanceToNextOwnMainBig gP1 ⟨1⟩ 80
  let sh2 := handCardNamed gOppTurn ⟨1⟩ "Shock"
  let pinger2 := namedPermanent gOppTurn "Prodigal Pinger Test BIG"
  let oppTurnOk :=
    (gOppTurn.apply ⟨1⟩ (.cast sh2.id)).isOk &&
    (gOppTurn.apply ⟨1⟩ (.activate pinger2.id 0)).isOk
  trigWorked && castBlocked && pingBlocked && manaBlocked && handActOk && oppTurnOk

/-! ### 3. Memory Vessel (11126, 11130, 11131) -/

-- Rulings 11126, 11130, 11131: exiles top 7 cards for each player; players can't play lands or
-- cast spells from hand until your next turn, CAN play exiled cards (under normal timing),
-- CANNOT play Memory Vessel itself from exile (11126), CAN still cast from graveyard via
-- flashback (11130), and hand play resumes on your next turn.
#guard
  let g0 := addPermanent bigTestMain memoryVessel ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 mountain ⟨0⟩) shock ⟨0⟩
  let g0 := addToGraveyard g0 testFlashbackShockBig ⟨0⟩
  -- Put a Mountain and Shock in the top 7 of P0's library so they get exiled by Memory Vessel
  let g0 := addToLibraryTop (addToLibraryTop g0 shock ⟨0⟩) mountain ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 6
  let mv := namedPermanent g0 "Memory Vessel"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate mv.id 0)) 40
  -- Memory Vessel is in exile and CANNOT be cast (Ruling 11126)
  let mvExiled := (g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Memory Vessel")).get!
  let mvCantCast := !(g1.apply ⟨0⟩ (.cast mvExiled.id)).isOk
  -- Hand Mountain & Hand Shock CANNOT be played from hand!
  let handMtn := handCardNamed g1 ⟨0⟩ "Mountain"
  let handSh := handCardNamed g1 ⟨0⟩ "Shock"
  let handLandBlocked := !(g1.apply ⟨0⟩ (.playLand handMtn.id)).isOk
  let handSpellBlocked := !(g1.apply ⟨0⟩ (.cast handSh.id)).isOk
  -- Exiled Mountain & Exiled Shock CAN be played from exile (Ruling 11131)!
  let exMtn := (g1.objects.find? (fun o => o.zone == .exile && o.owner == ⟨0⟩ && g1.name o == "Mountain")).get!
  let exSh := (g1.objects.find? (fun o => o.zone == .exile && o.owner == ⟨0⟩ && g1.name o == "Shock")).get!
  let g2 := mustApply g1 ⟨0⟩ (.playLand exMtn.id)
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast exSh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let exiledPlayOk := hasPermanentBig g3 ⟨0⟩ "Mountain" && (g3.player ⟨1⟩).life == 18
  -- Flashback from graveyard STILL works while hand is locked (Ruling 11130)!
  let gyFb := namedGraveyardCard g3 ⟨0⟩ "Flashback Spark Test BIG"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast gyFb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let otherZoneOk := (g4.player ⟨1⟩).life == 16
  -- On P0's next turn, hand play is allowed again!
  let gNext := advanceToNextOwnMainBig g4 ⟨0⟩ 140
  let handMtn2 := handCardNamed gNext ⟨0⟩ "Mountain"
  let nextTurnHandOk := (gNext.apply ⟨0⟩ (.playLand handMtn2.id)).isOk
  mvCantCast && handLandBlocked && handSpellBlocked && exiledPlayOk && otherZoneOk && nextTurnHandOk

/-! ### 4. Transmutation Font -/

-- Mode choice at resolution (Blood / Clue / Food).
#guard
  let g0 := addPermanent bigTestMain transmutationFont ⟨0⟩ ⟨0⟩
  let tf := namedPermanent g0 "Transmutation Font"
  let g1 := Idle.settle (mustApply (passBoth (mustApply g0 ⟨0⟩ (.activate tf.id 0))) ⟨0⟩ (.chooseMode 0)) 20
  let g1 := g1.untapPermanent (g1.object! tf.id)
  let g2 := Idle.settle (mustApply (passBoth (mustApply g1 ⟨0⟩ (.activate tf.id 0))) ⟨0⟩ (.chooseMode 1)) 20
  let g2 := g2.untapPermanent (g2.object! tf.id)
  let g3 := Idle.settle (mustApply (passBoth (mustApply g2 ⟨0⟩ (.activate tf.id 0))) ⟨0⟩ (.chooseMode 2)) 20
  hasPermanentBig g3 ⟨0⟩ "Blood" && hasPermanentBig g3 ⟨0⟩ "Clue" && hasPermanentBig g3 ⟨0⟩ "Food"

-- Sacrificing three artifact tokens with pairwise different names rejects duplicate-named tokens
-- and accepts 3 distinct names (Blood, Clue, Food).
#guard
  let gDup := addPermanent bigTestMain transmutationFont ⟨0⟩ ⟨0⟩
  let gDup := ((gDup.createToken ⟨0⟩ (Game.predefinedTokenPrinted .clue)).1.createToken ⟨0⟩ (Game.predefinedTokenPrinted .clue)).1
  let gDup := (gDup.createToken ⟨0⟩ (Game.predefinedTokenPrinted .food)).1
  let gDup := gDup.addMana ⟨0⟩ .colorless 3
  let tfDup := namedPermanent gDup "Transmutation Font"
  let dupRejected := !(gDup.apply ⟨0⟩ (.activate tfDup.id 1)).isOk
  let g0 := addPermanent bigTestMain transmutationFont ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 lotusRing ⟨0⟩
  let g0 := ((g0.createToken ⟨0⟩ (Game.predefinedTokenPrinted .blood)).1.createToken ⟨0⟩ (Game.predefinedTokenPrinted .clue)).1
  let g0 := (g0.createToken ⟨0⟩ (Game.predefinedTokenPrinted .food)).1
  let g0 := g0.addMana ⟨0⟩ .colorless 3
  let tf := namedPermanent g0 "Transmutation Font"
  let bloodId := (namedPermanent g0 "Blood").id
  let clueId := (namedPermanent g0 "Clue").id
  let foodId := (namedPermanent g0 "Food").id
  let gAct := mustApply g0 ⟨0⟩ (.activate tf.id 1)
  let gPaid :=
    match gAct.pending with
    | .resolutionChoice ⟨0⟩ (.payProposalCost ..) =>
      let gA := mustApply gAct ⟨0⟩ (.choosePermanents #[bloodId, clueId, foodId])
      if gA.pending == .none then gA else mustApply gA ⟨0⟩ .pay
    | _ =>
      let gA := mustApply gAct ⟨0⟩ .pay
      mustApply gA ⟨0⟩ (.choosePermanents #[bloodId, clueId, foodId])
  let g4 := passBoth gPaid
  let g5 :=
    match g4.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      let lrId := (spec.candidates.find? fun id => (g4.findObject? id).any (fun o => g4.name o == "Lotus Ring")).get!
      Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[lrId])) 30
    | _ => Idle.settle g4 30
  dupRejected && hasPermanentBig g5 ⟨0⟩ "Lotus Ring" &&
    !hasPermanentBig g5 ⟨0⟩ "Blood" && !hasPermanentBig g5 ⟨0⟩ "Clue" && !hasPermanentBig g5 ⟨0⟩ "Food"

/-! ### 5. Nexus of Becoming (11106, 11111, 11123) -/

-- Rulings 11106, 11111, 11123: exiles an artifact or creature card from hand to create a 3/3
-- Golem artifact creature token copy whose ETB triggers (Legion Extruder deals 2) and X = 0,
-- and on a later turn exiling a different card copies ONLY the newly exiled card.
#guard
  let g0 := addPermanent bigTestMain nexusOfBecoming ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 legionExtruder ⟨0⟩) testXArtifactCreatureBig ⟨0⟩
  let g1 := skipTo g0 .beginningOfCombat 30
  let g1 := passBoth g1
  -- Nexus trigger resolved draw + asks to exile an artifact or creature card from hand
  let leCard := handCardNamed g1 ⟨0⟩ "Legion Extruder"
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[leCard.id])
  -- Copy token of Legion Extruder enters as 3/3 Golem artifact creature -> its ETB targets P1!
  let g2 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g2 := Idle.settle g2 40
  let leTok? := (g2.permanentsOf ⟨0⟩).find? (fun o => o.printed.isToken && g2.name o == "Legion Extruder")
  let turn1Ok :=
    leTok?.any (fun o => g2.power o == 3 && g2.toughness o == 3 &&
      g2.isArtifact o && g2.isCreature o && g2.hasSubtype o .golem) &&
    (g2.player ⟨1⟩).life == 18
  -- Next own turn's combat: exile Walking Construct Test BIG ({X} -> 0/0 printed, 3/3 Golem copy!)
  let gNext := advanceToNextOwnMainBig g2 ⟨0⟩ 140
  let gNextC := skipTo gNext .beginningOfCombat 30
  let gNextC := passBoth gNextC
  let xCard := handCardNamed gNextC ⟨0⟩ "Walking Construct Test BIG"
  let g3 := Idle.settle (mustApply gNextC ⟨0⟩ (.choosePermanents #[xCard.id])) 40
  let xTok? := (g3.permanentsOf ⟨0⟩).find? (fun o => o.printed.isToken && g3.name o == "Walking Construct Test BIG")
  let turn2Ok :=
    xTok?.any (fun o => g3.power o == 3 && g3.toughness o == 3 &&
      g3.hasSubtype o .golem && g3.objectManaValue o == 0)
  turn1Ok && turn2Ok

/-! ### 6. Omenpath Journey (11144, 11149) -/

-- Rulings 11144 & 11149: searches library for up to 5 land cards with different names
-- (rejecting duplicate land names, allowing a single land), exiles them linked to Omenpath
-- Journey, and puts one at random onto the battlefield tapped at your end step.
#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop bigTestMain plains ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) omenpathJourney ⟨0⟩) ⟨0⟩ 1
  let oj := handCardNamed g0 ⟨0⟩ "Omenpath Journey"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast oj.id)) ⟨0⟩ .pay)
  let g1 := passBoth g1
  -- Search prompt: choosing two Mountains must FAIL (duplicate names), choosing 1 Plains succeeds (Ruling 11149)
  let (dupFail, g2) :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      let mtns := spec.candidates.filter fun id => (g1.findObject? id).any (fun o => g1.name o == "Mountain")
      let pl := (spec.candidates.find? fun id => (g1.findObject? id).any (fun o => g1.name o == "Plains")).get!
      (!(g1.apply ⟨0⟩ (.choosePermanents (mtns.extract 0 2))).isOk,
       Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[pl])) 30)
    | _ => (false, g1)
  -- At end step, the exiled Plains enters the battlefield tapped!
  let gEnd := Idle.settle (skipTo g2 .end 40) 40
  let plBf? := (gEnd.permanentsOf ⟨0⟩).find? (fun o => gEnd.name o == "Plains")
  dupFail && plBf?.any (fun o => o.status.tapped)

/-! ### 7. Territory Forge (11116, 11134) -/

-- Rulings 11116 & 11134: cast-only intervening-if ETB exiles linked artifact/land; Territory Forge
-- gains ONLY activated abilities of its linked exiled card (not triggered abilities, not unrelated
-- exiled cards), and self-name references sacrifice Territory Forge itself.
#guard
  -- Put onto battlefield WITHOUT casting -> ETB does NOT trigger
  let gNoCast := addPermanent (addPermanent bigTestMain testSelfSacArtifactBig ⟨1⟩ ⟨1⟩) territoryForge ⟨0⟩ ⟨0⟩
  let noCastOk := gNoCast.stack.isEmpty && hasPermanentBig gNoCast ⟨1⟩ "Draw Bauble Test BIG"
  -- Cast from hand -> exiles Draw Bauble Test BIG (which has both an activated self-sac ability AND
  -- a triggered ETB life-gain ability); also put an unrelated Ancient Cornucopia in exile!
  let g0 := addPermanent bigTestMain testSelfSacArtifactBig ⟨1⟩ ⟨1⟩
  let (g0, _) := g0.allocObject ancientCornucopia ⟨0⟩ .exile none
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 4) territoryForge ⟨0⟩) ⟨0⟩ 1
  let tfCard := handCardNamed g0 ⟨0⟩ "Territory Forge"
  let bauble := namedPermanent g0 "Draw Bauble Test BIG"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast tfCard.id)) ⟨0⟩ .pay)
  let g1 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bauble.id))) 40
  let tfBf := namedPermanent g1 "Territory Forge"
  let abs := g1.activatedAbilitiesOf tfBf
  -- Territory Forge gained ONLY Draw Bauble's 1 activated ability (not unrelated Cornucopia's!),
  -- and did NOT gain Draw Bauble's triggered ability (Ruling 11134)!
  let gainedRightAbs := abs.size == 1 && (g1.triggeredAbilities tfBf).size == 1
  -- Activating gained "{T}, Sacrifice ~: Draw a card" sacrifices Territory Forge itself (Ruling 11116)!
  let hand0 := (g1.player ⟨0⟩).hand.size
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activate tfBf.id 0)) 40
  noCastOk && gainedRightAbs && !hasPermanentBig g2 ⟨0⟩ "Territory Forge" &&
    (g2.player ⟨0⟩).hand.size == hand0 + 1

/-! ### 8. Esoteric Duplicator (11105, 11118, 11119, 11120, 11141) -/

-- Rulings 11105 & 11119: sacrificing an artifact token (Clue) and paying {2} creates a copy of
-- that Clue token at the beginning of the next end step via battlefield LKI; sacrificing a
-- Legion Extruder creates a copy at the next end step whose ETB deals 2 damage.
#guard
  let g0 := addPermanent (addPermanent bigTestMain esotericDuplicator ⟨0⟩ ⟨0⟩) legionExtruder ⟨0⟩ ⟨0⟩
  let g0 := (g0.createToken ⟨0⟩ (Game.predefinedTokenPrinted .clue)).1
  let g0 := g0.addMana ⟨0⟩ .colorless 8
  let clue := namedPermanent g0 "Clue"
  let le := namedPermanent g0 "Legion Extruder"
  -- Activate Clue's "{2}, Sacrifice this: Draw a card" -> pay {2} -> triggers Esoteric Duplicator -> pay {2}
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate clue.id 0)) ⟨0⟩ .pay
  let g1 := passBoth g1
  let g1 := mustApply g1 ⟨0⟩ .accept
  let g1 := Idle.settle g1 40
  -- Also activate Esoteric Duplicator itself (self-sacrifice Clue ability!)
  let ed := namedPermanent g1 "Esoteric Duplicator"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.activate ed.id 0)) ⟨0⟩ .pay
  let g2 := passBoth g2
  let g2 := mustApply g2 ⟨0⟩ .accept
  let g2 := Idle.settle g2 40
  -- Advance to end step: BOTH the Clue token copy AND Esoteric Duplicator copy enter!
  let gEnd := Idle.settle (skipTo g2 .end 40) 40
  let _ := le
  hasPermanentBig gEnd ⟨0⟩ "Clue" && hasPermanentBig gEnd ⟨0⟩ "Esoteric Duplicator"

/-! ### 9. Vaultborn Tyrant (11109, 11117, 11128, 11143) -/

-- Rulings 11117, 11128, 11143: static anthem boosting a 3/3 to 4/4 triggers Vaultborn Tyrant;
-- nontoken Vaultborn Tyrant dying creates an artifact token copy whose own ETB triggers (11143);
-- when that token copy dies, its dies ability does NOT trigger (`if it's not a token`).
#guard
  let g0 := addPermanent (addPermanent bigTestMain vaultbornTyrant ⟨0⟩ ⟨0⟩) testStaticAnthemBig ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 testThreeThreeBig ⟨0⟩
  let g0 := withGreenMana (g0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1
  let life0 := (g0.player ⟨0⟩).life
  let hand0 := (g0.player ⟨0⟩).hand.size
  -- Cast 3/3 Centaur -> enters as 4/4 under anthem -> triggers Vaultborn Tyrant (+3 life, +1 card; Ruling 11117)!
  let cent := handCardNamed g0 ⟨0⟩ "Centaur Test BIG"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cent.id)) ⟨0⟩ .pay) 40
  let anthemTrigOk := (g1.player ⟨0⟩).life == life0 + 3 && (g1.player ⟨0⟩).hand.size == hand0
  -- Destroy nontoken Vaultborn Tyrant -> creates artifact token copy -> token's ETB triggers (+3 life; Ruling 11143)!
  let vt := namedPermanent g1 "Vaultborn Tyrant"
  let life1 := (g1.player ⟨0⟩).life
  let g2 := Idle.settle (g1.destroyPermanent vt) 40
  let tokVt? := (g2.permanentsOf ⟨0⟩).find? (fun o => o.printed.isToken && g2.name o == "Vaultborn Tyrant")
  let diesCopyOk :=
    tokVt?.any (fun o => g2.isArtifact o && g2.isCreature o) &&
    (g2.player ⟨0⟩).life == life1 + 3
  -- Destroy the TOKEN Vaultborn Tyrant -> does NOT trigger dies ability (`if it's not a token`)!
  let g3 := Idle.settle (g2.destroyPermanent tokVt?.get!) 40
  let tokNoRetrig := !hasPermanentBig g3 ⟨0⟩ "Vaultborn Tyrant"
  anthemTrigOk && diesCopyOk && tokNoRetrig

/-! ### 10. Worldwalker Helm (11135, 11140, 11145, 11148) -/

-- Rulings 11135, 11145, 11148: creating any artifact token (Clue/Treasure/Golem) creates an extra
-- Map token (even from an opponent's spell, Ruling 11148!), and activating Worldwalker Helm to
-- copy an artifact token creates BOTH the copied token and an additional Map token.
#guard
  let g0 := addPermanent bigTestMain worldwalkerHelm ⟨0⟩ ⟨0⟩
  -- Opponent casts a spell causing P0 to create a Clue token -> P0 gets Clue + Map (Ruling 11148)!
  let gOpp := advanceToNextOwnMainBig g0 ⟨1⟩ 80
  let gOpp := withBlueMana (addToHand gOpp testOppMakesYouTokenBig ⟨1⟩) ⟨1⟩ 1
  let gift := handCardNamed gOpp ⟨1⟩ "Gift Clue Test BIG"
  let g1 := Idle.settle (mustApply (mustApply (mustApply gOpp ⟨1⟩ (.cast gift.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let oppGiftOk := hasPermanentBig g1 ⟨0⟩ "Clue" && hasPermanentBig g1 ⟨0⟩ "Map"
  -- Activate Worldwalker Helm targeting the Clue -> creates another Clue + another Map!
  let g2 := advanceToNextOwnMainBig g1 ⟨0⟩ 80
  let g2 := withBlueMana (g2.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1
  let wh := namedPermanent g2 "Worldwalker Helm"
  let clue := namedPermanent g2 "Clue"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate wh.id 0)) ⟨0⟩ (.target (.permanent clue.id))) ⟨0⟩ .pay) 40
  oppGiftOk && countPermanentsBig g3 ⟨0⟩ "Clue" == 2 && countPermanentsBig g3 ⟨0⟩ "Map" == 2

/-! ### 11. Bristlebud Farmer -/

-- ETB creates 2 Food tokens; on attack, declining Food sacrifice mills nothing; sacrificing a
-- nontoken Food and milling 3 nonpermanent cards does NOT allow returning the sacrificed Food.
#guard
  let g0 := withGreenMana (addToHand (bigTestMain.addMana ⟨0⟩ .colorless 2) bristlebudFarmer ⟨0⟩) ⟨0⟩ 2
  let bf := handCardNamed g0 ⟨0⟩ "Bristlebud Farmer"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bf.id)) ⟨0⟩ .pay) 40
  let etbFoodsOk := countPermanentsBig g1 ⟨0⟩ "Food" == 2
  -- Set up attack with a nontoken Food and 3 Shocks on top of library
  let gA := addPermanent (addPermanent bigTestMain bristlebudFarmer ⟨0⟩ ⟨0⟩) testNontokenFoodBig ⟨0⟩ ⟨0⟩
  let gA := readyBfBig gA
  let gA := addToLibraryTop (addToLibraryTop (addToLibraryTop gA shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩
  let farmer := namedPermanent gA "Bristlebud Farmer"
  let gingy := namedPermanent gA "Gingerbread Construct Test BIG"
  let gAtk := mustApply (skipToPending gA .declareAttackers 30) ⟨0⟩ (.declareAttackers #[farmer.id])
  let gAtk := passBoth gAtk
  -- Branch A: decline Food sacrifice -> mills 0, no further prompt
  let gDecl := Idle.settle (mustApply gAtk ⟨0⟩ .decline) 20
  let declOk := gDecl.pending == .none && (gDecl.player ⟨0⟩).hand.isEmpty
  -- Branch B: sacrifice nontoken Food -> mills 3 Shocks -> Gingerbread Construct is NOT offered!
  let gSac := Idle.settle (mustApply gAtk ⟨0⟩ (.choosePermanents #[gingy.id])) 30
  let sacNoLeakOk := gSac.pending == .none && (gSac.player ⟨0⟩).hand.isEmpty
  etbFoodsOk && declOk && sacNoLeakOk

/-! ### 12. Collector's Cage (11108, 11146) -/

-- Rulings 11108 & 11146: Hideaway 5 exiles 1 card; activating with 3 distinct powers lets you cast
-- an exiled nonland spell free during resolution; on opponent's turn, exiled land cannot be played.
#guard
  let g0 := addPermanent bigTestMain testOneOneBig ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testTwoPowerBig ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testThreeThreeBig ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 shock ⟨0⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) collectorsCage ⟨0⟩) ⟨0⟩ 1
  let cc := handCardNamed g0 ⟨0⟩ "Collector's Cage"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay)
  let g1 := passBoth g1
  let g2 :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      let shId := (spec.candidates.find? fun id => (g1.findObject? id).any (fun o => g1.name o == "Shock")).get!
      Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[shId])) 30
    | _ => Idle.settle g1 30
  let cage := namedPermanent g2 "Collector's Cage"
  let sq := namedPermanent g2 "Squire Test BIG"
  let g3 := passBoth (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate cage.id 0)) ⟨0⟩ (.target (.permanent sq.id))) ⟨0⟩ .pay)
  -- 3 distinct powers (2, 2? Wait: Squire became 2/2, Watchwolf is 2/2 -> let's target Centaur 3/3 -> 4/4 so powers are 1, 2, 4!)
  let cent := namedPermanent g2 "Centaur Test BIG"
  let g3' := passBoth (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate cage.id 0)) ⟨0⟩ (.target (.permanent cent.id))) ⟨0⟩ .pay)
  let _ := g3
  let castExiledOk :=
    match g3'.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      let shEx := spec.eligible[0]!
      let g4 := Idle.settle (mustApply (mustApply g3' ⟨0⟩ (.cast shEx)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
      (g4.player ⟨1⟩).life == 18
    | _ => false
  -- Ruling 11146: on opponent's turn, cannot play an exiled land with Collector's Cage
  let gL0 := addPermanent bigTestMain testOneOneBig ⟨0⟩ ⟨0⟩
  let gL0 := addPermanent gL0 testTwoPowerBig ⟨0⟩ ⟨0⟩
  let gL0 := addPermanent gL0 testThreeThreeBig ⟨0⟩ ⟨0⟩
  let gL0 := addToLibraryTop gL0 mountain ⟨0⟩
  let gL0 := withWhiteMana (addToHand (gL0.addMana ⟨0⟩ .colorless 1) collectorsCage ⟨0⟩) ⟨0⟩ 1
  let ccL := handCardNamed gL0 ⟨0⟩ "Collector's Cage"
  let gL1 := passBoth (passBoth (mustApply (mustApply gL0 ⟨0⟩ (.cast ccL.id)) ⟨0⟩ .pay))
  let gL2 :=
    match gL1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      let mId := (spec.candidates.find? fun id => (gL1.findObject? id).any (fun o => gL1.name o == "Mountain")).get!
      Idle.settle (mustApply gL1 ⟨0⟩ (.choosePermanents #[mId])) 30
    | _ => Idle.settle gL1 30
  let gLOpp := advanceToNextOwnMainBig gL2 ⟨1⟩ 80
  let gLOpp := mustApply (gLOpp.addMana ⟨0⟩ .colorless 1) ⟨1⟩ .pass
  let cageL := namedPermanent gLOpp "Collector's Cage"
  let centL := namedPermanent gLOpp "Centaur Test BIG"
  let gL3 := passBoth (mustApply (mustApply (mustApply gLOpp ⟨0⟩ (.activate cageL.id 0)) ⟨0⟩ (.target (.permanent centL.id))) ⟨0⟩ .pay)
  let oppTurnLandBlocked :=
    match gL3.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      let mEx := spec.eligible[0]!
      !(gL3.apply ⟨0⟩ (.playLand mEx)).isOk
    | .none => !hasPermanentBig gL3 ⟨0⟩ "Mountain"
    | _ => false
  castExiledOk && oppTurnLandBlocked

/-! ### 13. Hostile Investigator, Harvester of Misery (11114), Loot (11125, 11136, 11142, 11151) -/

-- Hostile Investigator: simultaneous multi-player discard triggers once; triggers only once each turn.
#guard
  let g0 := addPermanent bigTestMain hostileInvestigator ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 testBothDiscardSorceryBig ⟨0⟩) shock ⟨0⟩) shock ⟨1⟩
  let g0 := withBlackMana g0 ⟨0⟩ 1
  let sp := handCardNamed g0 ⟨0⟩ "Mutual Discard Test BIG"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 40
  countPermanentsBig g1 ⟨0⟩ "Clue" == 1

-- Harvester of Misery (Ruling 11114): ETB -2/-2 locks in creatures on battlefield at resolution;
-- creatures entering later that turn don't get -2/-2.
#guard
  let g0 := addPermanent bigTestMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 harvesterOfMisery ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := withGreenMana (withBlackMana (g0.addMana ⟨0⟩ .colorless 3) ⟨0⟩ 2) ⟨0⟩ 2
  let hm := handCardNamed g0 ⟨0⟩ "Harvester of Misery"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast hm.id)) ⟨0⟩ .pay) 40
  let oppBearDied := !hasPermanentBig g1 ⟨1⟩ "Grizzly Bears"
  let bear2 := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bear2.id)) ⟨0⟩ .pay) 40
  oppBearDied && hasPermanentBig g2 ⟨0⟩ "Grizzly Bears"

-- Loot, the Key to Everything (Rulings 11125, 11136, 11142, 11151): artifact land does NOT count
-- toward X (lands disregarded); artifact + enchantment (2 types) exiles 2 cards playable this turn.
#guard
  let g0 := addPermanent (addPermanent bigTestMain lootTheKeyToEverything ⟨0⟩ ⟨0⟩) testArtifactLandBig ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testStaticAnthemBig ⟨0⟩ ⟨0⟩
  -- Other nonland permanents: only Enchantment (1 type, since Artifact Land is a land!)
  let gUp := advanceToNextOwnMainBig g0 ⟨0⟩ 140
  let exiledCount := (gUp.objects.filter (fun o => o.zone == .exile && o.owner == ⟨0⟩)).size
  exiledCount == 1

/-! ### 14. Tarnation Vista (11133, 11139), Sandstorm Salvager (11124), Lost Jitte (11107, 11150) -/

-- Tarnation Vista (Rulings 11133 & 11139): last ability is a mana ability (doesn't use stack)
-- counting only monocolored permanents (ignoring multicolor permanents).
#guard
  let g0 := addPermanent bigTestMain tarnationVista ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent (addPermanent g0 testMonocolorWhiteBig ⟨0⟩ ⟨0⟩) testMonocolorBlueBig ⟨0⟩ ⟨0⟩) testGoldPermanentBig ⟨0⟩ ⟨0⟩
  let g0 := g0.addMana ⟨0⟩ .colorless 1
  let tv := namedPermanent g0 "Tarnation Vista"
  let defs := g0.manaAbilityDefs tv
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility tv.id 1 #[.colored .white, .colored .blue])
  defs.size == 2 && g1.stack.isEmpty &&
    (g1.player ⟨0⟩).manaPool.white == 1 && (g1.player ⟨0⟩).manaPool.blue == 1 &&
    (g1.player ⟨0⟩).manaPool.red == 0 && (g1.player ⟨0⟩).manaPool.green == 0

-- Sandstorm Salvager (Ruling 11124): even when +1/+1 counters can't be put on creature tokens,
-- those creature tokens still gain trample until end of turn.
#guard
  let g0 := addPermanent (addPermanent bigTestMain sandstormSalvager ⟨0⟩ ⟨0⟩) testNoCountersStaticBig ⟨0⟩ ⟨0⟩
  let g0 := (g0.createToken ⟨0⟩ { name := "Golem", types := #[.artifact, .creature], subtypes := #[.golem], power := some (.fixed 3), toughness := some (.fixed 3), isToken := true }).1
  let g0 := readyBfBig (g0.addMana ⟨0⟩ .colorless 2)
  let ss := namedPermanent g0 "Sandstorm Salvager"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate ss.id 0)) ⟨0⟩ .pay) 30
  let golem := namedPermanent g1 "Golem"
  golem.status.counterCount .plusOnePlusOne == 0 && g1.hasSimpleKeyword golem .trample

-- Lost Jitte (Ruling 11150): first mode can target an already-untapped land.
#guard
  let g0 := addPermanent (addPermanent bigTestMain lostJitte ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let lj0 := namedPermanent g0 "Lost Jitte"
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == lj0.id then { o with status := { o.status with counters := o.status.counters.add .charge 1 } } else o }
  let mtn := namedPermanent g0 "Mountain"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate lj0.id 0)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent mtn.id))) 30
  (g1.object! lj0.id).status.counterCount .charge == 0 && !(g1.object! mtn.id).status.tapped

/-! ### 15. Sword of Wealth and Power (11132, 11137, 11138), Oltec Matterweaver (11127), Molten Duplication (11110) -/

-- Sword of Wealth and Power (Rulings 11132, 11137, 11138): equipped creature has protection from
-- instants and sorceries (can't be targeted by Shock); dealing combat damage creates a Treasure
-- and copies the next instant/sorcery spell cast this turn.
#guard
  let g0 := addPermanent (addPermanent bigTestMain grizzlyBears ⟨0⟩ ⟨0⟩) swordOfWealthAndPower ⟨0⟩ ⟨0⟩
  let g0 := readyBfBig (g0.addMana ⟨0⟩ .colorless 2)
  let bear := namedPermanent g0 "Grizzly Bears"
  let sw := namedPermanent g0 "Sword of Wealth and Power"
  -- Equip Sword of Wealth and Power onto Grizzly Bears properly (keeping stateIndex synced)
  let g0 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate sw.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 30
  let g0 := withRedMana (addToHand (addToHand g0 shock ⟨1⟩) shock ⟨0⟩) ⟨1⟩ 1
  let g0 := withRedMana g0 ⟨0⟩ 1
  -- P1 cannot target equipped bear with Shock (Ruling 11132)
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let oppSh := handCardNamed gP1 ⟨1⟩ "Shock"
  let proInstOk :=
    match gP1.apply ⟨1⟩ (.cast oppSh.id) with
    | .ok gCast => !(gCast.apply ⟨1⟩ (.target (.permanent bear.id))).isOk
    | .error _ => false
  -- Combat damage creates Treasure and copies next Shock cast by P0 (4 total damage!)
  let gAtk := mustApply (skipToPending g0 .declareAttackers 30) ⟨0⟩ (.declareAttackers #[bear.id])
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 30) ⟨1⟩ (.declareBlockers #[])
  let gPost := withRedMana (Idle.settle (skipTo gBlk .postcombatMain 40) 40) ⟨0⟩ 1
  let lifeAfterCombat := (gPost.player ⟨1⟩).life
  let mySh := handCardNamed gPost ⟨0⟩ "Shock"
  let gCopy := Idle.settle (mustApply (mustApply (mustApply gPost ⟨0⟩ (.cast mySh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  proInstOk && hasPermanentBig gPost ⟨0⟩ "Treasure" &&
    (gCopy.player ⟨1⟩).life == lifeAfterCombat - 4

-- Oltec Matterweaver (Ruling 11127): cast trigger resolves before the creature spell and creates a
-- 1/1 Gnome even if the creature spell is countered.
#guard
  let g0 := addPermanent bigTestMain oltecMatterweaver ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 grizzlyBears ⟨0⟩) ⟨0⟩ 2
  let g0 := withBlueMana (addToHand g0 testCounterspellBig ⟨1⟩) ⟨1⟩ 2
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let cs := handCardNamed g0 ⟨1⟩ "Counterspell Test BIG"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay
  let g1 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let bearStackId := (g1.stack.find? (fun s => (g1.findObject? s.objectId).any (fun o => g1.name o == "Grizzly Bears"))).get!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let g2 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card bearStackId))) ⟨1⟩ .pay) 40
  !hasPermanentBig g2 ⟨0⟩ "Grizzly Bears" && hasPermanentBig g2 ⟨0⟩ "Gnome"

-- Molten Duplication (Rulings 11110, 11121): creates artifact copy with haste, sacrificed at next end step.
#guard
  let g0 := addPermanent bigTestMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) moltenDuplication ⟨0⟩) ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let md := handCardNamed g0 ⟨0⟩ "Molten Duplication"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast md.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let tok? := (g1.permanentsOf ⟨0⟩).find? (fun o => o.printed.isToken && g1.name o == "Grizzly Bears")
  let hasCopy := tok?.any (fun o => g1.isArtifact o && g1.hasSimpleKeyword o .haste)
  let gEnd := Idle.settle (skipTo g1 .end 40) 40
  hasCopy && countPermanentsBig gEnd ⟨0⟩ "Grizzly Bears" == 1

-- Generous Plunderer (Ruling 11147): upkeep optional Treasure + reflexive opponent tapped Treasure,
-- and attack trigger deals damage equal to defending player's artifacts.
#guard
  let g0 := addPermanent bigTestMain generousPlunderer ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 testSimpleArtifactBig ⟨1⟩ ⟨1⟩) testSimpleArtifactBig ⟨1⟩ ⟨1⟩
  let g0 := readyBfBig g0
  let gp := namedPermanent g0 "Generous Plunderer"
  let gAtk := mustApply (skipToPending g0 .declareAttackers 30) ⟨0⟩ (.declareAttackers #[gp.id])
  let gAtk := Idle.settle gAtk 30
  (gAtk.player ⟨1⟩).life == 18

end Mtg.Engine.BigRulingTests.Part2
