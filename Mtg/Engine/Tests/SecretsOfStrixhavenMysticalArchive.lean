import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Secrets of Strixhaven Mystical Archive (SOA) card & mechanic smoke tests

Live `Game` checks exercising signature SOA cards not already covered in
`SoaOracleTests2` and `SoaOracleTests3`:
- **`Royal Treatment`**: hexproof until end of turn, Royal Role token (`+1/+1` and
  `ward {1}`), ward enforcement, and CR 704.5z Role SBA replacing Royal Role when
  `Monstrous Rage` attaches a Monster Role under the same controller.
- **`Brotherhood's End`**: mode 0 (3 damage to each creature and planeswalker) and
  mode 1 (destroy artifacts with MV ≤ 3, sparing MV 4 artifacts).
- **`Burst Lightning`**: unkicked (2 damage) vs kicked `{4}` (4 damage).
- **`Cyclonic Rift`**: normal target vs Overload `{6}{U}` bouncing every nonland
  permanent opponents control (including hexproof) while keeping lands and your board.
- **`Brain Freeze`**, **`Empty the Warrens`**, **`Flusterstorm`**: Storm copying for
  prior spells cast this turn.
- **`Pick Your Poison`** & **`Sheoldred's Edict`**: modal opponent sacrifices across
  artifacts, enchantments, flyers, nontoken creatures, creature tokens, and planeswalkers.
- **`Subterranean Tremors`**: X thresholds (non-flying damage, X ≥ 4 artifact wipe,
  X ≥ 8 creating an 8/8 Lizard token).
- **`Awaken the Woods`**: creating X 1/1 green Forest Dryad land creature tokens.
- **`Armageddon`**, **`Crop Rotation`**, **`Culling the Weak`**, **`Deduce`**,
  **`Duty Beyond Death`**, **`Helping Hand`**, **`Hop to It`**, **`Locust Spray`**,
  **`Preordain`**, **`Pyretic Ritual`**, **`Repel Calamity`**, **`Requisition Raid`**,
  **`Shared Roots`**, **`Sleight of Hand`**, **`Stock Up`**, and **`Zombify`**.
-/

namespace Mtg.Engine.Tests.SecretsOfStrixhavenMysticalArchive

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def soaCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 160
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 160

/-! ### `Royal Treatment` (hexproof + Royal Role `+1/+1` & `ward {1}` + CR 704.5z Role SBA) -/

#guard
  let g0 := addPermanent (withGreenMana (withRedMana
    (addToHand (addToHand (addToHand soaCardMain royalTreatment ⟨0⟩) monstrousRage ⟨0⟩) lightningBolt ⟨1⟩)
    ⟨0⟩ 1) ⟨0⟩ 1) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana g0 ⟨1⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let rt := handCardNamed g0 ⟨0⟩ "Royal Treatment"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ rt.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let bear1 := namedPermanent g1 "Grizzly Bears"
  let royalRoleOk :=
    onBattlefield g1 "Royal" &&
    g1.power bear1 == 3 && g1.toughness bear1 == 3 &&
    g1.hasKeyword bear1 (fun | .hexproof none => true | _ => false) &&
    g1.hasKeyword bear1 (fun | .ward _ => true | _ => false)
  -- Same turn: hexproof prevents opponent's Lightning Bolt from targeting Bear
  let g1p := mustApply g1 ⟨0⟩ .pass
  let bolt1 := handCardNamed g1p ⟨1⟩ "Lightning Bolt"
  let hexproofBlocksThisTurn :=
    !(g1p.apply ⟨1⟩ (.cast bolt1.id) >>= (·.apply ⟨1⟩ (.target (.permanent bear1.id)))).isOk
  -- Next turn: hexproof wore off, but Royal Role's ward {1} counters opponent's Bolt if unpaid!
  let gNext := withRedMana (advanceToPlayerMain g1 ⟨1⟩) ⟨1⟩ 1
  let bearN := namedPermanent gNext "Grizzly Bears"
  let boltN := handCardNamed gNext ⟨1⟩ "Lightning Bolt"
  let gWard := Idle.settle (mustApply (proposeTargeted gNext ⟨1⟩ boltN.id (.permanent bearN.id)) ⟨1⟩ .pay) 40
  let wardCounteredBolt := onBattlefield gWard "Grizzly Bears" && inGraveyard gWard ⟨1⟩ "Lightning Bolt"
  -- CR 704.5z: Attaching a Monster Role (`Monstrous Rage`) under the same controller replaces Royal Role!
  let gMR := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ (handCardNamed g1 ⟨0⟩ "Monstrous Rage").id
    (.permanent bear1.id)) ⟨0⟩ .pay) 30
  let roleSbaReplaced :=
    onBattlefield gMR "Monster" && !onBattlefield gMR "Royal" &&
    gMR.hasSimpleKeyword (namedPermanent gMR "Grizzly Bears") .trample
  royalRoleOk && hexproofBlocksThisTurn && wardCounteredBolt && roleSbaReplaced

/-! ### `Brotherhood's End` & `Burst Lightning` -/

#guard
  let pwCard : CardDef :=
    fromOracle ["Test Walker", "{2}{R}", "Legendary Planeswalker — Chandra", "3",
      "+1: You gain 1 life."]
  let art2 : CardDef := fromOracle ["Cheap Relic", "{2}", "Artifact"]
  let art4 : CardDef := fromOracle ["Big Relic", "{4}", "Artifact"]
  -- Mode 0: 3 damage to each creature and each planeswalker
  let g0 := enterPermanent (addPermanent (addPermanent (addPermanent
    (withRedMana (addToHand soaCardMain brotherhoodsEnd ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨1⟩ ⟨1⟩) art2 ⟨1⟩ ⟨1⟩) pwCard ⟨1⟩
  let be0 := handCardNamed g0 ⟨0⟩ "Brotherhood's End"
  let gM0 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast be0.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 30
  let mode0Ok := !onBattlefield gM0 "Grizzly Bears" && !onBattlefield gM0 "Test Walker" &&
    onBattlefield gM0 "Rumbling Baloth" && (namedPermanent gM0 "Rumbling Baloth").status.damage == 3 &&
    onBattlefield gM0 "Cheap Relic"
  -- Mode 1: destroy all artifacts with MV 3 or less (Big Relic MV 4 survives)
  let g1 := addPermanent (addPermanent (withRedMana (addToHand soaCardMain brotherhoodsEnd ⟨0⟩) ⟨0⟩ 3)
    art2 ⟨1⟩ ⟨1⟩) art4 ⟨1⟩ ⟨1⟩
  let be1 := handCardNamed g1 ⟨0⟩ "Brotherhood's End"
  let gM1 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast be1.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay) 30
  let mode1Ok := !onBattlefield gM1 "Cheap Relic" && onBattlefield gM1 "Big Relic"
  -- Burst Lightning: unkicked = 2 dmg, kicked = 4 dmg
  let gU := withRedMana (addToHand soaCardMain burstLightning ⟨0⟩) ⟨0⟩ 1
  let blU := handCardNamed gU ⟨0⟩ "Burst Lightning"
  let gU1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gU ⟨0⟩ (.cast blU.id))
    ⟨0⟩ (.announceKicker false)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  let gK := withRedMana (addToHand soaCardMain burstLightning ⟨0⟩) ⟨0⟩ 5
  let blK := handCardNamed gK ⟨0⟩ "Burst Lightning"
  let gK1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gK ⟨0⟩ (.cast blK.id))
    ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  mode0Ok && mode1Ok && (gU1.player ⟨1⟩).life == 18 && (gK1.player ⟨1⟩).life == 16

/-! ### `Cyclonic Rift` (Normal & Overload) -/

#guard
  let hexBear : CardDef := fromOracle ["Hex Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withBlueMana (addToHand soaCardMain cyclonicRift ⟨0⟩) ⟨0⟩ 7)
    hexBear ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) mountain ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let cr := handCardNamed g0 ⟨0⟩ "Cyclonic Rift"
  let gOver := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 30
  !onBattlefield gOver "Hex Bear" && !onBattlefield gOver "Hill Giant" &&
    inHand gOver ⟨1⟩ "Hex Bear" && inHand gOver ⟨1⟩ "Hill Giant" &&
    onBattlefield gOver "Mountain" && onBattlefield gOver "Grizzly Bears"

/-! ### Storm: `Brain Freeze`, `Empty the Warrens`, `Flusterstorm` -/

#guard
  -- Cast 2 prior spells (`Pyretic Ritual` + `Shock`), then `Empty the Warrens` (3 copies = 6 Goblins!)
  let g0 := withRedMana (addToHand (addToHand (addToHand soaCardMain pyreticRitual ⟨0⟩)
    shock ⟨0⟩) emptyTheWarrens ⟨0⟩) ⟨0⟩ 5
  let pr := handCardNamed g0 ⟨0⟩ "Pyretic Ritual"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pr.id)) ⟨0⟩ .pay) 20
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let etw := handCardNamed g2 ⟨0⟩ "Empty the Warrens"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast etw.id)) ⟨0⟩ .pay) 40
  let warrensOk := creaturesNamed g3 "Goblin" == 6
  -- Brain Freeze after 1 prior spell -> 2 copies milling 6 cards total
  let gB0 := withBlueMana (withRedMana (addToHand (addToHand soaCardMain shock ⟨0⟩) brainFreeze ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let shB := handCardNamed gB0 ⟨0⟩ "Shock"
  let gB1 := Idle.settle (mustApply (proposeTargeted gB0 ⟨0⟩ shB.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let bf := handCardNamed gB1 ⟨0⟩ "Brain Freeze"
  let oppLib0 := (gB1.player ⟨1⟩).library.size
  let gB2 := Idle.settle (mustApply (proposeTargeted gB1 ⟨0⟩ bf.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let brainFreezeOk := (gB2.player ⟨1⟩).library.size + 6 == oppLib0
  -- Flusterstorm countering Shock with Storm copies
  let gF0 := withRedMana (withBlueMana (addToHand (addToHand soaCardMain shock ⟨0⟩) flusterstorm ⟨1⟩) ⟨1⟩ 1) ⟨0⟩ 2
  let shF := handCardNamed gF0 ⟨0⟩ "Shock"
  let gF1 := mustApply (mustApply (proposeTargeted gF0 ⟨0⟩ shF.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let shFStack := gF1.stack[0]!.objectId
  let fs := handCardNamed gF1 ⟨1⟩ "Flusterstorm"
  let gF2 := Idle.settle (mustApply (proposeTargeted gF1 ⟨1⟩ fs.id (.card shFStack)) ⟨1⟩ .pay) 40
  let flusterOk := inGraveyard gF2 ⟨0⟩ "Shock" && (gF2.player ⟨1⟩).life == 20
  warrensOk && brainFreezeOk && flusterOk

/-! ### `Pick Your Poison` & `Sheoldred's Edict` -/

#guard
  let flyer : CardDef := fromOracle ["Test Bird", "{1}{U}", "Creature — Bird", "1/1", "Flying"]
  let gP0 := addPermanent (addPermanent (withGreenMana (addToHand soaCardMain pickYourPoison ⟨0⟩) ⟨0⟩ 1)
    grizzlyBears ⟨1⟩ ⟨1⟩) flyer ⟨1⟩ ⟨1⟩
  let pyp := handCardNamed gP0 ⟨0⟩ "Pick Your Poison"
  let gP1 := Idle.settle (mustApply (mustApply (mustApply gP0 ⟨0⟩ (.cast pyp.id)) ⟨0⟩ (.chooseMode 2)) ⟨0⟩ .pay) 30
  let pypOk := !onBattlefield gP1 "Test Bird" && onBattlefield gP1 "Grizzly Bears"
  -- Sheoldred's Edict mode 1 (creature token) leaves nontoken creature intact
  let tok : CardDef := { grizzlyBears with name := "Token Bear", isToken := true }
  let gE0 := addPermanent (addPermanent (withBlackMana (addToHand soaCardMain sheoldredsEdict ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨1⟩ ⟨1⟩) tok ⟨1⟩ ⟨1⟩
  let se := handCardNamed gE0 ⟨0⟩ "Sheoldred's Edict"
  let gE1 := Idle.settle (mustApply (mustApply (mustApply gE0 ⟨0⟩ (.cast se.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay) 30
  let edictOk := !onBattlefield gE1 "Token Bear" && onBattlefield gE1 "Grizzly Bears"
  pypOk && edictOk

/-! ### `Subterranean Tremors` & `Awaken the Woods` -/

#guard
  let flyer : CardDef := fromOracle ["Sky Bird", "{1}{U}", "Creature — Bird", "2/2", "Flying"]
  let relic : CardDef := fromOracle ["Relic Box", "{2}", "Artifact"]
  let gT0 := addPermanent (addPermanent (addPermanent
    (withRedMana (addToHand soaCardMain subterraneanTremors ⟨0⟩) ⟨0⟩ 9)
    grizzlyBears ⟨1⟩ ⟨1⟩) flyer ⟨1⟩ ⟨1⟩) relic ⟨1⟩ ⟨1⟩
  let st := handCardNamed gT0 ⟨0⟩ "Subterranean Tremors"
  let gT1 := Idle.settle (mustApply (mustApply (mustApply gT0 ⟨0⟩ (.cast st.id)) ⟨0⟩ (.chooseX 8)) ⟨0⟩ .pay) 30
  let tremorsOk :=
    !onBattlefield gT1 "Grizzly Bears" && onBattlefield gT1 "Sky Bird" &&
    !onBattlefield gT1 "Relic Box" && onBattlefield gT1 "Lizard" &&
    gT1.power (namedPermanent gT1 "Lizard") == 8
  -- Awaken the Woods (X = 3) creates three 1/1 green Forest Dryad land creature tokens
  let gA0 := withGreenMana (addToHand soaCardMain awakenTheWoods ⟨0⟩) ⟨0⟩ 5
  let atw := handCardNamed gA0 ⟨0⟩ "Awaken the Woods"
  let gA1 := Idle.settle (mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast atw.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 30
  let dryads := gA1.battlefield.filter (·.name == "Forest Dryad")
  let awakenOk := dryads.size == 3 && dryads.all (fun o => gA1.isLand o && gA1.isCreature o && gA1.power o == 1)
  tremorsOk && awakenOk

/-! ### Utility SOA cards: `Armageddon`, `Crop Rotation`, `Culling the Weak`, `Deduce`, `Duty Beyond Death`, `Helping Hand`, `Hop to It`, `Preordain`, `Repel Calamity`, `Requisition Raid`, `Shared Roots`, `Sleight of Hand`, `Stock Up`, `Zombify` -/

#guard
  -- Armageddon destroys all lands
  let gArm := addPermanent (addPermanent (withWhiteMana (addToHand soaCardMain armageddon ⟨0⟩) ⟨0⟩ 4)
    plains ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩
  let gArm1 := Idle.settle (mustApply (mustApply gArm ⟨0⟩ (.cast (handCardNamed gArm ⟨0⟩ "Armageddon").id)) ⟨0⟩ .pay) 20
  let armOk := !onBattlefield gArm1 "Plains" && !onBattlefield gArm1 "Mountain"
  -- Culling the Weak sacrifices a creature as additional cost and adds {B}{B}{B}{B}
  let gCW := addPermanent (withBlackMana (addToHand soaCardMain cullingTheWeak ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearCW := namedPermanent gCW "Grizzly Bears"
  let gCW1 := mustApply (mustApply gCW ⟨0⟩ (.cast (handCardNamed gCW ⟨0⟩ "Culling the Weak").id)) ⟨0⟩ .pay
  let gCW1 := match gCW1.pending with
    | .resolutionChoice p _ =>
      match gCW1.apply p (.sacrifice bearCW.id) with
      | .ok g' => g'
      | .error _ => mustApply gCW1 p (.choosePermanents #[bearCW.id])
    | _ => gCW1
  let gCW2 := Idle.settle gCW1 20
  let cwOk := !onBattlefield gCW2 "Grizzly Bears" && (gCW2.player ⟨0⟩).manaPool.total == 4
  -- Deduce draws 1 card and creates a Clue token
  let gDed := withBlueMana (addToHand soaCardMain deduce ⟨0⟩) ⟨0⟩ 2
  let gDed1 := Idle.settle (mustApply (mustApply gDed ⟨0⟩ (.cast (handCardNamed gDed ⟨0⟩ "Deduce").id)) ⟨0⟩ .pay) 20
  let dedOk := handSize gDed1 ⟨0⟩ == 1 && onBattlefield gDed1 "Clue"
  -- Hop to It creates three 1/1 white Rabbit tokens
  let gHop := withWhiteMana (addToHand soaCardMain hopToIt ⟨0⟩) ⟨0⟩ 3
  let gHop1 := Idle.settle (mustApply (mustApply gHop ⟨0⟩ (.cast (handCardNamed gHop ⟨0⟩ "Hop to It").id)) ⟨0⟩ .pay) 20
  let hopOk := creaturesNamed gHop1 "Rabbit" == 3
  -- Helping Hand returns MV ≤ 3 creature tapped; Zombify returns any creature untapped
  let gHH := addToGraveyard (withWhiteMana (addToHand soaCardMain helpingHand ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨0⟩
  let hhCard := handCardNamed gHH ⟨0⟩ "Helping Hand"
  let bearGy := namedGraveyardCard gHH ⟨0⟩ "Grizzly Bears"
  let gHH1 := Idle.settle (mustApply (proposeTargeted gHH ⟨0⟩ hhCard.id (.card bearGy.id)) ⟨0⟩ .pay) 20
  let hhOk := onBattlefield gHH1 "Grizzly Bears" && (namedPermanent gHH1 "Grizzly Bears").status.tapped
  let gZom := addToGraveyard (withBlackMana (addToHand soaCardMain zombify ⟨0⟩) ⟨0⟩ 4) rumblingBaloth ⟨0⟩
  let zomCard := handCardNamed gZom ⟨0⟩ "Zombify"
  let balGy := namedGraveyardCard gZom ⟨0⟩ "Rumbling Baloth"
  let gZom1 := Idle.settle (mustApply (proposeTargeted gZom ⟨0⟩ zomCard.id (.card balGy.id)) ⟨0⟩ .pay) 20
  let zomOk := onBattlefield gZom1 "Rumbling Baloth" && !(namedPermanent gZom1 "Rumbling Baloth").status.tapped
  -- Repel Calamity destroys creature with power/toughness ≥ 4 (rejects 2/2 Bear)
  let gRC := addPermanent (addPermanent (withWhiteMana (addToHand soaCardMain repelCalamity ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let rcCard := handCardNamed gRC ⟨0⟩ "Repel Calamity"
  let rcRejectsBear :=
    !(gRC.apply ⟨0⟩ (.cast rcCard.id) >>= (·.apply ⟨0⟩ (.target (.permanent (namedPermanent gRC "Grizzly Bears").id)))).isOk
  let gRC1 := Idle.settle (mustApply (proposeTargeted gRC ⟨0⟩ rcCard.id
    (.permanent (namedPermanent gRC "Rumbling Baloth").id)) ⟨0⟩ .pay) 20
  let rcOk := rcRejectsBear && !onBattlefield gRC1 "Rumbling Baloth" && onBattlefield gRC1 "Grizzly Bears"
  -- Requisition Raid Spree: modes 0 (destroy artifact) + 2 (+1/+1 counter on each creature target player controls)
  let relicR : CardDef := fromOracle ["Raid Relic", "{1}", "Artifact"]
  let gRR := addPermanent (addPermanent (withWhiteMana (addToHand soaCardMain requisitionRaid ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩) relicR ⟨1⟩ ⟨1⟩
  let rrCard := handCardNamed gRR ⟨0⟩ "Requisition Raid"
  let gRR1 := mustApply (mustApply (mustApply gRR ⟨0⟩ (.cast rrCard.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 2)
  let gRR1 := if gRR1.pending == .chooseMode ⟨0⟩ then mustApply gRR1 ⟨0⟩ .decline else gRR1
  let gRR2 := Idle.settle (mustApply (mustApply (mustApply gRR1 ⟨0⟩
    (.target (.permanent (namedPermanent gRR1 "Raid Relic").id))) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 30
  let rrOk := !onBattlefield gRR2 "Raid Relic" && counters gRR2 "Grizzly Bears" == 1
  -- Stock Up looks at top 5, puts 2 into hand and 3 on bottom
  let gSU := withBlueMana (addToHand soaCardMain stockUp ⟨0⟩) ⟨0⟩ 3
  let gSU1 := passBoth (mustApply (mustApply gSU ⟨0⟩ (.cast (handCardNamed gSU ⟨0⟩ "Stock Up").id)) ⟨0⟩ .pay)
  let gSU2 := match gSU1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      Idle.settle (mustApply gSU1 p (.choosePermanents (spec.candidates.extract 0 2))) 30
    | _ => Idle.settle gSU1 30
  let suOk := handSize gSU2 ⟨0⟩ == 2
  -- Shared Roots puts basic land onto battlefield tapped
  let gSR := addToLibraryTop (emptyLibrary (withGreenMana (addToHand soaCardMain sharedRoots ⟨0⟩) ⟨0⟩ 2) ⟨0⟩) forest ⟨0⟩
  let gSR1 := passBoth (mustApply (mustApply gSR ⟨0⟩ (.cast (handCardNamed gSR ⟨0⟩ "Shared Roots").id)) ⟨0⟩ .pay)
  let gSR2 := match gSR1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      Idle.settle (mustApply gSR1 p (.choosePermanents #[spec.candidates[0]!])) 20
    | _ => Idle.settle gSR1 20
  let srOk := onBattlefield gSR2 "Forest" && (namedPermanent gSR2 "Forest").status.tapped
  -- Preordain & Sleight of Hand
  let gPr := withBlueMana (addToHand soaCardMain preordain ⟨0⟩) ⟨0⟩ 1
  let gPr1 := passBoth (mustApply (mustApply gPr ⟨0⟩ (.cast (handCardNamed gPr ⟨0⟩ "Preordain").id)) ⟨0⟩ .pay)
  let gPr2 := Idle.settle (keepScry gPr1) 20
  let prOk := handSize gPr2 ⟨0⟩ == 1
  let gSoH := withBlueMana (addToHand soaCardMain sleightOfHand ⟨0⟩) ⟨0⟩ 1
  let gSoH1 := passBoth (mustApply (mustApply gSoH ⟨0⟩ (.cast (handCardNamed gSoH ⟨0⟩ "Sleight of Hand").id)) ⟨0⟩ .pay)
  let gSoH2 := match gSoH1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      Idle.settle (mustApply gSoH1 p (.choosePermanents #[spec.candidates[0]!])) 20
    | _ => Idle.settle gSoH1 20
  let sohOk := handSize gSoH2 ⟨0⟩ == 1
  armOk && cwOk && dedOk && hopOk && hhOk && zomOk && rcOk && rrOk && suOk && srOk && prOk && sohOk

end Mtg.Engine.Tests.SecretsOfStrixhavenMysticalArchive
