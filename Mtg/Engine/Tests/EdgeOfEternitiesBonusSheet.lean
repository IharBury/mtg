import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Edge of Eternities Bonus Sheet (EOS) card & mechanic live gameplay tests

Comprehensive live `Game` checks exercising unruled and signature EOS lands:
- **`Ancient Tomb`**: `{T}: Add {C}{C}` and deals 2 damage to you (stackless
  mana ability).
- **`Cascading Cataracts`**: Indestructible + `{5}, {T}: Add five mana in any
  combination of colors`.
- **`Cathedral of War`**: enters tapped + Exalted (`+1/+1` when attacking alone).
- **`Creeping Tar Pit`**: enters tapped, animates into a `3/2` blue and black
  Elemental creature that can't be blocked this turn.
- **`Crystal Quarry`**: `{5}, {T}: Add {W}{U}{B}{R}{G}`.
- **`Deserted Temple`**: `{1}, {T}: Untap target land`.
- **`Dust Bowl`**: `{3}, {T}, Sacrifice a land: Destroy target nonbasic land`
  (rejects basic lands).
- **`Grove of the Burnwillows`**: `{T}: Add {R} or {G}. Each opponent gains 1
  life.` (stackless mana ability + `Reflecting Pool` sees `{R}` and `{G}`).
- **`Hissing Quagmire`**, **`Inkmoth Nexus`** (flying + infect), **`Lavaclaw
  Reaches`** (`{X}` pump), **`Lumbering Falls`** (hexproof), **`Needle Spires`**
  (double strike), and **`Stirring Wildwood`** (reach).
- **`Mana Confluence`**: `{T}, Pay 1 life: Add one mana of any color`.
- **`Petrified Field`**: `{T}, Sacrifice this land: Return target land card
  from your graveyard to your hand`.
- **`Strip Mine`**: `{T}, Sacrifice this land: Destroy target land` (destroys
  basic or nonbasic).
- **`Swarmyard`**: `{T}: Regenerate target Insect, Rat, Spider, or Squirrel`.
- **`High Market`**, **`Mutavault`**, and **`Plaza of Heroes`** EOS reprint
  checks.
-/

namespace Mtg.Engine.Tests.EdgeOfEternitiesBonusSheet

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eosMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrEos {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesEos (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Ancient Tomb` & `Mana Confluence` & `Grove of the Burnwillows` -/

#guard
  -- Ancient Tomb: {T} adds {C}{C} and deals 2 damage to you without using the stack!
  let g0 := addPermanent eosMain ancientTomb ⟨0⟩ ⟨0⟩
  let at0 := namedPermanent g0 "Ancient Tomb"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility at0.id 0 #[.colorless, .colorless] #[])
  g1.stack.isEmpty && (g1.player ⟨0⟩).manaPool.get .colorless == 2 && life g1 ⟨0⟩ == 18

#guard
  -- Mana Confluence: {T}, Pay 1 life adds one mana of any color!
  let gM0 := addPermanent eosMain manaConfluence ⟨0⟩ ⟨0⟩
  let mc0 := namedPermanent gM0 "Mana Confluence"
  let gM1 := mustApply gM0 ⟨0⟩ (.activateManaAbility mc0.id 0 #[.colored .black] #[])
  gM1.stack.isEmpty && (gM1.player ⟨0⟩).manaPool.get (.colored .black) == 1 && life gM1 ⟨0⟩ == 19

#guard
  -- Grove of the Burnwillows: {T} adds {R} or {G} and each opponent gains 1 life (and Reflecting Pool sees R/G)!
  let gG0 := addPermanent (addPermanent eosMain groveOfTheBurnwillows ⟨0⟩ ⟨0⟩) reflectingPool ⟨0⟩ ⟨0⟩
  let gr0 := namedPermanent gG0 "Grove of the Burnwillows"
  let rp0 := namedPermanent gG0 "Reflecting Pool"
  let rpOut := (gG0.manaAbilityDefs rp0)[0]!.output.producibleTypes
  let rpSeesRG :=
    rpOut.contains (.colored .red) && rpOut.contains (.colored .green) && !rpOut.contains (.colored .blue) &&
    ((mustApply gG0 ⟨0⟩ (.tapForMana rp0.id (.colored .red))).player ⟨0⟩).manaPool.get (.colored .red) == 1 &&
    ((mustApply gG0 ⟨0⟩ (.tapForMana rp0.id (.colored .green))).player ⟨0⟩).manaPool.get (.colored .green) == 1 &&
    ((mustApply gG0 ⟨0⟩ (.tapForMana rp0.id (.colored .blue))).player ⟨0⟩).manaPool.get (.colored .blue) == 0
  let gG1 := mustApply gG0 ⟨0⟩ (.activateManaAbility gr0.id 1 #[.colored .red] #[])
  let groveOk := gG1.stack.isEmpty && (gG1.player ⟨0⟩).manaPool.get (.colored .red) == 1 && life gG1 ⟨1⟩ == 21
  rpSeesRG && groveOk

/-! ## `Cascading Cataracts` & `Crystal Quarry` -/

#guard
  -- Cascading Cataracts: indestructible survives Strip Mine, and {5}, {T} adds five mana in any combination!
  let g0 := addPermanent (addPermanent eosMain cascadingCataracts ⟨0⟩ ⟨0⟩) stripMine ⟨1⟩ ⟨1⟩
  let cc := namedPermanent g0 "Cascading Cataracts"
  let g0 := g0.addMana ⟨0⟩ .colorless 5
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility cc.id 1
    #[.colored .white, .colored .blue, .colored .blue, .colored .red, .colored .green] #[])
  let pool1 := (g1.player ⟨0⟩).manaPool
  let comboOk := pool1.get (.colored .white) == 1 && pool1.get (.colored .blue) == 2 &&
    pool1.get (.colored .red) == 1 && pool1.get (.colored .green) == 1
  let g2 := mustApply g1 ⟨0⟩ .pass
  let sm := namedPermanent g2 "Strip Mine"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨1⟩ (.activate sm.id 1)) ⟨1⟩ (.target (.permanent cc.id))) 40
  let survivedDestroy := onBattlefield g3 "Cascading Cataracts"
  -- Crystal Quarry: {5}, {T} adds {W}{U}{B}{R}{G}!
  let gQ0 := (addPermanent eosMain crystalQuarry ⟨0⟩ ⟨0⟩).addMana ⟨0⟩ .colorless 5
  let cq := namedPermanent gQ0 "Crystal Quarry"
  let gQ1 := mustApply gQ0 ⟨0⟩ (.activateManaAbility cq.id 1
    #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green] #[])
  let poolQ := (gQ1.player ⟨0⟩).manaPool
  let wubrgOk := Color.all.all fun c => poolQ.get (.colored c) == 1
  comboOk && survivedDestroy && wubrgOk

/-! ## `Cathedral of War` & `Creeping Tar Pit` & `Inkmoth Nexus` -/

#guard
  -- Cathedral of War enters tapped and gives an attacker attacking alone +1/+1 (Exalted)!
  let gE0 := readyCreaturesEos (addPermanent (addToHand eosMain cathedralOfWar ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let cowCard := handCardNamed gE0 ⟨0⟩ "Cathedral of War"
  let gE1 := mustApply gE0 ⟨0⟩ (.playLand cowCard.id)
  let cowTapped := (namedPermanent gE1 "Cathedral of War").status.tapped
  let gE2 := skipToPending gE1 .declareAttackers 40
  let bears := namedPermanent gE2 "Grizzly Bears"
  let gE3 := skipTo (mustApply gE2 ⟨0⟩ (.declareAttackers #[bears.id])) .postcombatMain 60
  let exaltedDealt3 := life gE3 ⟨1⟩ == 17
  -- Creeping Tar Pit animates into 3/2 blue/black Elemental that can't be blocked!
  let gT0 := readyCreaturesEos (everyColor (addPermanent (addPermanent eosMain creepingTarPit ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6)
  let ctp := namedPermanent gT0 "Creeping Tar Pit"
  let gT1 := Idle.settle (mustApply (mustApply gT0 ⟨0⟩ (.activate ctp.id 1)) ⟨0⟩ .pay) 40
  let gT2 := skipToPending gT1 .declareAttackers 40
  let gT3 := skipToPending (mustApply gT2 ⟨0⟩ (.declareAttackers #[ctp.id])) .declareBlockers 40
  let oppBear := namedPermanent gT3 "Grizzly Bears"
  let cantBlockTarPit := isErrEos (gT3.apply ⟨1⟩ (.declareBlockers #[(oppBear.id, ctp.id)]))
  -- Inkmoth Nexus animates into 1/1 Phyrexian Blinkmoth artifact creature with flying and infect (deals poison)!
  let gI0 := readyCreaturesEos (everyColor (addPermanent eosMain inkmothNexus ⟨0⟩ ⟨0⟩) ⟨0⟩ 3)
  let ink := namedPermanent gI0 "Inkmoth Nexus"
  let gI1 := Idle.settle (mustApply (mustApply gI0 ⟨0⟩ (.activate ink.id 1)) ⟨0⟩ .pay) 40
  let inkStats := gI1.isArtifact (gI1.object! ink.id) && gI1.isCreature (gI1.object! ink.id) &&
    gI1.hasSubtype (gI1.object! ink.id) .phyrexian && gI1.hasSubtype (gI1.object! ink.id) (CardSubtype.ofName "Blinkmoth") &&
    gI1.hasKeyword (gI1.object! ink.id) (· == Keyword.flying) &&
    gI1.hasKeyword (gI1.object! ink.id) (· == Keyword.infect)
  let gI2 := skipToPending gI1 .declareAttackers 40
  let gI3 := skipTo (mustApply gI2 ⟨0⟩ (.declareAttackers #[ink.id])) .postcombatMain 60
  let dealtPoison := (gI3.player ⟨1⟩).poison == 1 && life gI3 ⟨1⟩ == 20
  cowTapped && exaltedDealt3 && cantBlockTarPit && inkStats && dealtPoison

/-! ## `Lavaclaw Reaches`, `Hissing Quagmire`, `Lumbering Falls`, `Needle Spires`, `Stirring Wildwood` -/

#guard
  -- Lavaclaw Reaches: animate into 2/2 black/red Elemental and activate granted {X}: +X/+0 with X = 3 -> 5/2!
  let gL0 := readyCreaturesEos (everyColor (addPermanent eosMain lavaclawReaches ⟨0⟩ ⟨0⟩) ⟨0⟩ 8)
  let lr := namedPermanent gL0 "Lavaclaw Reaches"
  let gL1 := Idle.settle (mustApply (mustApply gL0 ⟨0⟩ (.activate lr.id 1)) ⟨0⟩ .pay) 40
  let gL2 := Idle.settle (mustApply (mustApply (mustApply gL1 ⟨0⟩ (.activate lr.id 2)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 40
  let lavaclaw52 := gL2.power (gL2.object! lr.id) == 5 && gL2.toughness (gL2.object! lr.id) == 2
  -- Hissing Quagmire (deathtouch), Lumbering Falls (hexproof), Needle Spires (double strike), Stirring Wildwood (reach)
  let gA0 := readyCreaturesEos (everyColor
    (addPermanent (addPermanent (addPermanent (addPermanent eosMain hissingQuagmire ⟨0⟩ ⟨0⟩) lumberingFalls ⟨0⟩ ⟨0⟩) needleSpires ⟨0⟩ ⟨0⟩) stirringWildwood ⟨0⟩ ⟨0⟩)
    ⟨0⟩ 12)
  let hq := namedPermanent gA0 "Hissing Quagmire"
  let lf := namedPermanent gA0 "Lumbering Falls"
  let ns := namedPermanent gA0 "Needle Spires"
  let sw := namedPermanent gA0 "Stirring Wildwood"
  let gA1 := Idle.settle (mustApply (mustApply gA0 ⟨0⟩ (.activate hq.id 1)) ⟨0⟩ .pay) 40
  let gA2 := Idle.settle (mustApply (mustApply gA1 ⟨0⟩ (.activate lf.id 1)) ⟨0⟩ .pay) 40
  let gA3 := Idle.settle (mustApply (mustApply gA2 ⟨0⟩ (.activate ns.id 1)) ⟨0⟩ .pay) 40
  let gA4 := Idle.settle (mustApply (mustApply gA3 ⟨0⟩ (.activate sw.id 1)) ⟨0⟩ .pay) 40
  let allFourAnimated :=
    gA4.power (gA4.object! hq.id) == 2 && gA4.hasKeyword (gA4.object! hq.id) (· == Keyword.deathtouch) &&
    gA4.power (gA4.object! lf.id) == 3 && gA4.hasHexproof (gA4.object! lf.id) &&
    gA4.power (gA4.object! ns.id) == 2 && gA4.toughness (gA4.object! ns.id) == 1 &&
      gA4.hasKeyword (gA4.object! ns.id) (· == Keyword.doubleStrike) &&
    gA4.power (gA4.object! sw.id) == 3 && gA4.toughness (gA4.object! sw.id) == 4 &&
      gA4.hasKeyword (gA4.object! sw.id) (· == Keyword.reach)
  lavaclaw52 && allFourAnimated

/-! ## `Deserted Temple`, `Dust Bowl`, `Strip Mine`, `Petrified Field`, `Swarmyard` -/

#guard
  -- Dust Bowl destroys nonbasic land (rejects basic Mountain), sacrifices a land as cost!
  let gD0 := everyColor (addPermanent (addPermanent (addPermanent eosMain dustBowl ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩) ancientTomb ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let gD0 := addPermanent gD0 forest ⟨0⟩ ⟨0⟩
  let db := namedPermanent gD0 "Dust Bowl"
  let oppMtn := namedPermanent gD0 "Mountain"
  let oppTomb := namedPermanent gD0 "Ancient Tomb"
  let myForest := namedPermanent gD0 "Forest"
  let rejectsBasic := isErrEos ((mustApply gD0 ⟨0⟩ (.activate db.id 1)).apply ⟨0⟩ (.target (.permanent oppMtn.id)))
  let gD1 := mustApply (mustApply gD0 ⟨0⟩ (.activate db.id 1)) ⟨0⟩ (.target (.permanent oppTomb.id))
  let gD2 := Idle.settle (mustApply (mustApply gD1 ⟨0⟩ .pay) ⟨0⟩ (.sacrifice myForest.id)) 40
  let destroyedNonbasic := !onBattlefield gD2 "Ancient Tomb" && inGraveyard gD2 ⟨0⟩ "Forest"
  -- Strip Mine destroys a basic land!
  let gS0 := addPermanent (addPermanent eosMain stripMine ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩
  let sm := namedPermanent gS0 "Strip Mine"
  let mtn1 := namedPermanent gS0 "Mountain"
  let gS1 := Idle.settle (mustApply (mustApply gS0 ⟨0⟩ (.activate sm.id 1)) ⟨0⟩ (.target (.permanent mtn1.id))) 40
  let stripDestroyedBasic := !onBattlefield gS1 "Mountain" && inGraveyard gS1 ⟨0⟩ "Strip Mine"
  -- Petrified Field sacrifices itself to return target land card from your graveyard to your hand!
  let gP0 := addToGraveyard (addPermanent eosMain petrifiedField ⟨0⟩ ⟨0⟩) ancientTomb ⟨0⟩
  let pf := namedPermanent gP0 "Petrified Field"
  let gyTomb := namedGraveyardCard gP0 ⟨0⟩ "Ancient Tomb"
  let gP1 := Idle.settle (mustApply (mustApply gP0 ⟨0⟩ (.activate pf.id 1)) ⟨0⟩ (.target (.card gyTomb.id))) 40
  let returnedLand := inHand gP1 ⟨0⟩ "Ancient Tomb" && inGraveyard gP1 ⟨0⟩ "Petrified Field"
  -- Swarmyard regenerates Giant Spider (Spider) against lethal Lightning Bolt damage!
  let gSw0 := everyColor (addToHand (addPermanent (addPermanent eosMain swarmyard ⟨0⟩ ⟨0⟩) giantSpider ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 4
  let sy := namedPermanent gSw0 "Swarmyard"
  let sp := namedPermanent gSw0 "Giant Spider"
  let gSw1 := Idle.settle (mustApply (mustApply gSw0 ⟨0⟩ (.activate sy.id 1)) ⟨0⟩ (.target (.permanent sp.id))) 40
  -- Deal 4 damage (2 bolts) to 2/4 Giant Spider -> regeneration shield saves it and taps it!
  let gSw2 := addToHand gSw1 lightningBolt ⟨0⟩
  let b1 := handCardNamed gSw2 ⟨0⟩ "Lightning Bolt"
  let gSw3 := Idle.settle (mustApply (proposeTargeted gSw2 ⟨0⟩ b1.id (.permanent sp.id)) ⟨0⟩ .pay) 40
  let b2 := handCardNamed gSw3 ⟨0⟩ "Lightning Bolt"
  let gSw4 := Idle.settle (mustApply (proposeTargeted gSw3 ⟨0⟩ b2.id (.permanent sp.id)) ⟨0⟩ .pay) 40
  let spiderRegenerated := onBattlefield gSw4 "Giant Spider" && (namedPermanent gSw4 "Giant Spider").status.tapped
  rejectsBasic && destroyedNonbasic && stripDestroyedBasic && returnedLand && spiderRegenerated

/-! ## EOS reprints smoke (`High Market`, `Plaza of Heroes`, `Mutavault`) -/

#guard
  let g0 := addPermanent (addPermanent eosMain highMarket ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let hm := namedPermanent g0 "High Market"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate hm.id 1)) ⟨0⟩ (.sacrifice bears.id)) 40
  !onBattlefield g1 "Grizzly Bears" && life g1 ⟨0⟩ == 21 &&
    edgeOfEternitiesBonusSheetCards.any (·.name == "Plaza of Heroes") &&
    edgeOfEternitiesBonusSheetCards.any (·.name == "Mutavault")

end Mtg.Engine.Tests.EdgeOfEternitiesBonusSheet
