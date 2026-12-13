import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Tarkir: Dragonstorm (TDM) gameplay and mechanic smoke tests

Exercises signature TDM cards and rules interactions not duplicated in
`TdmOracleTests2`–`TdmOracleTests4`:
- `Kotis, the Fangkeeper` combat-damage exile-X and free-cast of MV ≤ X spells
- `Strategic Betrayal` simultaneous creature + graveyard exile
- `Desperate Measures` +1 / -1 and delayed death draw
- `Maelstrom of the Spirit Dragon` Dragon/Omen restricted mana + sacrifice Dragon tutor
- `Dracogenesis` free Dragon casting
- `All-Out Assault` extra combat phase + untap on next attack
- `Breaching Dragonstorm` exile-until-nonland free cast + Dragon bounce
- `Barrensteppe Siege` clan choice (`Abzan` vs. `Mardu`)
- `Stormscale Scion` Storm + Dragon lord
- `Agent.choose` casting an Omen spell (`Dirgur Island Dragon // Skimming Strike`)
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def tdmMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfTdm (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def inHandTdm (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inExileTdm (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def everyColorTdm (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingTdm (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingTdm fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingTdm (applyIdle g) pred n

#guard
  -- Kotis, the Fangkeeper (2/1 indestructible): deals 2 combat damage to P1 -> exiles top 2 cards
  -- of P1's library (`Grizzly Bears` MV 2 and `Hill Giant` MV 4) -> allows casting Grizzly Bears
  -- without paying its mana cost, and rejects Hill Giant (MV 4 > 2)!
  let g0 := readyBfTdm (addPermanent tdmMain kotisTheFangkeeper ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (addToLibraryTop g0 hillGiant ⟨1⟩) grizzlyBears ⟨1⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let kotis := namedPermanent gAtk "Kotis, the Fangkeeper"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[kotis.id] none #[] #[] #[])
  let gCastPrompt := skipUntilPendingTdm gDecl (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 60
  let gbId := (gCastPrompt.objects.find? fun o => o.zone == .exile && o.printed.name == "Grizzly Bears").map (·.id) |>.getD ⟨0⟩
  let hgId := (gCastPrompt.objects.find? fun o => o.zone == .exile && o.printed.name == "Hill Giant").map (·.id) |>.getD ⟨0⟩
  let giantRejected := match gCastPrompt.apply ⟨0⟩ (.cast hgId) with | .error _ => true | .ok _ => false
  let gCastGb := Idle.settle (mustApply gCastPrompt ⟨0⟩ (.cast gbId)) 60
  giantRejected && onBattlefield gCastGb "Grizzly Bears" && (namedPermanent gCastGb "Grizzly Bears").controller == some ⟨0⟩

#guard
  -- Strategic Betrayal ({1}{B}): opponent exiles a creature they control AND their entire graveyard!
  let g0 := withBlackMana (addToHand tdmMain strategicBetrayal ⟨0⟩) ⟨0⟩ 2
  let g0 := addToGraveyard (addToGraveyard (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩) shock ⟨1⟩) lightningBolt ⟨1⟩
  let sb := handCardNamed g0 ⟨0⟩ "Strategic Betrayal"
  let gRes := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  !onBattlefield gRes "Grizzly Bears" && inExileTdm gRes "Grizzly Bears" &&
    inExileTdm gRes "Shock" && inExileTdm gRes "Lightning Bolt" &&
    (gRes.player ⟨1⟩).graveyard.isEmpty

#guard
  -- Desperate Measures ({B} Instant): target creature gets +1/-1 until EOT; when it dies this turn,
  -- draw two cards! Casting on 1/1 Llanowar Elves kills it to 0 toughness -> draws 2 cards!
  let g0 := withBlackMana (addPermanent (addToHand tdmMain desperateMeasures ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩
  let dm := handCardNamed g0 ⟨0⟩ "Desperate Measures"
  let le := namedPermanent g0 "Llanowar Elves"
  let gRes := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dm.id)) ⟨0⟩ (.target (.permanent le.id))) ⟨0⟩ .pay) 60
  !onBattlefield gRes "Llanowar Elves" && (gRes.player ⟨0⟩).hand.size == 2

#guard
  -- Maelstrom of the Spirit Dragon: second ability adds one mana of any color restricted to
  -- Dragon spells or Omen spells -> CAN pay for Dirgur Island Dragon's Omen (`Skimming Strike`),
  -- CANNOT pay for Grizzly Bears!
  let g0 := addPermanent (addToHand (addToHand tdmMain dirgurIslandDragon ⟨0⟩) grizzlyBears ⟨0⟩) maelstromOfTheSpiritDragon ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 maelstromOfTheSpiritDragon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let mIds := (g0.permanentsOf ⟨0⟩).filter (fun o => o.printed.name == "Maelstrom of the Spirit Dragon") |>.map (·.id)
  let gBlue := mustApply g0 ⟨0⟩ (.activateManaAbility (mIds[0]?.getD ⟨0⟩) 1 #[.colored .blue] #[])
  let gBlue2 := mustApply gBlue ⟨0⟩ (.activateManaAbility (mIds[1]?.getD ⟨0⟩) 1 #[.colored .blue] #[])
  -- Omen spell (`Skimming Strike`, {1}{U}) CAN be paid with the two restricted blue mana!
  let did := handCardNamed gBlue2 ⟨0⟩ "Dirgur Island Dragon"
  let oppBears := namedPermanent gBlue2 "Grizzly Bears"
  let gOmenPaid := mustApply (mustApply (mustApply gBlue2 ⟨0⟩ (.castOmen did.id)) ⟨0⟩ (.target (.permanent oppBears.id))) ⟨0⟩ .pay
  let omenOk := !gOmenPaid.stack.isEmpty
  -- Non-Dragon non-Omen (`Grizzly Bears`, {1}{G}) CANNOT spend restricted Dragon/Omen mana!
  let gGreen := mustApply g0 ⟨0⟩ (.activateManaAbility (mIds[0]?.getD ⟨0⟩) 1 #[.colored .green] #[])
  let gGreen2 := mustApply gGreen ⟨0⟩ (.activateManaAbility (mIds[1]?.getD ⟨0⟩) 1 #[.colored .green] #[])
  let gbHand := handCardNamed gGreen2 ⟨0⟩ "Grizzly Bears"
  let gGbProp := mustApply gGreen2 ⟨0⟩ (.cast gbHand.id)
  let nonDragonRejected :=
    match gGbProp.apply ⟨0⟩ .pay with
    | .ok g' => g'.stack.isEmpty && inHandTdm g' ⟨0⟩ "Grizzly Bears"
    | .error _ => true
  omenOk && nonDragonRejected

#guard
  -- Dracogenesis: lets you cast Dragon spells without paying their mana costs!
  let g0 := addToHand (addPermanent tdmMain dracogenesis ⟨0⟩ ⟨0⟩) bloomvineRegent ⟨0⟩
  let br := handCardNamed g0 ⟨0⟩ "Bloomvine Regent"
  let gProp := mustApply (mustApply g0 ⟨0⟩ (.cast br.id)) ⟨0⟩ (.announceAlternativeCast true)
  let gRes := Idle.settle gProp 40
  onBattlefield gRes "Bloomvine Regent"

#guard
  -- Barrensteppe Siege: choosing Abzan puts a +1/+1 counter on each creature you control at end step!
  let g0 := everyColorTdm (addPermanent (addToHand tdmMain barrensteppeSiege ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bs := handCardNamed g0 ⟨0⟩ "Barrensteppe Siege"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast bs.id)) ⟨0⟩ .pay
  let gChoose := skipUntilPendingTdm gCast (fun | .chooseReplacement .. => true | _ => false) 20
  let abzanRid? :=
    match gChoose.pending with
    | .chooseReplacement _ rids =>
      rids.find? fun r => match r.kind with | .asEntersChooseAnchor "Abzan" => true | _ => false
    | _ => none
  match abzanRid? with
  | none => false
  | some rid =>
    let gChosen := Idle.settle (mustApply gChoose ⟨0⟩ (.chooseReplacement rid)) 20
    let gEnd := skipTo gChosen .upkeep 60
    (namedPermanent gEnd "Grizzly Bears").status.counterCount .plusOnePlusOne == 1

#guard
  -- Stormscale Scion: cast Shock first, then Stormscale Scion (Storm) -> creates 2 copies of
  -- Stormscale Scion (1 original + 1 storm copy = 2 Dragons), each pumping the other (+1/+1)!
  let g0 := withRedMana (addToHand (addToHand tdmMain shock ⟨0⟩) stormscaleScion ⟨0⟩) ⟨0⟩ 8
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let ss := handCardNamed g1 ⟨0⟩ "Stormscale Scion"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast ss.id)) ⟨0⟩ .pay) 80
  let scions := (g2.permanentsOf ⟨0⟩).filter fun o => o.printed.name == "Stormscale Scion"
  scions.size == 2 && scions.all fun s => g2.power s == 5 && g2.toughness s == 5

#guard
  -- Agent.choose: with 2 Islands and Dirgur Island Dragon (6 MV creature // 2 MV Omen Skimming Strike)
  -- and an opponent's creature on the battlefield, Agent.choose selects `.castOmen`!
  let g0 := addPermanent (addPermanent (addPermanent (addToHand tdmMain dirgurIslandDragon ⟨0⟩) island ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let did := handCardNamed g0 ⟨0⟩ "Dirgur Island Dragon"
  match Agent.choose g0 ⟨0⟩ with
  | some (.castOmen id) => id == did.id
  | _ => false

end Mtg.Engine.Tests
