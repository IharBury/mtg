import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Lorwyn Eclipsed Commander (ECC) judge rulings (part 3)

Live `Game` checks for official Gatherer ECC Oracle rulings covering:
- `Vraska, Betrayal's Sting` / **Compleated** (`4572–4576`, CR 702.150):
  paying `{B}` -> 6 loyalty vs. paying 2 life for `{B/P}` -> 4 loyalty (`4575`),
  MV is always 6 (`4572`), CR 616.1 interactive ordering with `Doubling Season`
  (8 vs. 10 loyalty, `4574`), `[-2]` turning target creature into a Treasure artifact
  losing all other types/subtypes/abilities while retaining supertypes (`4576`),
  and `[-9]` giving poison counters equal to `9 - current` (`4573`).
- `Tree of Perdition` (`4568–4570`): exchanges toughness with target opponent's
  life total (Layer 7b toughness-only), `+1/+1` counters apply on top of the
  exchanged base toughness (`4568`), and leaving battlefield before resolution
  causes exchange to do nothing (`4569`).
- `Nesting Grounds` (`4516–4519`): chooses counter kind on resolution, moves
  cross-type counters (e.g. `+1/+1` counter onto a land), fizzles if either
  target becomes illegal (`4516`).
- `Oft-Nabbed Goat` (`4520`): only opponents of current controller may activate
  its gain-control ability; control flip swaps who may activate.
- `Everlasting Torment` (`4449–4450`): all damage (combat & noncombat spells)
  dealt as wither (`-1 / -1` counters on creatures), life can't be gained,
  damage can't be prevented.
- `Flourishing Defenses` (`4458–4459`): triggers once for EACH `-1 / -1` counter
  put on a creature (including ETB with multiple `-1 / -1` counters).
- `Primal Beyond` & `Smokebraider` (`4526–4527`, `4558–4560`): mana restricted
  to Elemental spells or abilities of Elemental permanents on the battlefield.
-/

namespace Mtg.Engine.EccRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eccMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-- Pass priority until a player choice is pending or the stack empties. -/
private def passUntilPending (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPending (mustApply g g.priority .pass) n

private def advanceToPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 4572–4576 — `Vraska, Betrayal's Sting` & Compleated (CR 702.150) -/

#guard (eccRuling 4572).comment.contains "Vraska's mana value is always 6"
#guard (eccRuling 4574).comment.contains "Other replacement effects that would change the number of loyalty counters"
#guard (eccRuling 4575).comment.contains "whether a player chose to pay 2 life for a Phyrexian mana symbol"
#guard (eccRuling 4576).comment.contains "will be only a Treasure artifact. It will retain any supertypes"

#guard
  -- Branch A: pay {4}{B}{B} (decline paying 2 life for {B/P}) -> enters with 6 loyalty (4575).
  -- Branch B: pay {4}{B} + 2 life (accept paying 2 life for {B/P}) -> Compleated enters with 4 loyalty!
  let g0 := everyColor (addToHand eccMain3 vraskaBetrayalsSting ⟨0⟩) ⟨0⟩ 8
  let vr := handCardNamed g0 ⟨0⟩ "Vraska, Betrayal's Sting"
  -- Branch A: decline Phyrexian life
  let gA1 := mustApply g0 ⟨0⟩ (.cast vr.id)
  let gA2 := Idle.settle (mustApply (mustApply gA1 ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  let loyMana := (namedPermanent gA2 "Vraska, Betrayal's Sting").status.loyaltyCounters
  let mvAlwaysSix := gA2.objectManaValue (namedPermanent gA2 "Vraska, Betrayal's Sting") == 6
  -- Branch B: accept Phyrexian life (pay 2 life)
  let gB1 := mustApply g0 ⟨0⟩ (.cast vr.id)
  let gB2 := Idle.settle (mustApply (mustApply gB1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let loyLife := (namedPermanent gB2 "Vraska, Betrayal's Sting").status.loyaltyCounters
  mvAlwaysSix && loyMana == 6 && loyLife == 4 && life gB2 ⟨0⟩ == 18

#guard
  -- Ruling 4574: Compleated + Doubling Season interactive CR 616.1 ordering!
  -- Order 1 (Compleated first, then Doubling Season): (6 - 2) * 2 = 8 loyalty.
  -- Order 2 (Doubling Season first, then Compleated): 6 * 2 - 2 = 10 loyalty.
  let g0 := addPermanent (everyColor (addToHand eccMain3 vraskaBetrayalsSting ⟨0⟩) ⟨0⟩ 8) doublingSeason ⟨0⟩ ⟨0⟩
  let vr := handCardNamed g0 ⟨0⟩ "Vraska, Betrayal's Sting"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast vr.id)) ⟨0⟩ .accept) ⟨0⟩ .pay
  let g2 := passUntilPending g1 10
  let choices :=
    match g2.pending with
    | .chooseReplacement ⟨0⟩ cs => cs
    | _ => #[]
  let compChoice? := choices.find? (·.kind == .compleatedMinusLoyalty)
  let dblChoice? := choices.find? (·.kind != .compleatedMinusLoyalty)
  match compChoice?, dblChoice? with
  | some cc, some dc =>
    let gCompFirst := Idle.settle (mustApply g2 ⟨0⟩ (.chooseReplacement cc)) 40
    let gDblFirst := Idle.settle (mustApply g2 ⟨0⟩ (.chooseReplacement dc)) 40
    let l8 := (namedPermanent gCompFirst "Vraska, Betrayal's Sting").status.loyaltyCounters
    let l10 := (namedPermanent gDblFirst "Vraska, Betrayal's Sting").status.loyaltyCounters
    l8 == 8 && l10 == 10
  | _, _ => false

#guard
  -- Ruling 4576 & 4573: Vraska [-2] turns a legendary creature into a Legendary Treasure Artifact
  -- with ONLY "{T}, Sacrifice: Add one mana of any color", and [-9] sets poison to 9!
  let g0 := addPermanent (addPermanent eccMain3 vraskaBetrayalsSting ⟨0⟩ ⟨0⟩) ashlingTheLimitless ⟨1⟩ ⟨1⟩
  let vr := namedPermanent g0 "Vraska, Betrayal's Sting"
  let ash := namedPermanent g0 "Ashling, the Limitless"
  -- Give Vraska 10 loyalty counters so we can test [-2] and [-9] cleanly
  let g1 := g0.recordPutCounters vr.id .loyalty 10
  -- Activate [-2] targeting Ashling, the Limitless (ability idx 1; 0 mana cost completes on target)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate vr.id 1)) ⟨0⟩ (.target (.permanent ash.id))) 40
  let ashAfter := namedPermanent g2 "Ashling, the Limitless"
  let isOnlyTreasureArt :=
    g2.types ashAfter == #[.artifact] &&
      g2.subtypes ashAfter == #[.treasure] &&
      (g2.supertypes ashAfter).contains .legendary &&
      (g2.activatedAbilitiesOf ashAfter).size == 1 &&
      (g2.triggeredAbilities ashAfter).isEmpty &&
      (g2.staticAbilities ashAfter).isEmpty
  -- Also test [-9] on opponent with 2 poison counters -> gains 7 more -> total 9!
  let gP0 := g1.record (GameEvent.poisoned g1.turnNumber ⟨1⟩ 2 (cause := .oneShotEffect))
  let gP1 := Idle.settle (mustApply (mustApply gP0 ⟨0⟩ (.activate vr.id 2)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  isOnlyTreasureArt && (gP1.player ⟨1⟩).poison == 9

/-! ## 4568–4570 — `Tree of Perdition` (toughness-life exchange + Layer 7c counters + LTB) -/

#guard (eccRuling 4568).comment.contains "Any toughness-modifying effects, counters, Auras, or Equipment will apply after"
#guard (eccRuling 4569).comment.contains "If Tree of Perdition isn't on the battlefield when the ability resolves"

#guard
  -- Tree of Perdition (0/13) with two +1/+1 counters (2/15) exchanges with opponent at 7 life:
  -- Tree's base toughness becomes 7 -> with two +1/+1 counters it becomes 2/9!
  -- Opponent's life becomes 15 (former toughness of Tree)! (Rulings 4568 & 4570)
  let g0 := addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := g0.recordPutCounters tree.id .plusOnePlusOne 2
  let g2 := g1.loseLife ⟨1⟩ 13 -- opp life 20 -> 7
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let treeAfter := namedPermanent g3 "Tree of Perdition"
  life g3 ⟨1⟩ == 15 && g3.power treeAfter == 2 && g3.toughness treeAfter == 9

#guard
  -- Ruling 4569: If Tree of Perdition leaves the battlefield before resolution, exchange does nothing!
  let g0 := addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let (g2, _) := g1.move tree.id (.graveyard ⟨0⟩) none
  let g3 := Idle.settle g2 40
  life g3 ⟨1⟩ == 20

#guard
  -- CR 701.12g / 701.12a / 119.8: When opponent's life (20) > Tree's toughness (13) and opponent
  -- can't lose life, BOTH halves of the exchange are skipped (life stays 20, toughness stays 13),
  -- and the player also can't pay >0 life (CR 119.8).
  let cantLosePerm : CardDef :=
    fromOracle ["Platinum Emperion Test", "{2}", "Artifact", "Players can't lose life."]
  let g0 := addPermanent (addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩) cantLosePerm ⟨1⟩ ⟨1⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let payBlocked := !g0.canPayLife ⟨1⟩ 1 && g0.canPayLife ⟨1⟩ 0
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let treeAfter := namedPermanent g1 "Tree of Perdition"
  payBlocked && life g1 ⟨1⟩ == 20 && g1.toughness treeAfter == 13

#guard
  -- CR 701.12g / 701.12a / 119.7: When opponent's life (7) < Tree's toughness (13) and players
  -- can't gain life (Everlasting Torment), BOTH halves of the exchange are skipped (life stays 7,
  -- toughness stays 13).
  let g0 := addPermanent (addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩) everlastingTorment ⟨0⟩ ⟨0⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := g0.loseLife ⟨1⟩ 13 -- opp life 20 -> 7
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let treeAfter := namedPermanent g2 "Tree of Perdition"
  life g2 ⟨1⟩ == 7 && g2.toughness treeAfter == 13

#guard
  -- CR 119.8 / 120.3a: Combat damage to a player under static "Players can't lose life." and
  -- "Your life total can't change." still records combat damage dealt, without reducing life.
  let cantLosePerm : CardDef :=
    fromOracle ["Cant Lose Life Test", "{2}", "Artifact", "Players can't lose life."]
  let cantChangePerm : CardDef :=
    fromOracle ["Life Cant Change Test", "{2}", "Artifact", "Your life total can't change."]
  let runCombat (perm : CardDef) : Bool :=
    let g0 := addPermanent (addPermanent eccMain3 grizzlyBears ⟨0⟩ ⟨0⟩) perm ⟨1⟩ ⟨1⟩
    let bears := namedPermanent g0 "Grizzly Bears"
    let g0 : Game := { g0 with objects := g0.objects.map fun o =>
      if o.id == bears.id then { o with status := { o.status with summoningSick := false } } else o }
    let gComb := g0.beginStep .declareAttackers
    let gAtk := mustApply gComb ⟨0⟩ (.declareAttackers #[bears.id] none)
    let gEnd := skipTo gAtk .postcombatMain 40
    let dmgRecorded := gEnd.events.any fun ev =>
      match ev.change with
      | .rules (.damage (.dealt pkts)) =>
        pkts.any fun pkt => pkt.combat && pkt.amount == 2 && pkt.recipient == .player ⟨1⟩
      | _ => false
    dmgRecorded && life gEnd ⟨1⟩ == 20
  runCombat cantLosePerm && runCombat cantChangePerm

#guard
  -- CR 119.8: Simultaneous "Each player loses 2 life." (.loseLifeEach) honors static
  -- "Players can't lose life." and "Your life total can't change.".
  let cantLosePerm : CardDef :=
    fromOracle ["Cant Lose Life Test", "{2}", "Artifact", "Players can't lose life."]
  let cantChangePerm : CardDef :=
    fromOracle ["Life Cant Change Test", "{2}", "Artifact", "Your life total can't change."]
  let drainSpell : CardDef :=
    fromOracle ["Each Loses 2 Test", "{1}", "Sorcery", "Each player loses 2 life."]
  let g0 := everyColor (addToHand (addPermanent eccMain3 cantLosePerm ⟨0⟩ ⟨0⟩) drainSpell ⟨0⟩) ⟨0⟩ 3
  let sp0 := handCardNamed g0 ⟨0⟩ "Each Loses 2 Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp0.id)) ⟨0⟩ .pay) 30
  let g2 := everyColor (addToHand (addPermanent eccMain3 cantChangePerm ⟨1⟩ ⟨1⟩) drainSpell ⟨0⟩) ⟨0⟩ 3
  let sp2 := handCardNamed g2 ⟨0⟩ "Each Loses 2 Test"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast sp2.id)) ⟨0⟩ .pay) 30
  life g1 ⟨0⟩ == 20 && life g1 ⟨1⟩ == 20 && life g3 ⟨0⟩ == 18 && life g3 ⟨1⟩ == 20

#guard
  -- CR 119.8 / 120.4c: Deferred clamped damage loss (damageReducesLifeToAtLeastOne) still
  -- skips life loss under static "Players can't lose life.".
  let cantLosePerm : CardDef :=
    fromOracle ["Cant Lose Life Test", "{2}", "Artifact", "Players can't lose life."]
  let g0 := (addPermanent eccMain3 cantLosePerm ⟨1⟩ ⟨1⟩).createEffect
    (.playerRule ⟨1⟩ .damageReducesLifeToAtLeastOne .untilEndOfTurn)
  let g1 := g0.dealDamageToPlayer ⟨1⟩ 5 (source := none) (suppressLifelink := true)
  let g2 := g1.applyDeferredClampedDamageLossSince 0 false
  life g2 ⟨1⟩ == 20

#guard
  -- CR 810.9g / 810.9h: In Two-Headed Giant (players 0 & 1 are teammates), static
  -- "You can't lose life." and "You can't gain life." controlled by player 0 propagate
  -- to teammate player 1 (blocking life gain, life loss, damage life loss, and >0 life payment).
  let youCantLose : CardDef :=
    fromOracle ["You Cant Lose Test", "{2}", "Artifact", "You can't lose life."]
  let youCantGain : CardDef :=
    fromOracle ["You Cant Gain Test", "{2}", "Artifact", "You can't gain life."]
  let gLose0 := addPermanent miniTwoHeadedGiant youCantLose ⟨0⟩ ⟨0⟩
  let gLose1 := gLose0.loseLife ⟨1⟩ 4
  let gLose2 := gLose1.dealDamageToPlayer ⟨1⟩ 3 (source := none)
  let loseOk :=
    gLose0.playerCantLoseLife ⟨0⟩ && gLose0.playerCantLoseLife ⟨1⟩ &&
      !gLose0.playerCantLoseLife ⟨2⟩ &&
      !gLose0.canPayLife ⟨1⟩ 1 && gLose0.canPayLife ⟨1⟩ 0 &&
      life gLose1 ⟨1⟩ == 30 && life gLose2 ⟨1⟩ == 30
  let gGain0 := addPermanent miniTwoHeadedGiant youCantGain ⟨0⟩ ⟨0⟩
  let gGain1 := gGain0.gainLife ⟨1⟩ 5
  let gainOk :=
    gGain0.playerCantGainLife ⟨0⟩ && gGain0.playerCantGainLife ⟨1⟩ &&
      !gGain0.playerCantGainLife ⟨2⟩ &&
      life gGain1 ⟨1⟩ == 30
  loseOk && gainOk

/-! ## 4516–4519 — `Nesting Grounds` (move any counter between permanents) -/

#guard (eccRuling 4517).comment.contains "+1/+1 counters on lands"
#guard (eccRuling 4519).comment.contains "choose which kind of counter to move as that ability resolves"

#guard
  -- Move a +1/+1 counter from Grizzly Bears onto a Forest (cross-type counter move, 4517 & 4519).
  let g0 := everyColor (addPermanent (addPermanent (addPermanent eccMain3 nestingGrounds ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let ng := namedPermanent g0 "Nesting Grounds"
  let bears := namedPermanent g0 "Grizzly Bears"
  let land := namedPermanent g0 "Forest"
  let g1 := g0.recordPutCounters bears.id .plusOnePlusOne 1
  let g2 := g1.recordPutCounters bears.id .trample 1
  -- Activate Nesting Grounds's second ability (idx 1) targeting Bears and Forest
  let g3 := passUntilPending (mustApply (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate ng.id 1)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ (.target (.permanent land.id))) ⟨0⟩ .pay) 10
  -- Choose the +1/+1 counter on resolution!
  let plusIdx :=
    match g3.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.counterModify _ kinds _)) =>
      (kinds.findIdx? (· == .plusOnePlusOne)).getD 0
    | _ => 0
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.chooseMode plusIdx)) 40
  let bearsAfter := namedPermanent g4 "Grizzly Bears"
  let landAfter := namedPermanent g4 "Forest"
  bearsAfter.status.plusOnePlusOne == 0 && bearsAfter.status.trampleCounters == 1 &&
    landAfter.status.plusOnePlusOne == 1

/-! ## 4520 — `Oft-Nabbed Goat` (opponents-only activation follows current controller) -/

#guard (eccRuling 4520).comment.contains "Only the opponents of Oft-Nabbed Goat's controller can activate"

#guard
  let g0 := everyColor (addPermanent eccMain3 oftNabbedGoat ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let goat := namedPermanent g0 "Oft-Nabbed Goat"
  -- Controller (player 0) CANNOT activate {1}: Gain control
  let ctrlBlocked := isErr (g0.apply ⟨0⟩ (.activate goat.id 0))
  -- Advance to opponent's (player 1's) main phase (sorcery speed!) -> opponent CAN activate and steal the Goat!
  let g1 := everyColor (advanceToPlayerMain g0 ⟨1⟩) ⟨1⟩ 3
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨1⟩ (.activate goat.id 0)) ⟨1⟩ .pay) 40
  let goatStolen := g2.controllerOf (namedPermanent g2 "Oft-Nabbed Goat") == some ⟨1⟩
  -- Advance back to player 0's main phase -> player 0 (now opponent of controller!) CAN steal it back!
  let g3 := everyColor (advanceToPlayerMain g2 ⟨0⟩) ⟨0⟩ 3
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.activate goat.id 0)) ⟨0⟩ .pay) 40
  let goatBack := g4.controllerOf (namedPermanent g4 "Oft-Nabbed Goat") == some ⟨0⟩
  ctrlBlocked && goatStolen && goatBack

/-! ## 4449–4450 — `Everlasting Torment` (global wither + no life gain) -/

#guard (eccRuling 4450).comment.contains "Wither works everywhere"

#guard
  -- Lightning Bolt deals 3 damage to Craw Wurm (6/4) with Everlasting Torment on battlefield:
  -- dealt as three -1/-1 counters instead of marked damage (becomes 3/1 with 0 marked damage)!
  let g0 := everyColor (addToHand (addPermanent (addPermanent eccMain3 everlastingTorment ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent cw.id))) ⟨0⟩ .pay) 40
  let cwAfter := namedPermanent g1 "Craw Wurm"
  cwAfter.status.minusOneMinusOne == 3 && cwAfter.status.damage == 0 &&
    g1.power cwAfter == 3 && g1.toughness cwAfter == 1

/-! ## 4458–4459 — `Flourishing Defenses` (triggers once per minus-one/minus-one counter) -/

#guard (eccRuling 4459).comment.contains "triggers once for each -1/-1 counter"

#guard
  -- Casting Black Sun's Zenith with X=2 puts two -1/-1 counters on Craw Wurm -> triggers
  -- Flourishing Defenses TWICE -> creates two 1/1 Elf Warrior tokens!
  let g0 := everyColor (addToHand (addPermanent (addPermanent eccMain3 flourishingDefenses ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) blackSunsZenith ⟨0⟩) ⟨0⟩ 6
  let bsz := handCardNamed g0 ⟨0⟩ "Black Sun's Zenith"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bsz.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  -- Let Black Sun's Zenith resolve and accept both Flourishing Defenses triggers!
  let g2 := passUntilPending g1 10
  let g2 :=
    match g2.pending with
    | .chooseTriggerToStack ⟨0⟩ =>
      let order := Array.range (g2.waitingTriggersOf ⟨0⟩).size
      passUntilPending (mustApply g2 ⟨0⟩ (.stackTriggers order)) 10
    | _ => g2
  let g3 := passUntilPending (mustApply g2 ⟨0⟩ .accept) 10
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
  creaturesNamed g4 "Elf Warrior" == 2

/-! ## 4526–4527, 4558–4560 — `Primal Beyond` & `Smokebraider` (battlefield-only Elemental ability mana) -/

#guard (eccRuling 4526).comment.contains "Elemental sources that aren't on the battlefield"
#guard (eccRuling 4559).comment.contains "Elemental sources that aren't on the battlefield"

#guard
  -- Smokebraider's restricted mana ({any}{any} Elemental spell or ability of Elemental permanent)
  -- CAN pay for Elemental spell (Foundation Breaker) AND activated ability of Elemental on battlefield
  -- (Incandescent Soulstoke), CANNOT pay for non-Elemental Grizzly Bears or cycling an Elemental from hand!
  let g0 := addPermanent eccMain3 smokebraider ⟨0⟩ ⟨0⟩
  let sb := namedPermanent g0 "Smokebraider"
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == sb.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility sb.id 0 #[.colored .red, .colored .green] #[])
  let pool := (g1.player ⟨0⟩).manaPool
  let bearsSpend : ManaSpend := { spell := true, types := #[.creature], subtypes := #[.bear] }
  let elemSpellSpend : ManaSpend := { spell := true, types := #[.creature], subtypes := #[.elemental] }
  let elemBfAbSpend : ManaSpend :=
    { spell := false, abilitySourceTypes := #[.creature], abilitySourceSubtypes := #[.elemental],
      abilitySourceOnBattlefield := true }
  let elemHandAbSpend : ManaSpend :=
    { spell := false, abilitySourceTypes := #[.creature], abilitySourceSubtypes := #[.elemental],
      abilitySourceOnBattlefield := false }
  let costRG : ManaCost := { symbols := #[.colored .red, .colored .green] }
  !pool.canPay costRG bearsSpend &&
    pool.canPay costRG elemSpellSpend &&
    pool.canPay costRG elemBfAbSpend &&
    !pool.canPay costRG elemHandAbSpend

end Mtg.Engine.EccRulingTests
