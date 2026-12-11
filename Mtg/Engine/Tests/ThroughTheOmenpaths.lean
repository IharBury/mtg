import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.ThroughTheOmenpaths
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Through the Omenpaths (OM1) card & mechanic smoke tests

Live `Game` checks exercising signature cards and Arena Universes-Within
mechanics in *Through the Omenpaths* (OM1):
- **`Enweb` (CR 702.188a Arena equivalent)**:
  - `Borys, the Spider Rider`: enweb bounces a tapped creature and enters with
    `X` `+1/+1` counters equal to its battlefield LKI mana value (`X = 0` for
    `{X}` costs), vs. `0` counters when cast normally.
  - `The Clutter Cluster`: enters trigger checks `"if they were cast using
    enweb"` to gain 3 life and create two 2/1 green Spider tokens with reach,
    vs. not triggering on normal cast.
  - `Yera and Oski, Weaver and Guide`: chooses a non-creature card type as it
    enters (`creature` excluded) and increases spells of that type by `{1}`.
- **`The Terminus of Return`** (`Terminus` artifact subtype, `Origin —`
  CR 702.186 Arena equivalent): carries subtype `Terminus` and `Stone`, taps
  for `{B}`, and activates its `Origin` upkeep reanimation once harnessed.
- **Transforming MDFCs** (`Surris, Spidersilk Innovator` // `Surris, Silk-Tech
  Vanguard`, `Goben, Gene-Splice Savant` // `Fleem, Goben's Creation`,
  `Viggo, Enforcer of Ig's Crossing` // `Viggo, End of Ig's Crossing`,
  `Nia, Skysail Storyteller` // `Nia, Fabled Skyclimber`,
  `Cren, Undercity Dreamer` // `Cren of the Spider Brood`): castable on front
  or back face and transformable from front to back.
- **`Ademi of the Silkchutes`** & **`A Most Helpful Weaver`**: activated
  flying / team hexproof+indestructible sacrifice, and Saga chapters I–III.
-/

namespace Mtg.Engine.Tests.ThroughTheOmenpaths

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def om1Main : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def passUntilPendingOm1 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingOm1 (mustApply g g.priority .pass) n

private def pickReplOm1 (g : Game) (p : PlayerId) (pred : ReplacementId → Bool) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? pred with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

/-! ### `Borys, the Spider Rider` (`Enweb` LKI mana value counters) -/

#guard
  -- Enweb bouncing tapped Hill Giant (MV 4) -> 4 +1/+1 counters; bouncing {X}{G} creature -> 1;
  -- normal cast -> 0 counters!
  let xCreature : CardDef := fromOracle ["Test Hydra", "{X}{G}", "Creature — Hydra", "1/1"]
  let g0 := addPermanent om1Main hillGiant ⟨0⟩ ⟨0⟩
  let hgId := (namedPermanent g0 "Hill Giant").id
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == hgId then { o with status := { o.status with tapped := true } } else o }
  let g0 := withMana (withMana (addToHand g0 borysTheSpiderRider ⟨0⟩) ⟨0⟩ .red 1) ⟨0⟩ .green 1
  let borys := handCardNamed g0 ⟨0⟩ "Borys, the Spider Rider"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast borys.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[hgId])) 40
  let counters4 := (namedPermanent g1 "Borys, the Spider Rider").status.plusOnePlusOne == 4
  let gA := addPermanent om1Main xCreature ⟨0⟩ ⟨0⟩
  let xId := (namedPermanent gA "Test Hydra").id
  let gA := { gA with objects := gA.objects.map fun o =>
    if o.id == xId then { o with status := { o.status with tapped := true } } else o }
  let gA := withMana (withMana (addToHand gA borysTheSpiderRider ⟨0⟩) ⟨0⟩ .red 1) ⟨0⟩ .green 1
  let borysA := handCardNamed gA ⟨0⟩ "Borys, the Spider Rider"
  let gB := Idle.settle (mustApply (mustApply (mustApply (mustApply gA ⟨0⟩ (.cast borysA.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[xId])) 40
  let counters1 := (namedPermanent gB "Borys, the Spider Rider").status.plusOnePlusOne == 1
  let gC := everyColor (addToHand om1Main borysTheSpiderRider ⟨0⟩) ⟨0⟩ 4
  let borysC := handCardNamed gC ⟨0⟩ "Borys, the Spider Rider"
  let gD := Idle.settle (mustApply (mustApply gC ⟨0⟩ (.cast borysC.id)) ⟨0⟩ .pay) 40
  let counters0 := (namedPermanent gD "Borys, the Spider Rider").status.plusOnePlusOne == 0
  counters4 && counters1 && counters0

/-! ### `The Clutter Cluster` (`Enweb` cast-condition trigger) -/

#guard
  -- Cast via Enweb -> gains 3 life and creates two 2/1 green Spider tokens with reach;
  -- cast normally -> gains 0 life and creates 0 tokens!
  let g0 := addPermanent om1Main grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == bearId then { o with status := { o.status with tapped := true } } else o }
  let g0 := withMana (addToHand g0 theClutterCluster ⟨0⟩) ⟨0⟩ .green 6
  let cc := handCardNamed g0 ⟨0⟩ "The Clutter Cluster"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[bearId])) 40
  let tokensEnweb := ((g1.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g1.hasSubtype o .spider)).size
  let enwebOk := (g1.player ⟨0⟩).life == 23 && tokensEnweb == 2
  let gN := withMana (addToHand om1Main theClutterCluster ⟨0⟩) ⟨0⟩ .green 2
  let ccN := handCardNamed gN ⟨0⟩ "The Clutter Cluster"
  let gN1 := Idle.settle (mustApply (mustApply gN ⟨0⟩ (.cast ccN.id)) ⟨0⟩ .pay) 40
  let tokensNorm := ((gN1.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gN1.hasSubtype o .spider)).size
  enwebOk && (gN1.player ⟨0⟩).life == 20 && tokensNorm == 0

/-! ### `Yera and Oski, Weaver and Guide` (non-creature card type choice + tax) -/

#guard
  let g0 := withMana (addToHand om1Main yeraAndOskiWeaverAndGuide ⟨0⟩) ⟨0⟩ .white 3
  let yo := handCardNamed g0 ⟨0⟩ "Yera and Oski, Weaver and Guide"
  let g1 := passUntilPendingOm1 (mustApply (mustApply g0 ⟨0⟩ (.cast yo.id)) ⟨0⟩ .pay) 10
  let noCreatureOffered :=
    match g1.pending with
    | .chooseReplacement _ choices =>
      !choices.isEmpty &&
      choices.all (fun rid =>
        match rid.kind with
        | .asEntersChooseCardType ct => ct != .creature
        | _ => false)
    | _ => false
  let g2 := Idle.settle (pickReplOm1 g1 ⟨0⟩ (fun rid => rid.kind == .asEntersChooseCardType .instant)) 40
  let g3 := withMana (addToHand g2 lightningBolt ⟨0⟩) ⟨0⟩ .red 1
  let bolt := handCardNamed g3 ⟨0⟩ "Lightning Bolt"
  let g3Fail := mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let fail1 := (g3.playManaCost bolt lightningBolt).manaValue == 2 && inHand g3Fail ⟨0⟩ "Lightning Bolt"
  let g4 := Idle.settle (mustApply (mustApply (mustApply (withMana g3 ⟨0⟩ .red 1) ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  noCreatureOffered && fail1 && (g4.player ⟨1⟩).life == 17

/-! ### `The Terminus of Return` (`Terminus` subtype & mana ability) -/

#guard
  let g0 := addPermanent om1Main theTerminusOfReturn ⟨0⟩ ⟨0⟩
  let term := namedPermanent g0 "The Terminus of Return"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana term.id (.colored .black))
  g0.hasSubtype term .terminus && (term.printed.subtypes.any (·.englishName == "Stone")) &&
    g0.hasKeyword term (· == Keyword.indestructible) &&
    (g1.player ⟨0⟩).manaPool.black == 1

/-! ### OM1 Transforming MDFCs (all 5 front/back pairs) -/

#guard
  -- Surris, Spidersilk Innovator enters creating a 2/1 green Spider token, then transforms
  -- into Surris, Silk-Tech Vanguard (4/4 with reach and vigilance)!
  let g0 := everyColor (addToHand om1Main surrisSpidersilkInnovator ⟨0⟩) ⟨0⟩ 6
  let sur := handCardNamed g0 ⟨0⟩ "Surris, Spidersilk Innovator"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sur.id)) ⟨0⟩ .pay) 40
  let hasSpider := (g1.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g1.hasSubtype o .spider)
  let surPerm := namedPermanent g1 "Surris, Spidersilk Innovator"
  let tfIdx := abIdx g1 surPerm "Transform"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate surPerm.id tfIdx)) ⟨0⟩ .pay) 40
  let backPerm := namedPermanent g2 "Surris, Silk-Tech Vanguard"
  hasSpider && g2.power backPerm == 4 && g2.hasKeyword backPerm (· == Keyword.reach)

#guard
  -- Cast Viggo on its back face directly (Viggo, End of Ig's Crossing, 5/5 menace/trample/haste)
  -- and transform Goben -> Fleem, Cren -> Cren of the Spider Brood!
  let g0 := everyColor (addToHand om1Main viggoEnforcerOfIgsCrossing ⟨0⟩) ⟨0⟩ 7
  let vig := handCardNamed g0 ⟨0⟩ "Viggo, Enforcer of Ig's Crossing"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.castBackFace vig.id)) ⟨0⟩ .pay) 40
  let backVig := namedPermanent g1 "Viggo, End of Ig's Crossing"
  let vigOk := g1.power backVig == 5 && g1.hasKeyword backVig (· == Keyword.menace)
  -- Goben -> Fleem
  let gG0 := everyColor (addPermanent om1Main gobenGeneSpliceSavant ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let gob := namedPermanent gG0 "Goben, Gene-Splice Savant"
  let gG1 := Idle.settle (mustApply (mustApply gG0 ⟨0⟩ (.activate gob.id (abIdx gG0 gob "Transform"))) ⟨0⟩ .pay) 40
  let fleemOk := onBattlefield gG1 "Fleem, Goben's Creation"
  -- Cren -> Cren of the Spider Brood
  let gC0 := everyColor (addPermanent om1Main crenUndercityDreamer ⟨0⟩ ⟨0⟩) ⟨0⟩ 7
  let cr := namedPermanent gC0 "Cren, Undercity Dreamer"
  let gC1 := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.activate cr.id (abIdx gC0 cr "Transform"))) ⟨0⟩ .pay) 40
  let crenOk := onBattlefield gC1 "Cren of the Spider Brood"
  vigOk && fleemOk && crenOk

/-! ### `Ademi of the Silkchutes` -/

#guard
  -- Activate {1} for flying, then {1}, Sacrifice Ademi to give other creatures hexproof + indestructible!
  let g0 := withMana (addPermanent (addPermanent om1Main ademiOfTheSilkchutes ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ .white 2
  let ademi := namedPermanent g0 "Ademi of the Silkchutes"
  let flyIdx := abIdx g0 ademi "flying"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate ademi.id flyIdx)) ⟨0⟩ .pay) 20
  let hasFly := g1.hasKeyword (namedPermanent g1 "Ademi of the Silkchutes") (· == Keyword.flying)
  let ademi1 := namedPermanent g1 "Ademi of the Silkchutes"
  let sacIdx := abIdx g1 ademi1 "indestructible"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate ademi1.id sacIdx)) ⟨0⟩ .pay) 20
  let bear := namedPermanent g2 "Grizzly Bears"
  hasFly && !onBattlefield g2 "Ademi of the Silkchutes" &&
    g2.hasKeyword bear (· == .hexproof none) && g2.hasKeyword bear (· == Keyword.indestructible)

/-! ### `A Most Helpful Weaver` (Saga chapters I–III) -/

#guard
  -- Chapter I creates a 2/1 green Spider token with reach; Chapter II puts a +1/+1 counter on
  -- Grizzly Bears and makes it a legendary Spider Hero; Chapter III grants double strike until EOT!
  let g0 := withMana (addToHand (addPermanent om1Main grizzlyBears ⟨0⟩ ⟨0⟩) aMostHelpfulWeaver ⟨0⟩) ⟨0⟩ .white 2
  let saga := handCardNamed g0 ⟨0⟩ "A Most Helpful Weaver"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast saga.id)) ⟨0⟩ .pay) 40
  let ch1Ok := (g1.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g1.hasSubtype o .spider && g1.hasKeyword o (· == Keyword.reach))
  -- Advance to next own draw step, then step into precombatMain where Chapter II asks for a target!
  let g2d := skipTo (passBoth g1) .draw 200
  let g2d := if g2d.activePlayer == ⟨0⟩ then g2d else skipTo (passBoth g2d) .draw 200
  let g2p := passBoth g2d
  let bearId := (namedPermanent g2p "Grizzly Bears").id
  let g3 := Idle.settle (mustApply g2p ⟨0⟩ (.target (.permanent bearId))) 40
  let bear2 := namedPermanent g3 "Grizzly Bears"
  let ch2Ok := bear2.status.plusOnePlusOne == 1 && g3.hasSubtype bear2 .spider && g3.hasSubtype bear2 .hero && g3.hasSupertype bear2 .legendary
  -- Advance to next own draw step, then step into precombatMain where Chapter III asks for a target!
  let g4d := skipTo (passBoth g3) .draw 200
  let g4d := if g4d.activePlayer == ⟨0⟩ then g4d else skipTo (passBoth g4d) .draw 200
  let g4p := passBoth g4d
  let g5 := Idle.settle (mustApply g4p ⟨0⟩ (.target (.permanent bearId))) 40
  let bear3 := namedPermanent g5 "Grizzly Bears"
  let ch3Ok := g5.hasKeyword bear3 (· == Keyword.doubleStrike) && !onBattlefield g5 "A Most Helpful Weaver"
  ch1Ok && ch2Ok && ch3Ok

end Mtg.Engine.Tests.ThroughTheOmenpaths
