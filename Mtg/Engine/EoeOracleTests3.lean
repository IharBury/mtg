import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternities
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Edge of Eternities (EOE) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for official Gatherer EOE Oracle
rulings `5162–5228`.
-/

namespace Mtg.Engine.EoeRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eoeMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain3 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 5162–5163 — `Seam Rip` & `Rescue Skiff` (Aura returned without casting bypasses hexproof) -/

#guard (eoeRuling 5162).comment.contains "doesn't target anything (so it could be attached to an opponent's permanent with hexproof"
#guard (eoeRuling 5163).comment.contains "doesn't target anything (so it could be attached to an opponent's permanent with hexproof"

#guard
  -- 5163: Rescue Skiff returns Cryoshatter (Aura) from graveyard directly to battlefield;
  -- it can attach to opponent's hexproof Survey Mechan because it doesn't target!
  let g0 := everyColor (addToGraveyard (addPermanent (addToHand eoeMain3 rescueSkiff ⟨0⟩) surveyMechan ⟨1⟩ ⟨1⟩) cryoshatter ⟨0⟩) ⟨0⟩ 6
  let sk := handCardNamed g0 ⟨0⟩ "Rescue Skiff"
  let crGy := namedGraveyardCard g0 ⟨0⟩ "Cryoshatter"
  let sm := namedPermanent g0 "Survey Mechan"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sk.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.target (.card crGy.id))
  let g3 := passBoth g2
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[sm.id])) 40
    | _ => Idle.settle g3 40
  onBattlefield g4 "Cryoshatter" && (namedPermanent g4 "Cryoshatter").attachedTo == some sm.id

/-! ## 5164–5165, 5175 — `{X}` has mana value 0 outside the stack -/

#guard (eoeRuling 5164).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (eoeRuling 5165).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (eoeRuling 5175).comment.contains "X is 0 for the purpose of determining its mana value"

#guard
  -- 5165: Broodguard Elite ({X}{G}{G}) cast for X=3 has MV 2 on the battlefield,
  -- so Pinnacle Starcage exiles it!
  let g0 := everyColor (addToHand (addToHand eoeMain3 broodguardElite ⟨0⟩) pinnacleStarcage ⟨0⟩) ⟨0⟩ 8
  let be := handCardNamed g0 ⟨0⟩ "Broodguard Elite"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast be.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.announceAlternativeCast false)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 40
  let onBfBefore := onBattlefield g2 "Broodguard Elite" && counters g2 "Broodguard Elite" == 3
  let ps := handCardNamed g2 ⟨0⟩ "Pinnacle Starcage"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast ps.id)) ⟨0⟩ .pay) 40
  onBfBefore && !onBattlefield g3 "Broodguard Elite" && inExile g3 "Broodguard Elite"

/-! ## 5166–5167, 5173–5174 — `Astelli Reclaimer` & `Dyadrine, Synthesis Amalgam` -/

#guard (eoeRuling 5166).comment.contains "cast Astelli Reclaimer without paying its mana cost, X will be 0"
#guard (eoeRuling 5167).comment.contains "cast Dyadrine without paying its mana cost, X will be 0"
#guard (eoeRuling 5173).comment.contains "mana wasn't spent to cast Astelli Reclaimer and will not be taken into account"
#guard (eoeRuling 5174).comment.contains "mana wasn't spent to cast Dyadrine and will not be taken into account"

#guard
  -- Dyadrine ({X}{G}{W}) cast with X=2 spends 4 total mana -> enters with 4 +1/+1 counters (4/5).
  let g0 := everyColor (addToHand eoeMain3 dyadrineSynthesisAmalgam ⟨0⟩) ⟨0⟩ 6
  let dy := handCardNamed g0 ⟨0⟩ "Dyadrine, Synthesis Amalgam"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dy.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  onBattlefield g1 "Dyadrine, Synthesis Amalgam" &&
    counters g1 "Dyadrine, Synthesis Amalgam" == 4 &&
    g1.power (namedPermanent g1 "Dyadrine, Synthesis Amalgam") == 4

/-! ## 5168 — `Mightform Harmonizer` (doubling power grants +X/+0) -/

#guard (eoeRuling 5168).comment.contains "creature gets +X/+0, where X is its power as that effect begins to apply"

#guard
  -- 5168: Grizzly Bears (2/2 + one +1/+1 counter = 3/3) doubled by Mightform Harmonizer becomes 6/3!
  let g0 := addPermanent (addPermanent (addToHand eoeMain3 forest ⟨0⟩) mightformHarmonizer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.addCounters bears0 .plusOnePlusOne 1
  let f := handCardNamed g1 ⟨0⟩ "Forest"
  let g2 := mustApply g1 ⟨0⟩ (.playLand f.id)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears0.id))) 40
  g3.power (namedPermanent g3 "Grizzly Bears") == 6 &&
    g3.toughness (namedPermanent g3 "Grizzly Bears") == 3

/-! ## 5169, 5225 — `Quantum Riddler` (batch draw replacement applies once to whole instruction) -/

#guard (eoeRuling 5169).comment.contains "applies to that entire instruction, not the individual card draws"
#guard (eoeRuling 5225).comment.contains "Once a replacement effect has been applied to an event, it can't be applied again"

#guard
  -- 5169: Casting Decode Transmissions (draw 2) with empty hand after casting -> Quantum Riddler draws 3, not 4!
  let g0 := everyColor (addToHand (addPermanent eoeMain3 quantumRiddler ⟨0⟩ ⟨0⟩) decodeTransmissions ⟨0⟩) ⟨0⟩ 4
  let dt := handCardNamed g0 ⟨0⟩ "Decode Transmissions"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dt.id)) ⟨0⟩ .pay) 40
  (g1.handObjects ⟨0⟩).size == 3

/-! ## 5170–5172 — `Ragost`, `Dubious Delicacy`, `Nutrient Block` (any Food artifact) -/

#guard (eoeRuling 5170).comment.contains "means any Food artifact, not just a Food token"
#guard (eoeRuling 5171).comment.contains "you can sacrifice Dubious Delicacy to pay its cost"
#guard (eoeRuling 5172).comment.contains "you can sacrifice Nutrient Block to pay its cost"

#guard
  -- 5170 & 5172: Ragost sacrifices Nutrient Block (non-token Food) for its {1}, {T}, Sacrifice a Food ability ->
  -- opponent loses 3 life AND Nutrient Block's dies trigger draws a card!
  let g0 := everyColor (addPermanent (addPermanent eoeMain3 ragostDeftGastronaut ⟨0⟩ ⟨0⟩) nutrientBlock ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g1 := advanceToPlayerMain3 g0 ⟨0⟩
  let g2 := everyColor g1 ⟨0⟩ 4
  let handBefore := (g2.handObjects ⟨0⟩).size
  let lifeBefore := life g2 ⟨1⟩
  let rag := namedPermanent g2 "Ragost, Deft Gastronaut"
  let nb := namedPermanent g2 "Nutrient Block"
  let g3 := mustApply g2 ⟨0⟩ (.activate rag.id 0)
  let g4 := mustApply g3 ⟨0⟩ .pay
  let g5 := match g4.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[nb.id])) 40
    | _ => Idle.settle g4 40
  !onBattlefield g5 "Nutrient Block" &&
    life g5 ⟨1⟩ == lifeBefore - 3 &&
    (g5.handObjects ⟨0⟩).size == handBefore + 1

/-! ## 5176–5177, 5218–5219 — `Broodguard Elite` & `Dockworker Drone` counter transfer -/

#guard (eoeRuling 5176).comment.contains "see all of the +1/+1 counters it had when it died as well as the -1/-1 counters"
#guard (eoeRuling 5177).comment.contains "see all of the +1/+1 counters it had when it died as well as the -1/-1 counters"
#guard (eoeRuling 5218).comment.contains "putting the appropriate counters on more than one permanent"
#guard (eoeRuling 5219).comment.contains "putting the appropriate counters on more than one permanent"

#guard
  -- 5177: Dockworker Drone dies with a +1/+1 counter -> transfers it to Grizzly Bears.
  let g0 := everyColor (addPermanent (addToHand eoeMain3 dockworkerDrone ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let dd := handCardNamed g0 ⟨0⟩ "Dockworker Drone"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  let ddBf := namedPermanent g1 "Dockworker Drone"
  let g2 := Idle.settle (g1.destroyPermanent ddBf) 40
  let g3 := match g2.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears.id))) 40
    | _ => g2
  !onBattlefield g3 "Dockworker Drone" && counters g3 "Grizzly Bears" == 1

/-! ## 5178–5180, 5186, 5189 — `Requiem Monolith` & `Pain for All` -/

#guard (eoeRuling 5178).comment.contains "If lethal damage is dealt to a creature that has been granted the listed ability"
#guard (eoeRuling 5179).comment.contains "If lethal damage is dealt to the enchanted creature, Pain for All's last ability still triggers"
#guard (eoeRuling 5180).comment.contains "the granted ability triggers only once"
#guard (eoeRuling 5186).comment.contains "Pain for All's last ability triggers only once"
#guard (eoeRuling 5189).comment.contains "If the enchanted creature leaves the battlefield before Pain for All's second ability resolves"

#guard
  -- 5179: Lethal damage (Shock for 2) to Grizzly Bears enchanted with Pain for All still triggers
  -- Pain for All's last ability, dealing 2 damage to the opponent!
  let g0 := everyColor (addToHand (addPermanent eoeMain3 grizzlyBears ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := addAttachedAura g0 painForAll bears ⟨0⟩ ⟨0⟩
  let lifeBefore := life g1 ⟨1⟩
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  !onBattlefield g2 "Grizzly Bears" && life g2 ⟨1⟩ == lifeBefore - 2

/-! ## 5181, 5204 — `Monoist Circuit-Feeder` (partial illegal vs. missing target) -/

#guard (eoeRuling 5181).comment.contains "remaining legal target will still get +X/+0 or -0/-X"
#guard (eoeRuling 5204).comment.contains "can't choose both a creature you control and a creature an opponent controls"

#guard
  -- 5204: Without an opponent creature, Monoist Circuit-Feeder's ETB can't be put on the stack (no +X/+0).
  let g0 := everyColor (addToHand eoeMain3 monoistCircuitFeeder ⟨0⟩) ⟨0⟩ 8
  let mcf := handCardNamed g0 ⟨0⟩ "Monoist Circuit-Feeder"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mcf.id)) ⟨0⟩ .pay) 40
  let noOppNoPump := onBattlefield g1 "Monoist Circuit-Feeder" &&
    g1.power (namedPermanent g1 "Monoist Circuit-Feeder") == 4
  -- With an opponent creature (Craw Wurm 6/4), Monoist Circuit-Feeder (1 artifact = X=1) gives +1/+0 and -0/-1.
  let gA0 := everyColor (addPermanent (addToHand eoeMain3 monoistCircuitFeeder ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let mcfA := handCardNamed gA0 ⟨0⟩ "Monoist Circuit-Feeder"
  let cw := namedPermanent gA0 "Craw Wurm"
  let gA1 := passBoth (mustApply (mustApply gA0 ⟨0⟩ (.cast mcfA.id)) ⟨0⟩ .pay)
  let mcfBf := namedPermanent gA1 "Monoist Circuit-Feeder"
  let gA2 := mustApply gA1 ⟨0⟩ (.target (.permanent mcfBf.id))
  let gA3 := Idle.settle (mustApply gA2 ⟨0⟩ (.target (.permanent cw.id))) 40
  let bothPumped := gA3.power (namedPermanent gA3 "Monoist Circuit-Feeder") == 5 &&
    gA3.toughness (namedPermanent gA3 "Craw Wurm") == 3
  noOppNoPump && bothPumped

/-! ## 5182–5183 — `Devastating Onslaught` (token copies & copyable values) -/

#guard (eoeRuling 5182).comment.contains "copy the original characteristics of that token"
#guard (eoeRuling 5183).comment.contains "tokens enter as whatever that permanent copied"

#guard
  -- Devastating Onslaught with X=1 creates 1 hasty copy of Grizzly Bears, sacrificed at end step.
  let g0 := everyColor (addPermanent (addToHand eoeMain3 devastatingOnslaught ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bears := namedPermanent g0 "Grizzly Bears"
  let dev := handCardNamed g0 ⟨0⟩ "Devastating Onslaught"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dev.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ (.target (.permanent bears.id))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 40
  let twoBears := (g2.battlefield.filter (·.name == "Grizzly Bears")).size == 2
  let g3 := advanceToPlayerMain3 g2 ⟨1⟩
  let oneBearAfterEnd := (g3.battlefield.filter (·.name == "Grizzly Bears")).size == 1
  twoBears && oneBearAfterEnd

/-! ## 5184–5185 — `Tezzeret, Cruel Captain` emblem animation -/

#guard (eoeRuling 5184).comment.contains "doesn't count as \"crewing\" that Vehicle"
#guard (eoeRuling 5185).comment.contains "base power and toughness will be set to 0/0"

#guard
  -- 5185: Tezzeret's -7 emblem puts 3 +1/+1 counters on All-Fates Scroll and makes it a 0/0 Robot artifact creature (net 3/3).
  let g0 := withLoyalty (addPermanent (addPermanent eoeMain3 tezzeretCruelCaptain ⟨0⟩ ⟨0⟩) allFatesScroll ⟨0⟩ ⟨0⟩) "Tezzeret, Cruel Captain" 7
  let tez := namedPermanent g0 "Tezzeret, Cruel Captain"
  let afs := namedPermanent g0 "All-Fates Scroll"
  let idx := loyIdx g0 tez (.minus 7)
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate tez.id idx)) 40
  let g2 := skipToPending g1 (.chooseTargets ⟨0⟩) 40
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent afs.id))) 40
  let afs3 := namedPermanent g3 "All-Fates Scroll"
  g3.isCreature afs3 && g3.power afs3 == 3 && g3.toughness afs3 == 3

/-! ## 5187–5188 — `Cryoshatter` mana vs. non-mana tap timing -/

#guard (eoeRuling 5187).comment.contains "the mana ability resolves immediately, then Cryoshatter's last ability goes on the stack"
#guard (eoeRuling 5188).comment.contains "Cryoshatter's last ability resolves first (destroying that creature)"

#guard
  -- 5187: Tapping enchanted Llanowar Elves for {G} immediately adds {G} to the mana pool,
  -- then Cryoshatter's trigger resolves and destroys Llanowar Elves!
  let g0 := addPermanent eoeMain3 llanowarElves ⟨0⟩ ⟨0⟩
  let g1 := advanceToPlayerMain3 g0 ⟨0⟩
  let elves := namedPermanent g1 "Llanowar Elves"
  let g2 := addAttachedAura g1 cryoshatter elves ⟨1⟩ ⟨1⟩
  let g3 := mustApply g2 ⟨0⟩ (.activate elves.id 0)
  -- Immediately after mana ability, {G} is in pool and Cryoshatter's trigger is on the stack!
  let gotManaImmediately := (g3.player ⟨0⟩).manaPool.total == 1 && !g3.stack.isEmpty
  let g4 := Idle.settle g3 40
  gotManaImmediately && !onBattlefield g4 "Llanowar Elves"

/-! ## 5190, 5206, 5211 — `Moonlit Meditation` legend rule & once-per-turn -/

#guard (eoeRuling 5190).comment.contains "If the enchanted permanent is legendary, the copies will also be legendary"
#guard (eoeRuling 5206).comment.contains "will not get the choice to apply it again until the next turn"
#guard (eoeRuling 5211).comment.contains "won't apply to any tokens you create for the rest of the turn"

#guard
  -- 5190: Moonlit Meditation enchanting legendary Ragost replaces creating a token with a Ragost copy ->
  -- legend rule triggers and leaves only 1 Ragost!
  let g0 := everyColor (addToHand (addPermanent eoeMain3 ragostDeftGastronaut ⟨0⟩ ⟨0⟩) kavLandseeker ⟨0⟩) ⟨0⟩ 6
  let rag := namedPermanent g0 "Ragost, Deft Gastronaut"
  let g1 := addAttachedAura g0 moonlitMeditation rag ⟨0⟩ ⟨0⟩
  let kl := handCardNamed g1 ⟨0⟩ "Kav Landseeker"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast kl.id)) ⟨0⟩ .pay)
  let g3 := passBoth g2
  let g4 := match g3.pending with
    | .chooseReplacement ⟨0⟩ _ | .resolutionChoice ⟨0⟩ _ => mustApply g3 ⟨0⟩ .accept
    | _ => g3
  let g5 := match g4.pending with
    | .chooseLegend ⟨0⟩ _ _ => Idle.settle (mustApply g4 ⟨0⟩ (.keepLegend rag.id)) 40
    | _ => Idle.settle g4 40
  (g5.battlefield.filter (·.name == "Ragost, Deft Gastronaut")).size == 1 &&
    !onBattlefield g5 "Lander"

/-! ## 5191–5200 — Single-target fizzle rulings (CR 608.2b) -/

#guard (eoeRuling 5191).comment.contains "Honor tries to resolve, it won't resolve and none of its effects will happen. You won't draw a card"
#guard (eoeRuling 5192).comment.contains "Rust Harvester's last ability tries to resolve, it won't resolve"
#guard (eoeRuling 5193).comment.contains "base power and toughness will become 2/2 until end of turn"
#guard (eoeRuling 5194).comment.contains "Susurian Voidborn's first ability tries to resolve, it won't resolve"
#guard (eoeRuling 5195).comment.contains "The permanent's controller won't create a Lander token"
#guard (eoeRuling 5196).comment.contains "No creatures will be dealt damage"
#guard (eoeRuling 5197).comment.contains "Lost in Space tries to resolve, it won't resolve and none of its effects will happen. You won't surveil"
#guard (eoeRuling 5198).comment.contains "Mental Modulation tries to resolve, it won't resolve and none of its effects will happen. You won't draw a card"
#guard (eoeRuling 5199).comment.contains "Radiant Strike tries to resolve, it won't resolve and none of its effects will happen. You won't gain life"
#guard (eoeRuling 5200).comment.contains "Shattered Wings tries to resolve, it won't resolve and none of its effects will happen. You won't surveil"

#guard
  -- 5191: Honor targeting Grizzly Bears, opponent responds with Shock killing Bears -> Honor fizzles, no card drawn!
  let g0 := everyColor (everyColor (addToHand (addToHand (addPermanent eoeMain3 grizzlyBears ⟨0⟩ ⟨0⟩) honor ⟨0⟩) shock ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let hon := handCardNamed g0 ⟨0⟩ "Honor"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ hon.id (.permanent bears.id)) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ .pass
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  let honorFizzled := !onBattlefield g3 "Grizzly Bears" && (g3.handObjects ⟨0⟩).size == 0
  -- 5195: Emergency Eject targeting Grizzly Bears, opponent responds with Shock -> fizzles, NO Lander token created!
  let gE0 := everyColor (everyColor (addToHand (addToHand (addPermanent eoeMain3 grizzlyBears ⟨0⟩ ⟨0⟩) emergencyEject ⟨0⟩) shock ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let bearsE := namedPermanent gE0 "Grizzly Bears"
  let ee := handCardNamed gE0 ⟨0⟩ "Emergency Eject"
  let gE1 := mustApply (proposeTargeted gE0 ⟨0⟩ ee.id (.permanent bearsE.id)) ⟨0⟩ .pay
  let gE2 := mustApply gE1 ⟨0⟩ .pass
  let shE := handCardNamed gE2 ⟨1⟩ "Shock"
  let gE3 := Idle.settle (mustApply (proposeTargeted gE2 ⟨1⟩ shE.id (.permanent bearsE.id)) ⟨1⟩ .pay) 40
  let ejectFizzled := !onBattlefield gE3 "Grizzly Bears" && !onBattlefield gE3 "Lander"
  honorFizzled && ejectFizzled

/-! ## 5201–5212 — Bracelet skip, Codecracker Hound, Tapestry Warden, Free cast, Warp, Close Encounter, Loading Zone, Starfield Vocalist -/

#guard (eoeRuling 5201).comment.contains "skips their next turn, you'll control the next turn the affected player actually takes"
#guard (eoeRuling 5202).comment.contains "only one card in your library as Codecracker Hound's first ability resolves"
#guard (eoeRuling 5203).comment.contains "no longer control Tapestry Warden at the time that ability resolves"
#guard (eoeRuling 5205).comment.contains "cast a spell \"without paying its mana cost,\" you can't choose to cast it for any alternative costs"
#guard (eoeRuling 5207).comment.contains "choose to pay a spell's warp cost rather than its mana cost, you're still casting the spell"
#guard (eoeRuling 5208).comment.contains "use that creature's power as it last existed on the battlefield"
#guard (eoeRuling 5209).comment.contains "control two Loading Zones, the number of counters put on a creature, Spacecraft, or Planet you control is four times"
#guard (eoeRuling 5210).comment.contains "control two Starfield Vocalists, a permanent entering the battlefield causes abilities to trigger three times, not four"
#guard (eoeRuling 5212).comment.contains "exiled only if it's still on the battlefield when that triggered ability resolves"

#guard
  -- 5202: Codecracker Hound with only 1 card left in library puts that 1 card into hand!
  let g0 := everyColor (addToHand eoeMain3 codecrackerHound ⟨0⟩) ⟨0⟩ 6
  let libIds0 := (g0.player ⟨0⟩).library
  let g1 := (libIds0.extract 1 libIds0.size).foldl (fun acc id => (acc.move id .exile).1) g0
  let libCountBefore := (g1.player ⟨0⟩).library.size
  let ch := handCardNamed g1 ⟨0⟩ "Codecracker Hound"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast ch.id)) ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      let topId := (g3.player ⟨0⟩).library[0]!
      Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[topId])) 40
    | _ => g3
  let houndOneCard := libCountBefore == 1 && (g4.handObjects ⟨0⟩).size == 1 && (g4.player ⟨0⟩).library.size == 0
  -- 5209: Two Loading Zones quadruple +1/+1 counters on Dockworker Drone (1 -> 4)!
  let gLZ0 := everyColor (addToHand (addPermanent (addPermanent eoeMain3 loadingZone ⟨0⟩ ⟨0⟩) loadingZone ⟨0⟩ ⟨0⟩) dockworkerDrone ⟨0⟩) ⟨0⟩ 4
  let dd := handCardNamed gLZ0 ⟨0⟩ "Dockworker Drone"
  let gLZ1 := Idle.settle (mustApply (mustApply gLZ0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  let twoLoadingZones := counters gLZ1 "Dockworker Drone" == 4
  -- 5210: Two Starfield Vocalists cause Kav Landseeker's ETB to trigger 3 times (not 4) -> 3 Lander tokens!
  let gSV0 := everyColor (addToHand (addPermanent (addPermanent eoeMain3 starfieldVocalist ⟨0⟩ ⟨0⟩) starfieldVocalist ⟨0⟩ ⟨0⟩) kavLandseeker ⟨0⟩) ⟨0⟩ 6
  let kl := handCardNamed gSV0 ⟨0⟩ "Kav Landseeker"
  let gSV1 := Idle.settle (mustApply (mustApply gSV0 ⟨0⟩ (.cast kl.id)) ⟨0⟩ .pay) 40
  let twoVocalists := (gSV1.battlefield.filter (·.name == "Lander")).size == 3
  houndOneCard && twoLoadingZones && twoVocalists

/-! ## 5213–5217, 5220–5224, 5226–5228 — Second-spell, simultaneous entry, Lander, Mouth of the Storm, Mechan Shieldmate, Cost lock -/

#guard (eoeRuling 5213).comment.contains "Illvoi Infiltrator's first ability will count any spells you've cast this turn"
#guard (eoeRuling 5214).comment.contains "Illvoi Operative's ability resolves before the spell that caused it to trigger"
#guard (eoeRuling 5215).comment.contains "If Illvoi Operative was the first spell you cast this turn, the next spell you cast this turn is your second spell"
#guard (eoeRuling 5216).comment.contains "if Pinnacle Starcage's owner leaves the game, the exiled cards will return to the battlefield"
#guard (eoeRuling 5217).comment.contains "If these answers are being used to determine the value of a variable, the sum is used"
#guard (eoeRuling 5220).comment.contains "counts only creatures and/or artifacts that are already on the battlefield under your control"
#guard (eoeRuling 5221).comment.contains "Bioengineered Future's last ability won't cause those creatures to enter with additional +1/+1 counters"
#guard (eoeRuling 5222).comment.contains "Sacrificing the Lander token this way won't allow you to search your library for a basic land"
#guard (eoeRuling 5223).comment.contains "Lander tokens are a kind of predefined token"
#guard (eoeRuling 5224).comment.contains "affects only creatures your opponents control at the time it resolves"
#guard (eoeRuling 5226).comment.contains "It doesn't matter if that artifact stays an artifact or stays under your control"
#guard (eoeRuling 5227).comment.contains "no player may take actions until after the ability has been paid for"
#guard (eoeRuling 5228).comment.contains "no player may take actions until after the spell has been paid for"

#guard
  -- 5214 & 5215: Cast Illvoi Operative (1st spell), then cast Shock (2nd spell); opponent counters Shock ->
  -- Illvoi Operative's trigger STILL resolves and puts a +1/+1 counter on it!
  let g0 := everyColor (everyColor (addToHand (addToHand (addToHand eoeMain3 illvoiOperative ⟨0⟩) shock ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 4
  let io := handCardNamed g0 ⟨0⟩ "Illvoi Operative"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast io.id)) ⟨0⟩ .pay) 40
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let shStackId := (g2.stack.find? (fun e => (g2.object! e.objectId).name == "Shock")).get!.objectId
  let g3 := mustApply g2 ⟨0⟩ .pass
  let cs := handCardNamed g3 ⟨1⟩ "Counterspell"
  let g4 := Idle.settle (mustApply (proposeTargeted g3 ⟨1⟩ cs.id (.card shStackId)) ⟨1⟩ .pay) 40
  let operativeTriggered := counters g4 "Illvoi Operative" == 1 && life g4 ⟨1⟩ == 20
  -- 5224: Mouth of the Storm gives -3/-0 only to opponent creatures present on resolution, not later ones!
  let gM0 := everyColor (addPermanent (addToHand eoeMain3 mouthOfTheStorm ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let mos := handCardNamed gM0 ⟨0⟩ "Mouth of the Storm"
  let gM1 := Idle.settle (mustApply (mustApply gM0 ⟨0⟩ (.cast mos.id)) ⟨0⟩ .pay) 40
  let gM2 := addPermanent gM1 grizzlyBears ⟨1⟩ ⟨1⟩
  let mouthScopeOk := gM2.power (namedPermanent gM2 "Craw Wurm") == 3 &&
    gM2.power (namedPermanent gM2 "Grizzly Bears") == 2
  -- 5226: Mechan Shieldmate can attack as though no defender after an artifact enters, even after that artifact leaves!
  let gS0 := addPermanent eoeMain3 mechanShieldmate ⟨0⟩ ⟨0⟩
  let gS1 := advanceToPlayerMain3 gS0 ⟨0⟩
  let gS2 := everyColor (addToHand gS1 nutrientBlock ⟨0⟩) ⟨0⟩ 4
  let nb := handCardNamed gS2 ⟨0⟩ "Nutrient Block"
  let gS3 := Idle.settle (mustApply (mustApply gS2 ⟨0⟩ (.cast nb.id)) ⟨0⟩ .pay) 40
  let gS4 := Idle.settle (gS3.destroyPermanent (namedPermanent gS3 "Nutrient Block")) 40
  let gS5 := skipToPending gS4 .declareAttackers 40
  let ms := namedPermanent gS5 "Mechan Shieldmate"
  let gS6 := mustApply gS5 ⟨0⟩ (.declareAttackers #[ms.id])
  let shieldmateAttacked := (namedPermanent gS6 "Mechan Shieldmate").status.tapped
  -- 5228: Fungal Colossus ({6}{G}) with 3 differently named lands costs {3}{G} (4 total mana)!
  let gF0 := withMana (addToHand (addPermanent (addPermanent (addPermanent eoeMain3 forest ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) fungalColossus ⟨0⟩) ⟨0⟩ .green 4
  let fc := handCardNamed gF0 ⟨0⟩ "Fungal Colossus"
  let gF1 := Idle.settle (mustApply (mustApply gF0 ⟨0⟩ (.cast fc.id)) ⟨0⟩ .pay) 40
  let fungalCostOk := onBattlefield gF1 "Fungal Colossus" && (gF1.player ⟨0⟩).manaPool.total == 0
  operativeTriggered && mouthScopeOk && shieldmateAttacked && fungalCostOk

end Mtg.Engine.EoeRulingTests
