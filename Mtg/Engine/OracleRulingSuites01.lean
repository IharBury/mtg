import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Catalog.PromoCards
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.MarvelUniverse

/-! ## Consolidated from `TlaOracleTests.lean` -/

section
-- Merged from TlaOracleTests.lean
/-!
# Avatar: The Last Airbender (TLA) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Avatar: The
Last Airbender* (TLA) is recorded in `uniqueOracleRulings`. Full TLA
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TLA rulings live in `Mtg.Engine.TlaOracleTests2`,
`Mtg.Engine.TlaOracleTests3`, `Mtg.Engine.TlaOracleTests4`, and
`Mtg.Engine.Tests.AvatarTheLastAirbender`.
-/

namespace Mtg.Engine.TlaRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14365
#guard uniqueTlaOracleRulingCount == 277
#guard uniqueTlaOracleRulings.all (fun r => (tlaRuling r.id).id == r.id)
#guard uniqueTlaOracleRulings.all (fun r => r.sets.any (· == "tla"))
#guard (uniqueTlaOracleRulings.filter (fun r => r.id ≥ 4587)).size == 218

end Mtg.Engine.TlaRulingTests.Part1

-- Merged from TlaOracleTests2.lean
/-
# Engine behavior for Avatar: The Last Airbender (TLA) judge rulings (part 2)

Live `Game` checks for official Gatherer TLA Oracle rulings covering the four
signature bending mechanics and `Avatar Aang // Aang, Master of Elements`:
- **Waterbend** (CR 701.67; rulings `4587–4588`, `4590–4593`, `4703`, `843`):
  tapping artifacts and summoning-sick creatures (`4587`, `4593`), capping taps
  at generic mana in the waterbend component even under cost increases (`4588`,
  `4590`), tapped mana-ability creature cannot also be tapped for waterbend
  (`4591`), `North Pole Patrol` (`Waterbend {3}, {T}`) cannot tap itself for
  both costs, `Katara, Water Tribe's Hope` (`X` can't be 0, Layer 7b base P/T
  `4703`), `The Unagi of Kyoshi Island` (`Ward—Waterbend {4}` with artifacts or
  pure mana), `Waterbending Lesson` (`unless you waterbend {2}`), and optional
  waterbend (`Ruinous Waterbending`).
- **Earthbend** (CR 701.66; rulings `4594–4601`):
  land becomes 0/0 colorless creature with haste + N `+1/+1` counters retaining
  land types and mana abilities (`4594`, `4597`, `4600`), dies/exiled returns
  tapped under earthbender's control (`4594`), bounced to hand does NOT return
  (`4598`), re-earthbending an animated land (`4601`), fizzle on illegal target
  (`4599`), and `Aang, at the Crossroads` (`4595–4596`).
- **Airbend** (CR 701.65; rulings `4602–4606`, `4610`):
  exiling permanent or uncounterable spell without countering (`4602`, `4605`),
  owner casts from exile for `{2}` rather than mana cost (`4605`), airbent land
  cannot be played while earthbent airbent land returns tapped (`4603`), alt
  cost exclusivity with kicker still allowed (`4604`), and token ceases to exist
  (`4606`).
- **Firebending** (CR 702.189; rulings `2526–2530`):
  attack trigger uses stack (`2530`), red mana persists across combat steps and
  empties in postcombat main (`2526–2527`), non-firebending mana empties between
  combat steps (`2528`), and multiple instances trigger separately (`2529`).
- **`Avatar Aang // Aang, Master of Elements`** (`4614–4618`):
  triggers on airbend (`4614`), earthbend (`4615`), firebend (`4616`), and
  waterbend even with 0 taps (`4617`), counts bending actions taken earlier in
  the turn before Avatar Aang entered (`4618`), transforms into colorless
  `Aang, Master of Elements` with `{W}{U}{B}{R}{G}` cost reduction overflowing
  to generic, and upkeep optional transform grants 4 life, 4 cards, 4 `+1/+1`
  counters, and 4 damage to each opponent.
-/

namespace Mtg.Engine.TlaRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tlaMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToNextPlayerMain2 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

private def isErr2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearPool2 (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with manaPool := {} } else pl }

private def passUntilPending2 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPending2 (mustApply g g.priority .pass) n

/-! ## 4587–4593, 4703 — Waterbend (CR 701.67) -/

#guard
  -- 4587, 4593: Flexible Waterbender ({3}: Waterbend {3}: becomes 5/2 until end of turn)
  -- Tap a summoning-sick creature (Grizzly Bears) + an artifact (Bender's Waterskin) + 1 generic mana!
  let g0 := withMana (addPermanent (addPermanent (addPermanent tlaMain2 flexibleWaterbender ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) bendersWaterskin ⟨0⟩ ⟨0⟩) ⟨0⟩ .blue 1
  let fw := namedPermanent g0 "Flexible Waterbender"
  let bears := namedPermanent g0 "Grizzly Bears"
  let skin := namedPermanent g0 "Bender's Waterskin"
  -- Explicitly mark Grizzly Bears as summoning sick, yet still legal for waterbend (4593)!
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == bears.id then { o with status := { o.status with summoningSick := true } } else o }
  let sickOk := (namedPermanent g0 "Grizzly Bears").status.summoningSick
  let g1 := mustApply g0 ⟨0⟩ (.activate fw.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bears.id, skin.id])
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let fwAfter := namedPermanent g3 "Flexible Waterbender"
  sickOk && (namedPermanent g3 "Grizzly Bears").status.tapped &&
    (namedPermanent g3 "Bender's Waterskin").status.tapped &&
    g3.power fwAfter == 5 && g3.toughness fwAfter == 2

#guard
  -- 4591: Tapping Llanowar Elves for {G} during mana-ability window prevents tapping it again for waterbend.
  let g0 := addPermanent (addPermanent tlaMain2 flexibleWaterbender ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩
  let fw := namedPermanent g0 "Flexible Waterbender"
  let elf := namedPermanent g0 "Llanowar Elves"
  -- Make elf not summoning sick so it can tap for mana
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == elf.id then { o with status := { o.status with summoningSick := false } } else o }
  let g2 := mustApply g1 ⟨0⟩ (.activate fw.id 0)
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility elf.id 0 #[.colored .green] #[])
  -- Now Llanowar Elves is tapped: attempting to tap it for waterbend is rejected (4591)!
  isErr2 (g3.apply ⟨0⟩ (.choosePermanents #[elf.id]))

#guard
  -- North Pole Patrol ({T}, Waterbend {3}: untap target creature / tap opponent creature):
  -- cannot tap North Pole Patrol itself to help pay its own Waterbend {3} AND {T}!
  let g0 := withMana (addPermanent (addPermanent (addPermanent tlaMain2 northPolePatrol ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ .blue 3
  let npp := namedPermanent g0 "North Pole Patrol"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == npp.id then { o with status := { o.status with summoningSick := false } } else o }
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.activate npp.id 1)) ⟨0⟩ (.target (.permanent giant.id))
  -- Reject tapping npp itself for waterbend while tapSource is required:
  let selfRejected := isErr2 (g2.apply ⟨0⟩ (.choosePermanents #[npp.id]))
  -- Tapping Grizzly Bears + paying {2} from pool succeeds and taps Hill Giant!
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.choosePermanents #[bears.id])) ⟨0⟩ .pay) 40
  selfRejected && (namedPermanent g3 "North Pole Patrol").status.tapped &&
    (namedPermanent g3 "Grizzly Bears").status.tapped &&
    (namedPermanent g3 "Hill Giant").status.tapped

#guard
  -- 4703: Katara, Water Tribe's Hope — Waterbend {X} (X can't be 0) rejects X=0,
  -- accepts X=3 (tapping creatures + mana), sets base P/T to 3/3 while +1/+1 counters still apply!
  let g0 := withMana (addPermanent (addPermanent tlaMain2 kataraWaterTribesHope ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ .blue 2
  let kat := namedPermanent g0 "Katara, Water Tribe's Hope"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears.id .plusOnePlusOne 1
  let g2 := mustApply g1 ⟨0⟩ (.activate kat.id 0)
  let zeroRejected := isErr2 (g2.apply ⟨0⟩ (.chooseX 0))
  let g3 := mustApply g2 ⟨0⟩ (.chooseX 3)
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.choosePermanents #[bears.id])) ⟨0⟩ .pay) 40
  let bearsAfter := namedPermanent g4 "Grizzly Bears"
  -- Base 3/3 + one +1/+1 counter = 4/4!
  zeroRejected && g4.power bearsAfter == 4 && g4.toughness bearsAfter == 4

#guard
  -- 4588, 4590: Benevolent River Spirit ({U}{U}, Waterbend {5} additional cost):
  -- Even with cost increased by {1} (Thorn/tax effect), waterbend tapping is capped at 5!
  let g0 := withMana (addToHand
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent tlaMain2
      grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
      grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
    benevolentRiverSpirit ⟨0⟩) ⟨0⟩ .blue 2
  let brs := handCardNamed g0 ⟨0⟩ "Benevolent River Spirit"
  let bearIds := (g0.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears") |>.map (·.id)
  let g1 := mustApply g0 ⟨0⟩ (.cast brs.id)
  -- Tapping 6 creatures exceeds waterbend cap of 5 -> rejected (4590)!
  let sixRejected := isErr2 (g1.apply ⟨0⟩ (.choosePermanents bearIds))
  -- Tapping 5 creatures + paying {U}{U} succeeds!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.choosePermanents (bearIds.extract 0 5))) ⟨0⟩ .pay) 40
  sixRejected && onBattlefield g2 "Benevolent River Spirit"

#guard
  -- Ward—Waterbend {4} on The Unagi of Kyoshi Island:
  -- Targeting Unagi triggers ward; opponent can pay by tapping creatures + mana OR pure mana!
  let g0 := withMana (addToHand (addPermanent (addPermanent (addPermanent tlaMain2
    theUnagiOfKyoshiIsland ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
    lightningBolt ⟨0⟩) ⟨0⟩ .red 3
  let unagi := namedPermanent g0 "The Unagi of Kyoshi Island"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent unagi.id))) ⟨0⟩ .pay
  let g2 := passUntilPending2 g1 10
  -- Pay Ward—Waterbend {4} by tapping 2 creatures + paying {2} from pool!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[bears.id, giant.id])) 40
  (namedPermanent g3 "The Unagi of Kyoshi Island").status.damage == 3 &&
    (namedPermanent g3 "Grizzly Bears").status.tapped &&
    (namedPermanent g3 "Hill Giant").status.tapped

#guard
  -- Waterbending Lesson ("Draw three cards. Then discard a card unless you waterbend {2}."):
  -- Paying waterbend {2} via tapping 2 creatures skips the discard; declining discards 1 card!
  let g0 := withMana (addToHand (addPermanent (addPermanent tlaMain2 grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩ ⟨0⟩) waterbendingLesson ⟨0⟩) ⟨0⟩ .blue 4
  let wl := handCardNamed g0 ⟨0⟩ "Waterbending Lesson"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := passUntilPending2 (mustApply (mustApply g0 ⟨0⟩ (.cast wl.id)) ⟨0⟩ .pay) 10
  -- Branch A: tap 2 creatures for waterbend {2} -> keep all 3 drawn cards!
  let gA := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[bears.id, giant.id])) 40
  -- Branch B: decline waterbend -> must discard 1 card (2 cards left in hand)!
  let gB1 := mustApply g1 ⟨0⟩ .decline
  let firstHand := ((gB1.player ⟨0⟩).hand[0]?).getD ⟨0⟩
  let gB := Idle.settle (mustApply gB1 ⟨0⟩ (.discard firstHand)) 40
  handSize gA ⟨0⟩ == 3 && (namedPermanent gA "Grizzly Bears").status.tapped &&
    handSize gB ⟨0⟩ == 2

/-! ## 4594–4601 — Earthbend (CR 701.66) & `Aang, at the Crossroads` -/

private def earthbendForestGame : Game :=
  let g0 := withMana (addToHand (addPermanent tlaMain2 forest ⟨0⟩ ⟨0⟩) earthbendingLesson ⟨0⟩) ⟨0⟩ .green 4
  let f := namedPermanent g0 "Forest"
  let el := handCardNamed g0 ⟨0⟩ "Earthbending Lesson"
  Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast el.id)) ⟨0⟩ (.target (.permanent f.id))) ⟨0⟩ .pay) 40

#guard
  -- 4594, 4597, 4600: animated 4/4 colorless haste land creature (Earthbend 4) still taps for {G}
  let g1 := earthbendForestGame
  let f1 := namedPermanent g1 "Forest"
  let gTap := mustApply g1 ⟨0⟩ (.tapForMana f1.id (.colored .green))
  g1.isCreature f1 && g1.isLand f1 && g1.hasHaste f1 &&
    (g1.colors f1).isColorless && g1.power f1 == 4 && g1.toughness f1 == 4 &&
    f1.status.plusOnePlusOne == 4 &&
    (gTap.player ⟨0⟩).manaPool.get (.colored .green) > (g1.player ⟨0⟩).manaPool.get (.colored .green)

#guard
  -- 4594 (dies): destroy animated Forest -> returns tapped with 0 counters (not a creature)!
  let g1 := earthbendForestGame
  let f1 := namedPermanent g1 "Forest"
  let gDied := Idle.settle (g1.destroyPermanent f1).checkSBA 40
  onBattlefield gDied "Forest" && (namedPermanent gDied "Forest").status.tapped &&
    !gDied.isCreature (namedPermanent gDied "Forest")

#guard
  -- 4594 (exiled) & 4598 (bounced to hand)
  let g1 := earthbendForestGame
  let f1 := namedPermanent g1 "Forest"
  let gEx := Idle.settle ((g1.withBatch none fun g => (g.move f1.id .exile none).1).checkSBA) 40
  let gHand := Idle.settle ((g1.withBatch none fun g => (g.move f1.id (.hand ⟨0⟩) none).1).checkSBA) 40
  onBattlefield gEx "Forest" && (namedPermanent gEx "Forest").status.tapped &&
    inHand gHand ⟨0⟩ "Forest" && !onBattlefield gHand "Forest"

#guard
  -- 4595, 4596: Aang, at the Crossroads — two creatures leave in one turn queues two delayed
  -- transform triggers at next upkeep (opponent's upkeep! 4595); first transforms Aang to
  -- colorless Aang, Destined Savior, second does NOT transform him back (4596 / CR 701.27f)!
  let g0 := addPermanent (addPermanent (addPermanent tlaMain2 aangAtTheCrossroads ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := Idle.settle (g0.destroyPermanent bears) 40
  let g2 := Idle.settle (g1.destroyPermanent giant) 40
  -- Advance to opponent's next upkeep (4595)
  let g3 := Idle.settle (skipTo g2 .upkeep 80) 40
  let aangBack := namedPermanent g3 "Aang, Destined Savior"
  g3.activePlayer == ⟨1⟩ && onBattlefield g3 "Aang, Destined Savior" &&
    (g3.colors aangBack).isColorless && g3.power aangBack == 4

/-! ## 4602–4606, 4610 — Airbend (CR 701.65) -/

#guard
  -- 4605: Airbending Lesson exiles target creature (Hill Giant, normally {3}{R});
  -- its owner can cast it from exile for {2} rather than {3}{R}!
  let g0 := withMana (addToHand (addPermanent tlaMain2 hillGiant ⟨0⟩ ⟨0⟩) airbendingLesson ⟨0⟩) ⟨0⟩ .white 5
  let giant := namedPermanent g0 "Hill Giant"
  let al := handCardNamed g0 ⟨0⟩ "Airbending Lesson"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast al.id)) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 40
  let exiledGiant := ((g1.zoneObjects .exile).find? (·.name == "Hill Giant"))
  let exId := (exiledGiant.map (·.id)).getD ⟨0⟩
  -- Cast Hill Giant from exile using only 2 white mana (paying {2} alt cost)!
  let g2 := withMana (clearPool2 g1 ⟨0⟩) ⟨0⟩ .white 2
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast exId)) ⟨0⟩ .pay) 40
  exiledGiant.isSome && onBattlefield g3 "Hill Giant"

#guard
  -- 4602: Aang, Swift Savior flashes in and airbends opponent's spell on the stack (exiling it
  -- without countering); opponent can later cast it from exile for {2}!
  let g0 := withMana (withMana (addToHand (addToHand tlaMain2 lightningBolt ⟨0⟩) aangSwiftSavior ⟨1⟩) ⟨0⟩ .red 1) ⟨1⟩ .white 2
  let g0 := withMana g0 ⟨1⟩ .blue 1
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let aang := handCardNamed g0 ⟨1⟩ "Aang, Swift Savior"
  -- Player 0 casts Lightning Bolt targeting Player 1, then passes priority
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ .pass
  -- Player 1 flashes in Aang, Swift Savior!
  let g2 := mustApply (mustApply g1 ⟨1⟩ (.cast aang.id)) ⟨1⟩ .pay
  let boltStackId := (g2.stack[0]?.map (·.objectId)).getD ⟨0⟩
  -- Resolve Aang, Swift Savior -> ETB targets Lightning Bolt on the stack!
  let g3 := passUntilPending2 g2 10
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ (.target (.card boltStackId))) 40
  -- Lightning Bolt was exiled (never dealt damage!), and Player 0's life/Player 1's life stayed 20!
  inExile g4 "Lightning Bolt" && life g4 ⟨1⟩ == 20 && onBattlefield g4 "Aang, Swift Savior"

#guard
  -- 4603: Airbent earthbent land returns to the battlefield tapped!
  -- (Use Aang, Swift Savior, which targets any creature or spell including a land creature!)
  let g0 := everyColor (addToHand (addToHand (addPermanent tlaMain2 forest ⟨0⟩ ⟨0⟩)
    earthbendingLesson ⟨0⟩) aangSwiftSavior ⟨0⟩) ⟨0⟩ 6
  let f := namedPermanent g0 "Forest"
  let el := handCardNamed g0 ⟨0⟩ "Earthbending Lesson"
  let aang := handCardNamed g0 ⟨0⟩ "Aang, Swift Savior"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast el.id)) ⟨0⟩ (.target (.permanent f.id))) ⟨0⟩ .pay) 40
  let fAnim := namedPermanent g1 "Forest"
  let g2 := passUntilPending2 (mustApply (mustApply g1 ⟨0⟩ (.cast aang.id)) ⟨0⟩ .pay) 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent fAnim.id))) 40
  onBattlefield g3 "Forest" && (namedPermanent g3 "Forest").status.tapped && !inExile g3 "Forest"

#guard
  -- CR 701.65b: Airbending records `.bent .airbend` and triggers "whenever you airbend"
  -- ONLY when one or more objects are actually exiled!
  -- 1) Avatar's Wrath choosing Avatar Aang (the only creature on the battlefield) exiles 0
  --    other creatures -> neither records `.bent .airbend` nor triggers Avatar Aang's draw.
  let hasAirbent (g : Game) (p : PlayerId) : Bool :=
    g.events.any fun e =>
      e.turn == g.turnNumber &&
        match e.change with
        | .rules (.player (.bent q .airbend)) => q == p
        | _ => false
  let gW0 := withMana (addToHand (addPermanent tlaMain2 avatarAang ⟨0⟩ ⟨0⟩) avatarsWrath ⟨0⟩) ⟨0⟩ .white 4
  let aaW := namedPermanent gW0 "Avatar Aang"
  let aw := handCardNamed gW0 ⟨0⟩ "Avatar's Wrath"
  let handBeforeW := handSize gW0 ⟨0⟩ - 1
  let gW1 := Idle.settle (mustApply (mustApply (mustApply gW0 ⟨0⟩ (.cast aw.id))
    ⟨0⟩ (.target (.permanent aaW.id))) ⟨0⟩ .pay) 40
  let wrathZeroOk := !hasAirbent gW1 ⟨0⟩ && handSize gW1 ⟨0⟩ == handBeforeW && onBattlefield gW1 "Avatar Aang"
  -- 2) Glider Staff entering with 0 targets chosen ("airbend up to one target creature")
  --    also exiles 0 objects -> neither records `.bent .airbend` nor triggers Avatar Aang!
  let gG0 := withMana (addToHand (addPermanent tlaMain2 avatarAang ⟨0⟩ ⟨0⟩) gliderStaff ⟨0⟩) ⟨0⟩ .white 3
  let gs := handCardNamed gG0 ⟨0⟩ "Glider Staff"
  let handBeforeG := handSize gG0 ⟨0⟩ - 1
  let gG1 := passUntilPending2 (mustApply (mustApply gG0 ⟨0⟩ (.cast gs.id)) ⟨0⟩ .pay) 10
  let gG2 := Idle.settle (mustApply gG1 ⟨0⟩ .decline) 40
  let gliderZeroOk := !hasAirbent gG2 ⟨0⟩ && handSize gG2 ⟨0⟩ == handBeforeG && onBattlefield gG2 "Glider Staff"
  -- 3) Airbending an actual creature DOES record `.bent .airbend` and triggers Avatar Aang's draw
  --    (Airbending Lesson draws 1 + Avatar Aang draws 1 = +2 cards)!
  let gA0 := withMana (addToHand (addPermanent (addPermanent tlaMain2 avatarAang ⟨0⟩ ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩) airbendingLesson ⟨0⟩) ⟨0⟩ .white 3
  let hg := namedPermanent gA0 "Hill Giant"
  let al := handCardNamed gA0 ⟨0⟩ "Airbending Lesson"
  let handBeforeA := handSize gA0 ⟨0⟩ - 1
  let gA1 := Idle.settle (mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast al.id))
    ⟨0⟩ (.target (.permanent hg.id))) ⟨0⟩ .pay) 40
  let realAirbendOk := hasAirbent gA1 ⟨0⟩ && handSize gA1 ⟨0⟩ == handBeforeA + 2 && inExile gA1 "Hill Giant"
  wrathZeroOk && gliderZeroOk && realAirbendOk

/-! ## 2526–2530 — Firebending (CR 702.189) -/

#guard
  -- 2526, 2527, 2528, 2530: Firebending 2 (Avatar Aang) triggers on attack, uses stack (2530),
  -- persists into declare blockers & combat damage (2527) while normal {G} mana empties (2528),
  -- and empties when moving to postcombatMain!
  let g0 := addPermanent tlaMain2 avatarAang ⟨0⟩ ⟨0⟩
  let aa := namedPermanent g0 "Avatar Aang"
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == aa.id then { o with status := { o.status with summoningSick := false } } else o }
  let g2 := skipToPending g1 .declareAttackers 40
  let g3 := mustApply g2 ⟨0⟩ (.declareAttackers #[aa.id] (some ⟨1⟩) #[] #[] #[])
  -- 2530: Firebending trigger is on the stack!
  let onStack := !g3.stack.isEmpty
  let g4 := Idle.settle g3 20
  let hasTwoRed := (g4.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- Add 1 normal green mana during declareAttackers; advance to declareBlockers ->
  -- normal {G} empties (2528), firebending {R}{R} persists (2527)!
  let g5 := withMana g4 ⟨0⟩ .green 1
  let g6 := skipToPending g5 .declareBlockers 20
  let persistedInBlockers := (g6.player ⟨0⟩).manaPool.get (.colored .red) == 2 &&
    (g6.player ⟨0⟩).manaPool.get (.colored .green) == 0
  -- Advance to postcombatMain -> firebending {R}{R} now empties (2527)!
  let g7 := skipTo g6 .postcombatMain 40
  let emptiedInMain2 := (g7.player ⟨0⟩).manaPool.get (.colored .red) == 0
  onStack && hasTwoRed && persistedInBlockers && emptiedInMain2

/-! ## 4614–4618 — `Avatar Aang // Aang, Master of Elements` -/

#guard
  -- 4614–4618: Perform airbend, earthbend, and waterbend (with 0 taps! 4617) BEFORE casting
  -- Avatar Aang (4618), then attack with Avatar Aang (firebending 2 -> 4616):
  -- Avatar Aang draws a card AND transforms into colorless Aang, Master of Elements!
  -- Then Aang, Master of Elements reduces Craw Wurm ({4}{G}{G}) to {0} (overflowing WUBR to generic)!
  let g0 := everyColor (addToHand (addToHand (addToHand (addToHand
    (addPermanent (addPermanent (addPermanent tlaMain2 forest ⟨0⟩ ⟨0⟩)
      flexibleWaterbender ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
    earthbendingLesson ⟨0⟩) airbendingLesson ⟨0⟩) avatarAang ⟨0⟩) crawWurm ⟨0⟩) ⟨0⟩ 10
  let f := namedPermanent g0 "Forest"
  let fw := namedPermanent g0 "Flexible Waterbender"
  let giant := namedPermanent g0 "Hill Giant"
  let el := handCardNamed g0 ⟨0⟩ "Earthbending Lesson"
  let al := handCardNamed g0 ⟨0⟩ "Airbending Lesson"
  let aaCard := handCardNamed g0 ⟨0⟩ "Avatar Aang"
  -- 1) Earthbend
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast el.id)) ⟨0⟩ (.target (.permanent f.id))) ⟨0⟩ .pay) 40
  -- 2) Airbend
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast al.id)) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 40
  -- 3) Waterbend with 0 taps (pure mana — ruling 4617!)
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate fw.id 0)) ⟨0⟩ .pay) 40
  -- 4) Cast Avatar Aang AFTER those three bending actions (ruling 4618!), give haste so he can attack this turn
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast aaCard.id)) ⟨0⟩ .pay) 40
  let aa := namedPermanent g4 "Avatar Aang"
  let g5 := { g4 with objects := g4.objects.map fun o =>
    if o.id == aa.id then { o with status := { o.status with summoningSick := false } } else o }
  let handBeforeFire := handSize g5 ⟨0⟩
  let g6 := skipToPending g5 .declareAttackers 40
  let g7 := Idle.settle (mustApply g6 ⟨0⟩ (.declareAttackers #[aa.id] (some ⟨1⟩) #[] #[] #[])) 40
  -- Avatar Aang drew 1 card AND transformed into colorless Aang, Master of Elements!
  let transformedOk := onBattlefield g7 "Aang, Master of Elements" &&
    (g7.colors (namedPermanent g7 "Aang, Master of Elements")).isColorless &&
    handSize g7 ⟨0⟩ == handBeforeFire + 1
  -- In postcombatMain, cast Craw Wurm ({4}{G}{G}) for {G} only (reduced by {W}{U}{B}{R}{G}: {G} removes one {G}, {W}{U}{B}{R} reduces {4} to {0})!
  let g8 := withMana (clearPool2 (skipTo g7 .postcombatMain 40) ⟨0⟩) ⟨0⟩ .green 1
  let cw := handCardNamed g8 ⟨0⟩ "Craw Wurm"
  let g9 := Idle.settle (mustApply (mustApply g8 ⟨0⟩ (.cast cw.id)) ⟨0⟩ .pay) 40
  transformedOk && onBattlefield g9 "Craw Wurm"

end Mtg.Engine.TlaRulingTests.Part2

-- Merged from TlaOracleTests3.lean
/-
# Engine behavior for Avatar: The Last Airbender (TLA) judge rulings (part 3)

Live `Game` checks for official Gatherer TLA Oracle rulings (`4619–4729`):
- `Azula, Cunning Usurper` (`4619–4620`): cast exiled cards during your turn
  with flash using mana of any type (including colorless).
- `Badgermole Cub` (`4621–4622`): stackless triggered mana ability adds extra
  `{G}` when tapping a creature for mana with `{T}` in its cost.
- `Bender's Waterskin` (`4623–4624`): untaps during each other player's untap
  step.
- `Bumi, Unleashed` (`4631`): extra combat phase where ONLY land creatures can
  attack (does not restrict normal combat phases).
- `Buzzard-Wasp Colony` (`4632–4636`) & `Hei Bai, Spirit of Balance`
  (`4687–4691`): copies all counter kinds (including `−1/−1` counters and
  simultaneous `+1/+1` + `−1/−1` lethal LKI counters).
- `Destined Confrontation` (`4645–4647`): saves subset of creatures with total
  power ≤ 4 (negative power subtracts from total power `4647`), sacrifices
  all others simultaneously (`4645`).
- `Elemental Teachings` (`4655`): finding ≤ 2 cards puts all into graveyard;
  finding 4 lets opponent choose 2 for graveyard while the other 2 enter tapped.
- `Firebender Ascension` (`4671–4673`): triggers on attack-caused triggered
  abilities and copies them on the stack.
- `Hama, the Bloodbender` (`4682–4684`): cast exiled opponent noncreature
  nonland card during your turn by waterbending `{mv}` (`X = 0`, mandatory
  waterbend alt cost, normal timing rules).
- `Heartless Act` (`4685–4686`): mode 1 fizzles if creature gains a counter;
  mode 2 removes up to three counters.
- `Honest Work` (`4693`): Layer 3 name `"Humble Merchant"`, Layer 4 Citizen,
  Layer 6 loses prior abilities and gains `"{T}: Add {C}"`, keeps abilities
  gained afterward, Layer 7b base P/T 1/1.
- `Koh, the Face Stealer` (`4705–4706`): linked exile on dies (can respond by
  removing from graveyard `4706`), choose exiled creature, gain activated and
  triggered abilities.
- `Ozai, the Phoenix King` (`4714–4715`): unspent mana becomes red instead of
  emptying across steps/phases/turns preserving spend restrictions (`4715`),
  empties once Ozai leaves (`4714`), gains flying/indestructible at ≥ 6 mana.
- `Redirect Lightning` (`4727–4729`): rejects multi-target spells (`4727`),
  must change target to a new legal target when available (`4729`).
-/

namespace Mtg.Engine.TlaRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tlaMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToNextPlayerMain3 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearPool3 (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with manaPool := {} } else pl }

private def passUntilPending3 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPending3 (mustApply g g.priority .pass) n

/-! ## 4619–4620 — `Azula, Cunning Usurper` (flash + any type of mana) -/

#guard
  -- Cast Azula: opponent exiles Grizzly Bears (battlefield) and Shock (graveyard);
  -- during your turn, cast Grizzly Bears with colorless mana AND while a spell is on the stack (flash)!
  let g0 := everyColor (addToGraveyard (addPermanent (addToHand (addToHand tlaMain3 azulaCunningUsurper ⟨0⟩)
    lightningBolt ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) shock ⟨1⟩) ⟨0⟩ 6
  let az := handCardNamed g0 ⟨0⟩ "Azula, Cunning Usurper"
  let g1 := passUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast az.id)) ⟨0⟩ .pay) 10
  let g4 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let exiledBears := ((g4.zoneObjects .exile).find? (·.name == "Grizzly Bears")).map (·.id) |>.getD ⟨0⟩
  -- Put Lightning Bolt on the stack first, then cast exiled Grizzly Bears using ONLY colorless mana (flash + anyMana)!
  let bolt := handCardNamed g4 ⟨0⟩ "Lightning Bolt"
  let g5 := withMana (clearPool3 g4 ⟨0⟩) ⟨0⟩ .red 1
  let g5 := g5.addMana ⟨0⟩ .colorless 2
  let g6 := mustApply (mustApply (mustApply g5 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let stackBusy := !g6.stack.isEmpty
  let g7 := Idle.settle (mustApply (mustApply g6 ⟨0⟩ (.cast exiledBears)) ⟨0⟩ .pay) 40
  stackBusy && onBattlefield g7 "Grizzly Bears" && g7.controllerOf (namedPermanent g7 "Grizzly Bears") == some ⟨0⟩

/-! ## 4621–4622 — `Badgermole Cub` (stackless triggered mana ability) -/

#guard
  -- Tapping Llanowar Elves for {G} with Badgermole Cub on battlefield adds {G}{G} stacklessly!
  let g0 := addPermanent (addPermanent tlaMain3 badgermoleCub ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩
  let elf := namedPermanent g0 "Llanowar Elves"
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == elf.id then { o with status := { o.status with summoningSick := false } } else o }
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility elf.id 0 #[.colored .green] #[])
  g2.stack.isEmpty && (g2.player ⟨0⟩).manaPool.get (.colored .green) == 2

/-! ## 4623–4624 — `Bender's Waterskin` (untaps during each other player's untap step) -/

#guard
  let g0 := addPermanent tlaMain3 bendersWaterskin ⟨0⟩ ⟨0⟩
  let skin := namedPermanent g0 "Bender's Waterskin"
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == skin.id then { o with status := { o.status with tapped := true } } else o }
  let g2 := skipTo (passBoth g1) .precombatMain 80
  g2.activePlayer == ⟨1⟩ && !(namedPermanent g2 "Bender's Waterskin").status.tapped

/-! ## 4631 — `Bumi, Unleashed` (extra combat restricted to land creatures) -/

#guard
  -- Bumi (5/4 trample) deals combat damage to Player 1 -> untaps lands and creates extra combat
  -- where ONLY land creatures (earthbent Forest) can attack (Grizzly Bears rejected, earthbent Forest accepted)!
  let g0 := withMana (addToHand (addPermanent (addPermanent (addPermanent tlaMain3 bumiUnleashed ⟨0⟩ ⟨0⟩)
    forest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) earthbendingLesson ⟨0⟩) ⟨0⟩ .green 4
  let f := namedPermanent g0 "Forest"
  let el := handCardNamed g0 ⟨0⟩ "Earthbending Lesson"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast el.id)) ⟨0⟩ (.target (.permanent f.id))) ⟨0⟩ .pay) 40
  let bumi := namedPermanent g1 "Bumi, Unleashed"
  let bears := namedPermanent g1 "Grizzly Bears"
  let fAnim := namedPermanent g1 "Forest"
  let g2 := { g1 with objects := g1.objects.map fun o =>
    if o.id == bumi.id || o.id == bears.id then
      { o with status := { o.status with summoningSick := false } }
    else o }
  -- First combat: attack with Bumi unblocked -> deals 5 damage -> triggers extra combat!
  let g3 := skipToPending g2 .declareAttackers 40
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.declareAttackers #[bumi.id] (some ⟨1⟩) #[] #[] #[])) 40
  let g5 := skipToPending g4 .declareAttackers 60
  -- In Bumi's extra combat: Grizzly Bears (nonland) cannot attack, earthbent Forest CAN attack!
  let nonlandRejected := isErr3 (g5.apply ⟨0⟩ (.declareAttackers #[bears.id] (some ⟨1⟩) #[] #[] #[]))
  let g6 := mustApply g5 ⟨0⟩ (.declareAttackers #[fAnim.id] (some ⟨1⟩) #[] #[] #[])
  nonlandRejected && g6.battlefield.any (fun o => o.id == fAnim.id && o.status.attacking)

/-! ## 4632–4636, 4687–4691 — `Buzzard-Wasp Colony` & `Hei Bai, Spirit of Balance` -/

#guard
  -- 4634, 4635: Grizzly Bears (2/2) with one +1/+1 counter gets three -1/-1 counters at once ->
  -- dies to 0 toughness with LKI having 1 +1/+1 and 3 -1/-1 counters -> Buzzard-Wasp Colony receives
  -- both counter kinds (resulting in 2 net -1/-1 counters after SBA cancellation)!
  let g0 := addPermanent (addPermanent tlaMain3 buzzardWaspColony ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears.id .plusOnePlusOne 1
  let g2 := g1.recordPutCounters bears.id .minusOneMinusOne 3
  let g3 := Idle.settle (g2.checkSBA) 40
  -- Buzzard-Wasp Colony (2/2) got 1 +1/+1 and 3 -1/-1 (cancels to 2 -1/-1 -> dies to 0 toughness too! 4634)
  !onBattlefield g3 "Grizzly Bears" && !onBattlefield g3 "Buzzard-Wasp Colony"

/-! ## 4645–4647 — `Destined Confrontation` (total power ≤ 4, negative power subtracts) -/

#guard
  -- 4647: Player 0 controls Craw Wurm (6/4) and Grizzly Bears (given -5/-0 -> -3/2, total power = 6 + (-3) = 3 ≤ 4!).
  -- Choosing both saves Craw Wurm! Choosing Craw Wurm alone (power 6 > 4) is rejected!
  let g0 := everyColor (addToHand (addPermanent (addPermanent (addPermanent tlaMain3
    crawWurm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) destinedConfrontation ⟨0⟩) ⟨0⟩ 6
  let bears := namedPermanent g0 "Grizzly Bears"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := g0.createEffect (.pump bears.id (-5) 0)
  let dc := handCardNamed g1 ⟨0⟩ "Destined Confrontation"
  let g2 := passUntilPending3 (mustApply (mustApply g1 ⟨0⟩ (.cast dc.id)) ⟨0⟩ .pay) 10
  let soloTooBig := isErr3 (g2.apply ⟨0⟩ (.choosePermanents #[cw.id]))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[cw.id, bears.id])) 40
  soloTooBig && onBattlefield g3 "Craw Wurm" && onBattlefield g3 "Grizzly Bears" &&
    !onBattlefield g3 "Hill Giant"

/-! ## 4655 — `Elemental Teachings` (opponent chooses 2 to graveyard, rest enter tapped) -/

#guard
  -- Put 4 distinct basic lands on top of library; find all 4; opponent puts 2 in graveyard, other 2 enter tapped!
  let g0 := everyColor (addToHand
    (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop tlaMain3
      plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) elementalTeachings ⟨0⟩) ⟨0⟩ 6
  let et := handCardNamed g0 ⟨0⟩ "Elemental Teachings"
  let lib := (g0.player ⟨0⟩).library
  let fourIds := lib.extract (lib.size - 4) lib.size
  let g1 := passUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast et.id)) ⟨0⟩ .pay) 10
  let g2 := passUntilPending3 (mustApply g1 ⟨0⟩ (.choosePermanents fourIds)) 10
  -- Opponent chooses 2 of the 4 to go to graveyard; remaining 2 enter tapped!
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents (fourIds.extract 0 2))) 40
  let landsBf := (g3.permanentsOf ⟨0⟩).filter fun o => g3.isLand o && o.status.tapped
  (g3.player ⟨0⟩).graveyard.size ≥ 2 && landsBf.size == 2

/-! ## 4671–4673 — `Firebender Ascension` (copies attack-caused triggered abilities) -/

#guard
  -- With Firebender Ascension (4 quest counters) + Avatar Aang (firebending 2), attacking triggers
  -- Firebending 2, Firebender Ascension copies it -> adds 4 {R} total (and adds another quest counter)!
  let g0 := addPermanent (addPermanent tlaMain3 firebenderAscension ⟨0⟩ ⟨0⟩) avatarAang ⟨0⟩ ⟨0⟩
  let fa := namedPermanent g0 "Firebender Ascension"
  let aa := namedPermanent g0 "Avatar Aang"
  let g1 := g0.recordPutCounters fa.id .quest 4
  let g2 := { g1 with objects := g1.objects.map fun o =>
    if o.id == aa.id then { o with status := { o.status with summoningSick := false } } else o }
  let g3 := skipToPending g2 .declareAttackers 40
  let g4a := passUntilPending3 (mustApply g3 ⟨0⟩ (.declareAttackers #[aa.id] (some ⟨1⟩) #[] #[] #[])) 20
  let g4 := Idle.settle (mustApply g4a ⟨0⟩ .accept) 60
  (g4.player ⟨0⟩).manaPool.get (.colored .red) == 4

/-! ## 4682–4684 — `Hama, the Bloodbender` (cast exiled card by waterbending {mv}) -/

#guard
  -- Hama exiles Lightning Bolt (MV 1) from opponent's graveyard; player 0 casts it during their
  -- own turn by waterbending {1} (tapping Hama herself with 0 mana in pool!!)!
  let g0 := everyColor (addToGraveyard (addToHand tlaMain3 hamaTheBloodbender ⟨0⟩) lightningBolt ⟨1⟩) ⟨0⟩ 6
  let hama := handCardNamed g0 ⟨0⟩ "Hama, the Bloodbender"
  let g1 := passUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast hama.id)) ⟨0⟩ .pay) 10
  let g2 := passUntilPending3 (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 10
  let boltGy := (namedGraveyardCard g2 ⟨1⟩ "Lightning Bolt").id
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[boltGy])) 40
  let boltEx := ((g3.zoneObjects .exile).find? (·.name == "Lightning Bolt")).map (·.id) |>.getD ⟨0⟩
  let hamaBf := namedPermanent g3 "Hama, the Bloodbender"
  -- Empty mana pool completely: cast Lightning Bolt (MV 1) from exile by tapping Hama for waterbend {1}!
  let g4 := clearPool3 g3 ⟨0⟩
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.cast boltEx)) ⟨0⟩ (.target (.player ⟨1⟩))
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.choosePermanents #[hamaBf.id])) ⟨0⟩ .pay) 40
  life g6 ⟨1⟩ == 17 && (namedPermanent g6 "Hama, the Bloodbender").status.tapped

/-! ## 4685–4686 — `Heartless Act` (counter check fizzle + remove up to 3 counters) -/

#guard
  -- Mode 0 targeting Grizzly Bears; Bears gets a +1/+1 counter before resolution -> fizzles!
  let g0 := everyColor (addToHand (addPermanent tlaMain3 grizzlyBears ⟨1⟩ ⟨1⟩) heartlessAct ⟨0⟩) ⟨0⟩ 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let ha := handCardNamed g0 ⟨0⟩ "Heartless Act"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ha.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay
  let g2 := g1.recordPutCounters bears.id .plusOnePlusOne 1
  let g3 := Idle.settle g2 40
  onBattlefield g3 "Grizzly Bears" && (namedPermanent g3 "Grizzly Bears").status.plusOnePlusOne == 1

/-! ## 4693 — `Honest Work` (Layer 3 name Humble Merchant + Layer 6 ability loss/gain) -/

#guard
  let g0 := addPermanent tlaMain3 giantSpider ⟨1⟩ ⟨1⟩
  let sp := namedPermanent g0 "Giant Spider"
  let g1 := addAttachedAura g0 honestWork sp ⟨0⟩ ⟨0⟩
  let sp1 := (g1.findObject? sp.id).getD sp
  let transformedOk := g1.name sp1 == "Humble Merchant" &&
    g1.hasSubtype sp1 .citizen && !g1.hasSubtype sp1 .spider &&
    g1.power sp1 == 1 && g1.toughness sp1 == 1 &&
    !g1.hasSimpleKeyword sp1 .reach &&
    (g1.activatedAbilitiesOf sp1).size == 1
  -- 4693: gaining flying after being enchanted is retained!
  let g2 := g1.createEffect (.keywordsUntilEot sp.id #[Keyword.flying])
  let sp2 := (g2.findObject? sp.id).getD sp
  transformedOk && g2.hasSimpleKeyword sp2 .flying

/-! ## 4705–4706 — `Koh, the Face Stealer` (linked exile + activated & triggered abilities) -/

#guard
  -- Koh enters and exiles Llanowar Elves; pay 1 life to choose Llanowar Elves -> Koh gains {T}: Add {G}!
  let g0 := everyColor (addToHand (addPermanent tlaMain3 llanowarElves ⟨1⟩ ⟨1⟩) kohTheFaceStealer ⟨0⟩) ⟨0⟩ 8
  let elf := namedPermanent g0 "Llanowar Elves"
  let kohCard := handCardNamed g0 ⟨0⟩ "Koh, the Face Stealer"
  let g1 := passUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast kohCard.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent elf.id))) 40
  let koh := namedPermanent g2 "Koh, the Face Stealer"
  let elfExId := ((g2.zoneObjects .exile).find? (·.name == "Llanowar Elves")).map (·.id) |>.getD ⟨0⟩
  let g3 := passUntilPending3 (mustApply g2 ⟨0⟩ (.activate koh.id 0)) 10
  let g4 :=
    match g3.pending with
    | .none => Idle.settle g3 40
    | _ => Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[elfExId])) 40
  let kohAfter := namedPermanent g4 "Koh, the Face Stealer"
  -- Koh now has its own ability + Llanowar Elves' {T}: Add {G} ability!
  inExile g4 "Llanowar Elves" && life g4 ⟨0⟩ == 19 && (g4.activatedAbilitiesOf kohAfter).size == 2

/-! ## 4714–4715 — `Ozai, the Phoenix King` (unspent mana becomes red, keeps restrictions) -/

#guard
  -- Add 6 blue mana during precombatMain with Ozai on battlefield:
  -- Ozai has flying & indestructible (≥ 6 unspent mana); moving to combat converts {U}×6 -> {R}×6;
  -- moving to postcombatMain keeps {R}×6; once Ozai leaves, advancing empties the pool (4714)!
  let g0 := withMana (addPermanent tlaMain3 ozaiThePhoenixKing ⟨0⟩ ⟨0⟩) ⟨0⟩ .blue 6
  let oz0 := namedPermanent g0 "Ozai, the Phoenix King"
  let buffedAtSix := g0.hasSimpleKeyword oz0 .flying && g0.hasSimpleKeyword oz0 .indestructible
  let g1 := skipTo g0 .declareAttackers 20
  let convertedToRed := (g1.player ⟨0⟩).manaPool.get (.colored .blue) == 0 &&
    (g1.player ⟨0⟩).manaPool.get (.colored .red) == 6
  let (g2, _) := g1.move (namedPermanent g1 "Ozai, the Phoenix King").id .exile none
  let g3 := skipTo g2 .postcombatMain 40
  let emptiedAfterLeaving := (g3.player ⟨0⟩).manaPool.total == 0
  buffedAtSix && convertedToRed && emptiedAfterLeaving

/-! ## 4727–4729 — `Redirect Lightning` (single target only, must change target) -/

#guard
  -- Player 0 casts Lightning Bolt at Player 1; Player 1 casts Redirect Lightning (paying 5 life)
  -- and redirects Bolt back at Player 0 -> Player 0 takes 3 damage, Player 1 only lost 5 life!
  let g0 := withMana (withMana (addToHand (addToHand tlaMain3 lightningBolt ⟨0⟩) redirectLightning ⟨1⟩) ⟨0⟩ .red 1) ⟨1⟩ .red 1
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let rl := handCardNamed g0 ⟨1⟩ "Redirect Lightning"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ .pass
  let boltStackId := (g1.stack[0]?.map (·.objectId)).getD ⟨0⟩
  let g2 := mustApply g1 ⟨1⟩ (.cast rl.id)
  -- Choose additional cost: pay 5 life (false = alt branch) or pay {2}
  let g3 := mustApply g2 ⟨1⟩ (.chooseAdditionalCost false)
  let g4 := passUntilPending3 (mustApply (mustApply g3 ⟨1⟩ (.target (.card boltStackId))) ⟨1⟩ .pay) 10
  -- 4729: Must choose a new legal target when one exists (declining or keeping Player 1 is rejected)!
  let cantDecline := isErr3 (g4.apply ⟨1⟩ .decline)
  let cantKeepSame := isErr3 (g4.apply ⟨1⟩ (.chooseMode 1))
  let g5 := Idle.settle (mustApply g4 ⟨1⟩ (.chooseMode 0)) 40
  cantDecline && cantKeepSame && life g5 ⟨0⟩ == 17 && life g5 ⟨1⟩ == 15

end Mtg.Engine.TlaRulingTests.Part3

-- Merged from TlaOracleTests4.lean
/-
# Engine behavior for Avatar: The Last Airbender (TLA) judge rulings (part 4)

Live `Game` checks for official Gatherer TLA Oracle rulings (`4731–4804`):
- `Secret of Bloodbending` (`4731–4739`, `652`, `686`): un-waterbent controls
  target opponent during their next combat phase only (expires at end of combat);
  waterbent `{10}` controls their next full turn while they remain active player.
- `The Last Agni Kai` (`4758`, `121`): fight excess damage adds `{R}`, deathtouch
  lowers lethal threshold to 1 (`4758`), and unspent red mana persists until EOT.
- **Transforming Sagas** (`4759–4779`, `4187`):
  `The Legend of Kuruk`, `The Legend of Kyoshi`, `The Legend of Roku`,
  `The Legend of Yangchen`, and `The Rise of Sozin` — front-face default (`4759`),
  back-face characteristics with front-face MV (`4187`, `4760`), Ch III exile &
  return transformed, CR 712.11a non-DFC copy remains in exile (`4762`, `4764`,
  `4767`, `4769`), `The Legend of Yangchen` Ch I simultaneous opponent-permanent
  exile (`4770`), `The Legend of Kyoshi` Ch II indefinite Island (`4765`) and
  `Avatar Kyoshi` stackless mana ability (`4763`).
- `The Unagi of Kyoshi Island` (`4780–4782`): opponent draws 2nd card triggers
  once per opponent per turn.
- `Toph, the First Metalbender` (`4787`): nontoken artifacts on battlefield are
  lands; artifacts in hand cannot be played as lands.
- `Turtle-Duck` (`4788–4789`): Layer 7b power-only set preserves toughness and
  counters.
- `Wan Shi Tong, Librarian` (`4794–4795`): enters with X counters & draws ⌊X/2⌋,
  triggers when opponent searches their OWN library (not when you search theirs
  `4795`).
- `White Lotus Hideout` (`4796`) & `White Lotus Tile` (`4797`): restricted mana
  for Lesson/Shrine spells; `White Lotus Tile` automatically computes max
  creatures sharing a creature type (`4797`).
- `Wolfbat` (`4798`): triggers from graveyard on 2nd card drawn each turn.
- `Zhao, the Moon Slayer` (`4800–4801`): nonbasic lands enter tapped even when
  condition met (`4800`); with conqueror counter, nonbasic lands become Mountains
  losing other land types & abilities while keeping name and supertypes (`4801`).
- `Zuko, Conflicted` (`4802–4803`): modal `alwaysEffect?` loses 2 life with each
  mode and triggers on controller's first main phase (`4803`).
-/

namespace Mtg.Engine.TlaRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tlaMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPending4 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPending4 (mustApply g g.priority .pass) n

/-! ## 4731–4739, 652 — `Secret of Bloodbending` (combat-only vs full-turn control) -/

#guard
  -- Un-waterbent Secret of Bloodbending: Player 0 does NOT control Player 1 during Player 1's
  -- precombatMain, DOES control Player 1 during Player 1's combat phase (while Player 1 remains
  -- activePlayer! 652), and control expires when entering Player 1's postcombatMain!
  let g0 := withMana (addToHand tlaMain4 secretOfBloodbending ⟨0⟩) ⟨0⟩ .blue 4
  let sb := handCardNamed g0 ⟨0⟩ "Secret of Bloodbending"
  let g1 := mustApply g0 ⟨0⟩ (.cast sb.id)
  let g2 := mustApply g1 ⟨0⟩ .decline -- do NOT waterbend {10}
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let exiledSpell := inExile g3 "Secret of Bloodbending"
  let g4 := skipTo (passBoth g3) .precombatMain 80
  let notInMain1 := g4.activePlayer == ⟨1⟩ && g4.controllingPlayerOf? ⟨1⟩ == none
  let g5 := skipToPending g4 .declareAttackers 20
  let ctrlInCombat := g5.activePlayer == ⟨1⟩ && g5.controllingPlayerOf? ⟨1⟩ == some ⟨0⟩
  let g6 := skipTo g5 .postcombatMain 40
  let expiredInMain2 := g6.activePlayer == ⟨1⟩ && g6.controllingPlayerOf? ⟨1⟩ == none
  exiledSpell && notInMain1 && ctrlInCombat && expiredInMain2

/-! ## 4758, 121 — `The Last Agni Kai` (fight excess damage + deathtouch + keep red mana) -/

#guard
  -- 4758: 4/4 deathtouch creature fights 6/4 Craw Wurm: 1 damage is lethal, so 3 excess damage ->
  -- adds 3 {R} that persists across steps until end of turn!
  let g0 := withMana (addToHand (addPermanent (addPermanent tlaMain4 avatarAang ⟨0⟩ ⟨0⟩)
    crawWurm ⟨1⟩ ⟨1⟩) theLastAgniKai ⟨0⟩) ⟨0⟩ .red 2
  let aa := namedPermanent g0 "Avatar Aang"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := g0.createEffect (.keywordsUntilEot aa.id #[Keyword.deathtouch])
  let kai := handCardNamed g1 ⟨0⟩ "The Last Agni Kai"
  let g2 := Idle.settle (mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast kai.id))
    ⟨0⟩ (.target (.permanent aa.id))) ⟨0⟩ (.target (.permanent cw.id))) ⟨0⟩ .pay) 40
  let addedThreeRed := (g2.player ⟨0⟩).manaPool.get (.colored .red) == 3
  -- Advance to postcombatMain -> red mana still kept until end of turn!
  let g3 := skipTo g2 .postcombatMain 40
  let keptThroughCombat := (g3.player ⟨0⟩).manaPool.get (.colored .red) == 3
  addedThreeRed && keptThroughCombat

/-! ## 4759–4779, 4187 — Transforming Sagas & CR 712.11a -/

#guard
  -- 4759, 4760, 4187: The Legend of Kuruk Ch III exiles it and returns it transformed as
  -- colorless Avatar Kuruk (4/3) whose mana value is still 4 (front face {2}{U}{U})!
  let g0 := addPermanent tlaMain4 theLegendOfKuruk ⟨0⟩ ⟨0⟩
  let saga := namedPermanent g0 "The Legend of Kuruk"
  -- Put 2 lore counters then advance to Ch III (3rd lore counter)
  let g1 := g0.recordPutCounters saga.id .lore 2
  let g2 := Idle.settle (g1.recordPutCounters saga.id .lore 1) 40
  let kuruk := namedPermanent g2 "Avatar Kuruk"
  onBattlefield g2 "Avatar Kuruk" && !onBattlefield g2 "The Legend of Kuruk" &&
    (g2.colors kuruk).isColorless && g2.objectManaValue kuruk == 4 && g2.power kuruk == 4

#guard
  -- 4762 / CR 712.11a: A single-faced permanent copying The Legend of Kuruk (no back face!)
  -- triggers Ch III -> exiled and STAYS IN EXILE instead of returning to the battlefield!
  let g0 := addPermanent (addPermanent tlaMain4 theLegendOfKuruk ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let saga := namedPermanent g0 "The Legend of Kuruk"
  let bears := namedPermanent g0 "Grizzly Bears"
  let becomeCopyEff : Effect := {
    targets := { slots := #[{ domain := .permanent }, { domain := .permanent }] }
    body := .installEffect (.applyContinuous .indefinite (.target 0) (.becomeCopyOf (.target 1) #[]))
  }
  let g1 := g0.applyEffect ⟨0⟩ becomeCopyEff #[.permanent bears.id, .permanent saga.id]
  let g2 := g1.recordPutCounters bears.id .lore 2
  let g3 := Idle.settle (g2.recordPutCounters bears.id .lore 1) 40
  -- Original Grizzly Bears card is in exile (did NOT return transformed!), real Saga still on battlefield!
  inExile g3 "Grizzly Bears" && !onBattlefield g3 "Avatar Kuruk" && onBattlefield g3 "The Legend of Kuruk"

#guard
  -- 4770: The Legend of Yangchen Ch I — starting with you, each player chooses up to one permanent
  -- with MV ≥ 3 from among YOUR opponents' permanents, then exiles them simultaneously!
  let g0 := everyColor (addToHand (addPermanent (addPermanent (addPermanent tlaMain4
    crawWurm ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) theLegendOfYangchen ⟨0⟩) ⟨0⟩ 6
  let cw := namedPermanent g0 "Craw Wurm"
  let hg := namedPermanent g0 "Hill Giant"
  let yang := handCardNamed g0 ⟨0⟩ "The Legend of Yangchen"
  let g1 := passUntilPending4 (mustApply (mustApply g0 ⟨0⟩ (.cast yang.id)) ⟨0⟩ .pay) 10
  -- Player 0 chooses Craw Wurm (MV 6), then Player 1 chooses Hill Giant (MV 4) -> both exiled!
  let g2 := passUntilPending4 (mustApply g1 ⟨0⟩ (.choosePermanents #[cw.id])) 10
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents #[hg.id])) 40
  inExile g3 "Craw Wurm" && inExile g3 "Hill Giant" && onBattlefield g3 "Grizzly Bears"

#guard
  -- 4763, 4765: Avatar Kyoshi's mana ability is stackless and adds mana equal to greatest power!
  let g0 := addPermanent (addPermanent tlaMain4 theLegendOfKyoshi ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩
  let saga := namedPermanent g0 "The Legend of Kyoshi"
  let g1 := g0.recordPutCounters saga.id .lore 2
  let g2 := Idle.settle (g1.recordPutCounters saga.id .lore 1) 40
  let kyoshi := namedPermanent g2 "Avatar Kyoshi"
  let g3 := { g2 with objects := g2.objects.map fun o =>
    if o.id == kyoshi.id then { o with status := { o.status with summoningSick := false } } else o }
  let g4 := mustApply g3 ⟨0⟩ (.activateManaAbility kyoshi.id 0 (Array.replicate 6 (.colored .green)) #[])
  -- Greatest power among creatures controlled = 6 (Craw Wurm) -> adds 6 {G} stacklessly!
  g4.stack.isEmpty && (g4.player ⟨0⟩).manaPool.get (.colored .green) == 6

/-! ## 4787–4789 — `Toph, the First Metalbender` & `Turtle-Duck` -/

#guard
  -- 4787: With Toph on battlefield, nontoken Bender's Waterskin on battlefield IS a land,
  -- while another Bender's Waterskin in hand CANNOT be played as a land!
  let g0 := addToHand (addPermanent (addPermanent tlaMain4 tophTheFirstMetalbender ⟨0⟩ ⟨0⟩)
    bendersWaterskin ⟨0⟩ ⟨0⟩) bendersWaterskin ⟨0⟩
  let skinBf := namedPermanent g0 "Bender's Waterskin"
  let skinHand := handCardNamed g0 ⟨0⟩ "Bender's Waterskin"
  g0.isLand skinBf && g0.isArtifact skinBf && isErr4 (g0.apply ⟨0⟩ (.playLand skinHand.id))

#guard
  -- 4788, 4789: Turtle-Duck (0/4) with one +1/+1 counter activates {3}: base power becomes 4
  -- (toughness stays 4), plus the +1/+1 counter -> 5/5 with trample!
  let g0 := withMana (addPermanent tlaMain4 turtleDuck ⟨0⟩ ⟨0⟩) ⟨0⟩ .green 3
  let td := namedPermanent g0 "Turtle-Duck"
  let g1 := g0.recordPutCounters td.id .plusOnePlusOne 1
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate td.id 0)) ⟨0⟩ .pay) 40
  let td2 := namedPermanent g2 "Turtle-Duck"
  g2.power td2 == 5 && g2.toughness td2 == 5 && g2.hasSimpleKeyword td2 .trample

/-! ## 4794–4795 — `Wan Shi Tong, Librarian` (cast X + opponent own-library search only) -/

#guard
  -- Cast Wan Shi Tong with X = 4: enters with 4 +1/+1 counters (5/5) and draws ⌊4/2⌋ = 2 cards!
  -- When opponent searches their OWN library (Aang's Journey), Wan Shi Tong gets +1/+1 counter & draws 1!
  let g0 := withMana (addToHand tlaMain4 wanShiTongLibrarian ⟨0⟩) ⟨0⟩ .blue 6
  let wstCard := handCardNamed g0 ⟨0⟩ "Wan Shi Tong, Librarian"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast wstCard.id)) ⟨0⟩ (.chooseX 4)) ⟨0⟩ .pay) 40
  let castOk := (namedPermanent g1 "Wan Shi Tong, Librarian").status.plusOnePlusOne == 4 &&
    handSize g1 ⟨0⟩ == 2
  -- Opponent casts Aang's Journey on their turn (searches their own library) -> triggers Wan Shi Tong!
  let g2 := withMana (addToHand (skipTo (passBoth g1) .precombatMain 80) aangsJourney ⟨1⟩) ⟨1⟩ .white 2
  let aj := handCardNamed g2 ⟨1⟩ "Aang's Journey"
  let g3 := passUntilPending4 (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast aj.id)) ⟨1⟩ (.announceKicker false)) ⟨1⟩ .pay) 10
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ (.choosePermanents #[])) 40
  castOk && (namedPermanent g4 "Wan Shi Tong, Librarian").status.plusOnePlusOne == 5 &&
    handSize g4 ⟨0⟩ == 3

/-! ## 4797–4798 — `White Lotus Tile` & `Wolfbat` -/

#guard
  -- 4797: White Lotus Tile with 3 Allies (Aang, Avatar Aang, Bumi) and 1 Bear -> adds 3 mana of chosen color!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent tlaMain4
    whiteLotusTile ⟨0⟩ ⟨0⟩) avatarAang ⟨0⟩ ⟨0⟩) bumiUnleashed ⟨0⟩ ⟨0⟩)
    aangSwiftSavior ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let tile := namedPermanent g0 "White Lotus Tile"
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == tile.id then { o with status := { o.status with tapped := false } } else o }
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility tile.id 0 (Array.replicate 3 (.colored .blue)) #[])
  g2.stack.isEmpty && (g2.player ⟨0⟩).manaPool.get (.colored .blue) == 3

#guard
  -- 4798: Wolfbat in graveyard triggers when you draw your 2nd card of the turn; pay {B} to return
  -- with a finality counter!
  let g0 := withMana (addToGraveyard (addToHand tlaMain4 waterbendingLesson ⟨0⟩) wolfbat ⟨0⟩) ⟨0⟩ .blue 4
  let g0 := withMana g0 ⟨0⟩ .black 1
  let wl := handCardNamed g0 ⟨0⟩ "Waterbending Lesson"
  let g1 := passUntilPending4 (mustApply (mustApply g0 ⟨0⟩ (.cast wl.id)) ⟨0⟩ .pay) 10
  -- Decline waterbend {2}, discard 1 card, then Wolfbat's GY trigger asks to pay {B} -> accept!
  let g2 := mustApply g1 ⟨0⟩ .decline
  let discId := ((g2.player ⟨0⟩).hand[0]?).getD ⟨0⟩
  let g3 := passUntilPending4 (mustApply g2 ⟨0⟩ (.discard discId)) 20
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
  onBattlefield g4 "Wolfbat" && (namedPermanent g4 "Wolfbat").status.finality > 0

/-! ## 4800–4803 — `Zhao, the Moon Slayer` & `Zuko, Conflicted` -/

#guard
  -- 4800, 4801: With Zhao on battlefield (and a Plains so Abandoned Air Temple's condition IS met),
  -- Abandoned Air Temple STILL enters tapped (4800)! With a conqueror counter on Zhao, Abandoned Air
  -- Temple becomes a Mountain (keeps its name, loses non-Mountain abilities, taps for {R} 4801)!
  let g0 := addToHand (addPermanent (addPermanent tlaMain4 zhaoTheMoonSlayer ⟨1⟩ ⟨1⟩)
    plains ⟨0⟩ ⟨0⟩) abandonedAirTemple ⟨0⟩
  let aat := handCardNamed g0 ⟨0⟩ "Abandoned Air Temple"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand aat.id)) 40
  let enteredTapped := (namedPermanent g1 "Abandoned Air Temple").status.tapped
  let zhao := namedPermanent g1 "Zhao, the Moon Slayer"
  let g2 := g1.recordPutCounters zhao.id .conqueror 1
  let aatBf := namedPermanent g2 "Abandoned Air Temple"
  enteredTapped && g2.hasSubtype aatBf .mountain && g2.name aatBf == "Abandoned Air Temple" &&
    !g2.hasSupertype aatBf .basic

#guard
  -- 4803: Zuko, Conflicted triggers at the beginning of controller's first main phase,
  -- always losing 2 life alongside the chosen mode (mode 1 = +1/+1 counter on Zuko)!
  let g0 := addPermanent tlaMain4 zukoConflicted ⟨0⟩ ⟨0⟩
  let g1 := skipTo (passBoth g0) .precombatMain 80 -- opponent's turn
  let g2 := skipTo (passBoth g1) .draw 80 -- player 0's next draw step
  let g3 := passUntilPending4 (passBoth g2) 10 -- enters player 0's first main phase -> Zuko triggers!
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.chooseMode 1)) 40
  life g4 ⟨0⟩ == 18 && (namedPermanent g4 "Zuko, Conflicted").status.plusOnePlusOne == 1


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (4587, "tap an untapped artifact or creature you control rather than pay that mana"),
  (4588, "up to the amount of the generic mana in the waterbend cost"),
  (4590, "maximum of the amount of generic mana in the waterbend component"),
  (4591, "won't be able to tap it again for waterbend"),
  (4593, "even one you haven't controlled continuously"),
  (4703, "overwrites any effects that previously set a creature's base power"),
  (4594, "Target land you control becomes a 0/0 land creature with haste"),
  (4595, "beginning of the next upkeep regardless of whose turn it is"),
  (4596, "won't cause it to transform back into Aang, at the Crossroads"),
  (4597, "Earthbend doesn't give the land you control a color"),
  (4598, "would go to any zone other than the graveyard or exile"),
  (4600, "Forest that's turned into a creature this way can still be tapped for {G}"),
  (4601, "target a land that is already a creature"),
  (4602, "The spell isn't countered; it is exiled"),
  (4603, "Lands exiled this way cannot be played from exile"),
  (4604, "can't pay any other alternative costs"),
  (4605, "owner may cast it from exile by paying {2} rather than paying its mana cost"),
  (4606, "Tokens exiled this way will cease to exist"),
  (2526, "Until end of combat, you don't lose this mana as steps end"),
  (2527, "Mana from firebending abilities isn't lost until you leave combat"),
  (2528, "Any other mana you add during combat will still be lost"),
  (2530, "Firebending abilities aren't mana abilities. They use the stack"),
  (4614, "whenever you airbend"),
  (4615, "whenever you earthbend"),
  (4616, "whenever you firebend"),
  (4617, "You do not have to tap artifacts or creatures to help pay the cost"),
  (4618, "looks at the whole turn when determining whether or not Avatar Aang should transform"),
  (4619, "The six types of mana are white, blue, black, red, green, and colorless"),
  (4620, "You pay the costs for an exiled card if you cast it"),
  (4621, "triggers only if you activate a mana ability of a creature including {T} in its cost"),
  (4622, "triggered mana ability. It doesn't use the stack"),
  (4623, "untaps at the same time as the active player's permanents"),
  (4631, "only land creatures can attack applies only to the combat phase created by Bumi, Unleashed"),
  (4634, "If another creature you control has -1/-1 counters on it when it dies"),
  (4688, "puts all counters that were on Hei Bai onto the target creature"),
  (4645, "all the creatures not chosen are sacrificed simultaneously"),
  (4646, "total power of creatures each player chose this way is 4 or less"),
  (4647, "If a creature's power is somehow less than 0, it subtracts from the total power"),
  (4655, "If you find one or two cards, your opponent must choose for them to be put into your graveyard"),
  (4671, "copy it creates will be created on the stack on top of the original triggered ability"),
  (4682, "the only legal choice for X is 0"),
  (4683, "You may only cast a spell this way by paying the waterbend cost"),
  (4685, "creature gains a counter in response, you can't remove counters from it instead"),
  (4686, "you choose which counters to remove from the creature"),
  (4693, "It can still gain new abilities after it is enchanted"),
  (4706, "If the card leaves the graveyard before the ability resolves, Koh will not exile the card"),
  (4714, "keep unspent mana as steps and phases end (although it will become red)"),
  (4715, "restrictions or riders will remain associated with that mana when it becomes red"),
  (4727, "If a spell or ability targets multiple things, you can't target it with Redirect Lightning"),
  (4729, "You must change the target if possible"),
  (4734, "you make all choices and decisions that player is allowed to make"),
  (652, "The player you're controlling is still the active player during that turn"),
  (4758, "Even 1 damage dealt to a creature from a source with deathtouch is considered lethal damage"),
  (4759, "enters with its front face up by default"),
  (4762, "card that isn't a double-faced card onto the battlefield transformed"),
  (4763, "Avatar Kyoshi's last ability is a mana ability"),
  (4765, "effect making the land an Island doesn't have a duration"),
  (4770, "exiled simultaneously once all players have chosen permanents"),
  (4187, "mana value of a nonmodal double-faced card is the mana value of its front face"),
  (4787, "does not allow you to play nontoken artifacts as lands"),
  (4788, "counters that change its power"),
  (4795, "won't trigger if you search an opponent's library"),
  (4797, "greatest number possible for X. You don't need to choose any creature types"),
  (4798, "If it's not in your graveyard when the second card is drawn"),
  (4800, "Abandoned Air Temple will still enter tapped"),
  (4801, "Nonbasic lands will lose any other land types and abilities"),
  (4803, "trigger in their first main phase, and they will make all choices")
] == none

end Mtg.Engine.TlaRulingTests.Part4
end

/-! ## Consolidated from `MarOracleTests.lean` -/

section
-- Merged from MarOracleTests.lean
/-!
# Marvel Universe / Source Material Cards (MAR) Oracle rulings table invariants

Every official Gatherer judge ruling for *Source Material Cards* / *Marvel
Universe* (MAR) is recorded in `uniqueOracleRulings`. Full MAR
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for MAR rulings live in `Mtg.Engine.MarOracleTests2`,
`Mtg.Engine.MarOracleTests3`, and `Mtg.Engine.Tests.MarvelUniverse`.
-/

namespace Mtg.Engine.MarRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14365
#guard uniqueMarOracleRulingCount == 314
#guard uniqueMarOracleRulings.all (fun r => (marRuling r.id).id == r.id)
#guard uniqueMarOracleRulings.all (fun r => r.sets.any (· == "mar"))
#guard (uniqueMarOracleRulings.filter (fun r => r.id ≥ 2912)).size == 228

end Mtg.Engine.MarRulingTests.Part1

-- Merged from MarOracleTests2.lean
/-
# Engine behavior for Marvel Universe / Source Material Cards (MAR) judge rulings (part 2)

Live `Game` checks for official Gatherer MAR Oracle rulings covering:
- `Black Panther, Wakandan King` (`2917–2920`): Mine Vibranium moving `+1/+1` counters
  with `Primal Vigor` (life gained equals counters removed, not doubled counters placed),
  creature-land targeted as both land and creature is a no-op, and illegal target aborts.
- `Captain America, First Avenger` (`2921–2922`): unattaching an Equipment as an activation
  cost, dynamic divided damage (≥ 1 per target), and partial illegal targets keeping
  the original division.
- `Comeuppance` (`2933`): preventing combat and noncombat damage from opponents' sources
  and having Comeuppance deal noncombat damage back to the creature or controller.
- `Dauthi Voidwalker` (`2938–2939`): opponent nontoken cards exiled with a void counter,
  opponent tokens still dying normally, and sacrificing to play an exiled card free.
- `Final Act` (`2956–2957`): removing all counters (including poison) from opponents and
  executing chosen modes in printed order.
- `Final Showdown` & `Three Steps Ahead` (`2962`, `2964`, `2967–2968`): Spree additional
  mode costs, printed mode order, non-targeting second mode, unchanged mana value, and
  paying Spree mode costs even when cast without paying mana cost.
- `Lorthos, the Tidemaker` (`2992–2993`): skipping controllers' next untap steps, expiry
  when already untapped, and tracking controller changes.
- `Mechanized Production` (`3000`, `3009`): winning on upkeep with eight same-name
  artifacts regardless of enchanted artifact name, and requiring all eight to be artifacts.
- `Monstrous Rage` (`3017`, `3020`, `3023`): Monster Role token (`+1/+1`, trample),
  same-player Role SBA keeping the newest timestamp, and multiple players' Roles coexisting.
-/

namespace Mtg.Engine.MarRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def marMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2917–2920 — `Black Panther, Wakandan King` -/

/- Rulings 2917, 2918, 2919, & 2920:
1. With `Primal Vigor` on the battlefield, moving 2 `+1/+1` counters from a Forest onto
   `Grizzly Bears` removes 2 counters from the land, puts 4 `+1/+1` counters on the Bear
   (doubled), gains only 2 life (equal to removed counters, 2918), and draws 1 card.
2. Choosing a creature-land with 2 `+1/+1` counters as BOTH target land and target creature
   moves 0 counters, gains 0 life, and draws 0 cards (2920).
3. If the target creature becomes illegal before Mine Vibranium resolves, no counters are
   removed from the land and no life/draw occurs (2917). -/
#guard
  -- 1. Primal Vigor + Mine Vibranium (2918 & 2919)
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withGreenMana (addToLibraryTop marMain mountain ⟨0⟩) ⟨0⟩ 4)
    blackPantherWakandanKing ⟨0⟩ ⟨0⟩) primalVigor ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let land0 := namedPermanent g0 "Forest"
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let bp0 := namedPermanent g0 "Black Panther, Wakandan King"
  let g0 := g0.addCounters land0 .plusOnePlusOne 2
  let life0 := (g0.player ⟨0⟩).life
  let hand0 := (g0.player ⟨0⟩).hand.size
  let g1 := mustApply g0 ⟨0⟩ (.activate bp0.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent land0.id))
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bear0.id))
  let gRes := Idle.settle (mustApply g3 ⟨0⟩ .pay) 40
  let landAfter := namedPermanent gRes "Forest"
  let bearAfter := namedPermanent gRes "Grizzly Bears"
  let primalVigorOk :=
    landAfter.status.counterCount .plusOnePlusOne == 0 &&
    bearAfter.status.counterCount .plusOnePlusOne == 4 &&
    (gRes.player ⟨0⟩).life == life0 + 2 &&
    (gRes.player ⟨0⟩).hand.size == hand0 + 1
  -- 2. Creature-land targeted as both land and creature -> no-op (2920)
  let creatureLand : CardDef :=
    { (creature "Dryad Land" ManaCost.empty #[.dryad] 1 1) with
      types := #[.land, .creature] }
  let gSame0 := addPermanent (addPermanent
    (withGreenMana (addToLibraryTop marMain mountain ⟨0⟩) ⟨0⟩ 4)
    blackPantherWakandanKing ⟨0⟩ ⟨0⟩) creatureLand ⟨0⟩ ⟨0⟩
  let dryad := namedPermanent gSame0 "Dryad Land"
  let bpSame := namedPermanent gSame0 "Black Panther, Wakandan King"
  let gSame0 := gSame0.addCounters dryad .plusOnePlusOne 2
  let lifeSame0 := (gSame0.player ⟨0⟩).life
  let handSame0 := (gSame0.player ⟨0⟩).hand.size
  let gSame1 := mustApply gSame0 ⟨0⟩ (.activate bpSame.id 0)
  let gSame2 := mustApply gSame1 ⟨0⟩ (.target (.permanent dryad.id))
  let gSame3 := mustApply gSame2 ⟨0⟩ (.target (.permanent dryad.id))
  let gSameRes := Idle.settle (mustApply gSame3 ⟨0⟩ .pay) 40
  let sameTargetNoOp :=
    (namedPermanent gSameRes "Dryad Land").status.counterCount .plusOnePlusOne == 2 &&
    (gSameRes.player ⟨0⟩).life == lifeSame0 &&
    (gSameRes.player ⟨0⟩).hand.size == handSame0
  -- 3. Target creature destroyed in response -> land keeps counters (2917)
  let gIll0 := addPermanent (addPermanent (addPermanent
    (withGreenMana (withRedMana (withBlackMana
      (addToHand (addToLibraryTop marMain mountain ⟨0⟩) terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 4)
    blackPantherWakandanKing ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let landI := namedPermanent gIll0 "Forest"
  let bearI := namedPermanent gIll0 "Grizzly Bears"
  let bpI := namedPermanent gIll0 "Black Panther, Wakandan King"
  let gIll0 := gIll0.addCounters landI .plusOnePlusOne 2
  let lifeI0 := (gIll0.player ⟨0⟩).life
  let gIll1 := mustApply gIll0 ⟨0⟩ (.activate bpI.id 0)
  let gIll2 := mustApply gIll1 ⟨0⟩ (.target (.permanent landI.id))
  let gIll3 := mustApply gIll2 ⟨0⟩ (.target (.permanent bearI.id))
  let gIll4 := mustApply gIll3 ⟨0⟩ .pay
  let gIll4 := withRedMana (withBlackMana gIll4 ⟨0⟩ 1) ⟨0⟩ 1
  let term := handCardNamed gIll4 ⟨0⟩ "Terminate"
  let gIll5 := mustApply (proposeTargeted gIll4 ⟨0⟩ term.id (.permanent bearI.id)) ⟨0⟩ .pay
  let gIllRes := Idle.settle gIll5 40
  let illegalAbortsOk :=
    (namedPermanent gIllRes "Forest").status.counterCount .plusOnePlusOne == 2 &&
    (gIllRes.player ⟨0⟩).life == lifeI0
  primalVigorOk && sameTargetNoOp && illegalAbortsOk

/-! ## 2921–2922 — `Captain America, First Avenger` -/

/- Rulings 2921 & 2922:
1. With `Sword of Fire and Ice` (MV 3) attached to `Captain America, First Avenger`,
   activating `Throw . . .` rejects assigning 0 damage to a chosen target (2922),
   accepts dividing 2 to `Grizzly Bears` and 1 to opponent `⟨1⟩`, unattaches the Sword
   as part of paying the cost, and deals 2 damage to the Bear (destroying it) and 1 to `⟨1⟩`.
2. If `Grizzly Bears` is destroyed in response before `Throw . . .` resolves, the original
   division applies: opponent `⟨1⟩` still takes only 1 damage, not 3 (2921). -/
#guard
  let g0 := addPermanent (addPermanent (withRedMana marMain ⟨0⟩ 4)
    captainAmericaFirstAvenger ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let cap := namedPermanent g0 "Captain America, First Avenger"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := addAttachedAura g0 swordOfFireAndIce cap ⟨0⟩ ⟨0⟩
  let oppLife0 := (g0.player ⟨1⟩).life
  -- Reject assigning 0 damage to a target (2922)
  let gAct := mustApply g0 ⟨0⟩ (.activate cap.id 0)
  let zeroRejected := !(gAct.apply ⟨0⟩ (.divideDamage #[(.permanent bear.id, 3), (.player ⟨1⟩, 0)])).isOk
  -- Valid division: 2 to Bear, 1 to opponent
  let gDiv := mustApply gAct ⟨0⟩ (.divideDamage #[(.permanent bear.id, 2), (.player ⟨1⟩, 1)])
  let gPaid := mustApply gDiv ⟨0⟩ .pay
  let gPaid := match gPaid.pending with
    | .resolutionChoice p _ =>
      let sw := namedPermanent gPaid "Sword of Fire and Ice"
      mustApply gPaid p (.choosePermanents #[sw.id])
    | _ => gPaid
  let gRes := Idle.settle gPaid 40
  let swordNow := namedPermanent gRes "Sword of Fire and Ice"
  let throwOk :=
    swordNow.attachedTo.isNone &&
    !onBattlefield gRes "Grizzly Bears" &&
    (gRes.player ⟨1⟩).life == oppLife0 - 1
  -- Ruling 2921: Bear destroyed in response -> opponent still takes only 1 damage
  let gB0 := addPermanent (addPermanent
    (withRedMana (withBlackMana (addToHand marMain terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 6)
    captainAmericaFirstAvenger ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let capB := namedPermanent gB0 "Captain America, First Avenger"
  let bearB := namedPermanent gB0 "Grizzly Bears"
  let gB0 := addAttachedAura gB0 swordOfFireAndIce capB ⟨0⟩ ⟨0⟩
  let oppLifeB0 := (gB0.player ⟨1⟩).life
  let gB1 := mustApply (mustApply gB0 ⟨0⟩ (.activate capB.id 0)) ⟨0⟩
    (.divideDamage #[(.permanent bearB.id, 2), (.player ⟨1⟩, 1)])
  let gB2 := mustApply gB1 ⟨0⟩ .pay
  let gB2 := match gB2.pending with
    | .resolutionChoice p _ =>
      let sw := namedPermanent gB2 "Sword of Fire and Ice"
      mustApply gB2 p (.choosePermanents #[sw.id])
    | _ => gB2
  let termB := handCardNamed gB2 ⟨0⟩ "Terminate"
  let gB3 := mustApply (proposeTargeted gB2 ⟨0⟩ termB.id (.permanent bearB.id)) ⟨0⟩ .pay
  let gBRes := Idle.settle gB3 40
  let partialIllegalOk :=
    !onBattlefield gBRes "Grizzly Bears" &&
    (gBRes.player ⟨1⟩).life == oppLifeB0 - 1
  -- CR 601.2b / Ruling 2922: With both MV 3 and MV 1 Equipment attached, choosing the MV 1
  -- Equipment locks the division total to 1 (rejecting 3) and unattaches ONLY the MV 1 Equipment.
  let shortBlade : CardDef := equipment "Short Blade" (ManaCost.ofGeneric 1) "" (ManaCost.ofGeneric 1)
  let gM0 := addPermanent (withRedMana marMain ⟨0⟩ 4) captainAmericaFirstAvenger ⟨0⟩ ⟨0⟩
  let capM := namedPermanent gM0 "Captain America, First Avenger"
  let gM0 := addAttachedAura (addAttachedAura gM0 swordOfFireAndIce capM ⟨0⟩ ⟨0⟩) shortBlade capM ⟨0⟩ ⟨0⟩
  let blade := namedPermanent gM0 "Short Blade"
  let oppLifeM0 := (gM0.player ⟨1⟩).life
  let gM1 := mustApply gM0 ⟨0⟩ (.activate capM.id 0)
  let gM2 := mustApply gM1 ⟨0⟩ (.choosePermanents #[blade.id])
  let threeRejectedForMv1 := !(gM2.apply ⟨0⟩ (.divideDamage #[(.player ⟨1⟩, 3)])).isOk
  let gM3 := mustApply gM2 ⟨0⟩ (.divideDamage #[(.player ⟨1⟩, 1)])
  let gMRes := Idle.settle (mustApply gM3 ⟨0⟩ .pay) 40
  let multiEquipOk :=
    threeRejectedForMv1 &&
    (namedPermanent gMRes "Short Blade").attachedTo.isNone &&
    (namedPermanent gMRes "Sword of Fire and Ice").attachedTo == some capM.id &&
    (gMRes.player ⟨1⟩).life == oppLifeM0 - 1
  zeroRejected && throwOk && partialIllegalOk && multiEquipOk

/-! ## 2933 — `Comeuppance` -/

/- Ruling 2933:
1. Noncreature source (`Lightning Bolt` cast by opponent `⟨1⟩` at `⟨0⟩`): damage to `⟨0⟩`
   is prevented and `Comeuppance` deals 3 damage to opponent `⟨1⟩`.
2. Creature source (`Rumbling Baloth` 4/4 attacking `⟨0⟩`): combat damage to `⟨0⟩` is
   prevented and `Comeuppance` deals 4 noncombat damage back to `Rumbling Baloth` (destroying it). -/
#guard
  -- 1. Noncreature spell damage prevented and reflected to spell's controller
  let g0 := withWhiteMana (addToHand marMain comeuppance ⟨0⟩) ⟨0⟩ 4
  let com := handCardNamed g0 ⟨0⟩ "Comeuppance"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast com.id)) ⟨0⟩ .pay) 30
  let g1 := withRedMana (addToHand g1 lightningBolt ⟨1⟩) ⟨1⟩ 1
  let g1 := mustApply g1 ⟨0⟩ .pass
  let bolt := handCardNamed g1 ⟨1⟩ "Lightning Bolt"
  let myLife0 := (g1.player ⟨0⟩).life
  let oppLife0 := (g1.player ⟨1⟩).life
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨1⟩ bolt.id (.player ⟨0⟩)) ⟨1⟩ .pay) 30
  let noncreatureOk :=
    (g2.player ⟨0⟩).life == myLife0 &&
    (g2.player ⟨1⟩).life == oppLife0 - 3
  -- 2. Attacking creature combat damage prevented and dealt back to that creature
  let gC0 := addPermanent marMain rumblingBaloth ⟨1⟩ ⟨1⟩
  let gOppTurn := skipTo gC0 .beginningOfCombat 120
  let gOppTurn :=
    if gOppTurn.activePlayer == ⟨0⟩ then skipTo (passBoth gOppTurn) .beginningOfCombat 120
    else gOppTurn
  let gC1 := withWhiteMana (addToHand gOppTurn comeuppance ⟨0⟩) ⟨0⟩ 4
  let gC1 := mustApply gC1 ⟨1⟩ .pass
  let comC := handCardNamed gC1 ⟨0⟩ "Comeuppance"
  let gC2 := Idle.settle (mustApply (mustApply gC1 ⟨0⟩ (.cast comC.id)) ⟨0⟩ .pay) 30
  let gC3 := passBoth gC2
  let baloth := namedPermanent gC3 "Rumbling Baloth"
  let myLifeC0 := (gC3.player ⟨0⟩).life
  let gC4 := mustApply gC3 ⟨1⟩ (.declareAttackers #[baloth.id])
  let gC5 := passBoth gC4
  let gC6 := mustApply gC5 ⟨0⟩ (.declareBlockers #[])
  let gCRes := Idle.settle (passBoth gC6) 40
  let creatureCombatOk :=
    (gCRes.player ⟨0⟩).life == myLifeC0 &&
    !onBattlefield gCRes "Rumbling Baloth"
  -- 3. CR 104.4b: Two Comeuppances reflecting noncreature damage back and forth end in a draw
  let gD0 := withWhiteMana (addToHand marMain comeuppance ⟨0⟩) ⟨0⟩ 4
  let com0 := handCardNamed gD0 ⟨0⟩ "Comeuppance"
  let gD1 := Idle.settle (mustApply (mustApply gD0 ⟨0⟩ (.cast com0.id)) ⟨0⟩ .pay) 30
  let gD1 := withWhiteMana (withRedMana (addToHand (addToHand gD1 comeuppance ⟨1⟩) lightningBolt ⟨1⟩) ⟨1⟩ 1) ⟨1⟩ 4
  let gD1 := mustApply gD1 ⟨0⟩ .pass
  let com1 := handCardNamed gD1 ⟨1⟩ "Comeuppance"
  let gD2 := Idle.settle (mustApply (mustApply gD1 ⟨1⟩ (.cast com1.id)) ⟨1⟩ .pay) 30
  let gD2 := mustApply gD2 ⟨0⟩ .pass
  let boltD := handCardNamed gD2 ⟨1⟩ "Lightning Bolt"
  let gDRes := Idle.settle (mustApply (proposeTargeted gD2 ⟨1⟩ boltD.id (.player ⟨0⟩)) ⟨1⟩ .pay) 40
  let twoComeuppanceDrawOk := gDRes.over && gDRes.result == some .draw
  noncreatureOk && creatureCombatOk && twoComeuppanceDrawOk

/-! ## 2938–2939 — `Dauthi Voidwalker` -/

/- Rulings 2938 & 2939:
1. Destroying opponent's nontoken `Grizzly Bears` while `⟨0⟩` controls `Dauthi Voidwalker`
   exiles it with a void counter instead of putting it into `⟨1⟩`'s graveyard (2939).
2. Destroying opponent's creature token still puts it into `⟨1⟩`'s graveyard (tokens die, 2938)
   and does NOT exile it with a void counter.
3. Activating `Dauthi Voidwalker`'s sacrifice ability lets `⟨0⟩` cast the exiled
   `Grizzly Bears` this turn without paying its mana cost. -/
#guard
  let g0 := addPermanent (addPermanent
    (withBlackMana (withRedMana (addToHand (addToHand marMain terminate ⟨0⟩) terminate ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 4)
    dauthiVoidwalker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  -- Create a 1/1 token for opponent
  let tokDef : CardDef := creature "Goblin" ManaCost.empty #[.goblin] 1 1
  let (g0, _) := g0.createToken ⟨1⟩ tokDef
  let bear := namedPermanent g0 "Grizzly Bears"
  let tok := namedPermanent g0 "Goblin"
  -- Destroy nontoken Bear -> exiled with void counter (2939)
  let t1 := handCardNamed g0 ⟨0⟩ "Terminate"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ t1.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let exBears := exiledCopies g1 "Grizzly Bears"
  let nontokenExiledWithVoid :=
    exBears.size == 1 &&
    exBears[0]!.status.counterCount .void == 1 &&
    (g1.player ⟨1⟩).graveyard.isEmpty
  -- Destroy opponent's token -> dies normally, NOT exiled with void counter (2938)
  let t2 := handCardNamed g1 ⟨0⟩ "Terminate"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ t2.id (.permanent tok.id)) ⟨0⟩ .pay) 30
  let tokenNotExiled := (exiledCopies g2 "Goblin").isEmpty && !onBattlefield g2 "Goblin"
  -- Activate Dauthi Voidwalker ({T}, Sacrifice) -> cast exiled Grizzly Bears for free!
  let dv := namedPermanent g2 "Dauthi Voidwalker"
  let g3 := mustApply g2 ⟨0⟩ (.activate dv.id 0)
  let g3 := Idle.settle g3 30
  let g3 := match g3.pending with
    | .resolutionChoice p _ => mustApply g3 p (.choosePermanents #[exBears[0]!.id])
    | _ => g3
  let g3 := Idle.settle g3 30
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.cast exBears[0]!.id)) 30
  let castExiledFreeOk :=
    onBattlefield g4 "Grizzly Bears" &&
    (namedPermanent g4 "Grizzly Bears").controller == some ⟨0⟩
  nontokenExiledWithVoid && tokenNotExiled && castExiledFreeOk

/-! ## 2956–2957 — `Final Act` -/

/- Rulings 2956 & 2957:
Casting `Final Act` with modes 0 (destroy all creatures), 3 (exile all graveyards), and
4 (each opponent loses all counters) destroys creatures first, then exiles all graveyards
(exiling the just-destroyed creature!), and removes all poison counters from opponent `⟨1⟩`. -/
#guard
  let g0 := addPermanent (withBlackMana (addToHand marMain finalAct ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := g0.record (GameEvent.poisoned g0.turnNumber ⟨1⟩ 4 (cause := .oneShotEffect none none none))
  let fa := handCardNamed g0 ⟨0⟩ "Final Act"
  let g1 := mustApply g0 ⟨0⟩ (.cast fa.id)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 3)) ⟨0⟩ (.chooseMode 4)
  let g2 := if g2.pending == .chooseMode ⟨0⟩ then mustApply g2 ⟨0⟩ .decline else g2
  let gRes := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  !onBattlefield gRes "Grizzly Bears" &&
    (exiledCopies gRes "Grizzly Bears").size == 1 &&
    (gRes.player ⟨1⟩).graveyard.isEmpty &&
    (gRes.player ⟨1⟩).poison == 0

/-! ## 2962, 2964, 2967–2968 — `Final Showdown` & `Three Steps Ahead` (Spree) -/

/- Rulings 2964, 2967, & 2968:
1. `Final Showdown` has MV 1 and `Three Steps Ahead` has MV 1 (2967).
2. Casting `Final Showdown` choosing all three modes (`+{1}`, `+{1}`, `+{3}{W}{W}` plus base `{W}` = 8 mana):
   - Mode 0 strips all abilities from all creatures (including an opponent's indestructible creature).
   - Mode 1 does NOT target (chosen on resolution, 2968) and grants indestructible to your creature
     AFTER mode 0 (printed order, 2964).
   - Mode 2 destroys all creatures: opponent's creature dies while your chosen creature survives!
3. Casting `Three Steps Ahead` without paying its mana cost (via `exilePlayPermission` free cast)
   still requires paying the chosen Spree mode cost (`{2}` for mode 2: draw 2, discard 1, 2962). -/
#guard
  let mvOk := finalShowdown.manaValue == 1 && threeStepsAhead.manaValue == 1
  let indesBear : CardDef :=
    { grizzlyBears with name := "Indestructible Bear", keywords := #[Keyword.indestructible] }
  let g0 := addPermanent (addPermanent (withWhiteMana (addToHand marMain finalShowdown ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩ ⟨0⟩) indesBear ⟨1⟩ ⟨1⟩
  let fs := handCardNamed g0 ⟨0⟩ "Final Showdown"
  let myBear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.cast fs.id)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.chooseMode 2)
  let g2 := if g2.pending == .chooseMode ⟨0⟩ then mustApply g2 ⟨0⟩ .decline else g2
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := passBoth g3
  let g5 := match g4.pending with
    | .resolutionChoice p _ => mustApply g4 p (.choosePermanents #[myBear.id])
    | _ => g4
  let gRes := Idle.settle g5 40
  let spreeOrderOk :=
    onBattlefield gRes "Grizzly Bears" &&
    !onBattlefield gRes "Indestructible Bear" &&
    (gRes.player ⟨0⟩).manaPool.total == 0
  -- Ruling 2962: Free cast of Three Steps Ahead (via Dauthi Voidwalker) still charges Spree mode cost ({2})
  let gFree0 := addPermanent (addToLibraryTop (addToLibraryTop (addToLibraryTop marMain mountain ⟨0⟩)
    mountain ⟨0⟩) mountain ⟨0⟩) dauthiVoidwalker ⟨0⟩ ⟨0⟩
  let (gFree0, tsaObj) := gFree0.allocObject threeStepsAhead ⟨1⟩ .exile none
  let gFree0 := gFree0.addCounters tsaObj .void 1
  let dvF := namedPermanent gFree0 "Dauthi Voidwalker"
  let gFree1 := Idle.settle (mustApply gFree0 ⟨0⟩ (.activate dvF.id 0)) 30
  let gFree1 := match gFree1.pending with
    | .resolutionChoice p _ => mustApply gFree1 p (.choosePermanents #[tsaObj.id])
    | _ => gFree1
  let gFree1 := Idle.settle gFree1 30
  let gFreeNoMana := mustApply (mustApply gFree1 ⟨0⟩ (.cast tsaObj.id)) ⟨0⟩ (.chooseMode 2)
  let gFreeNoMana := if gFreeNoMana.pending == .chooseMode ⟨0⟩ then mustApply gFreeNoMana ⟨0⟩ .decline else gFreeNoMana
  let gFreeReversed := mustApply gFreeNoMana ⟨0⟩ .pay
  let reversedWithoutSpreeCost := gFreeReversed.stack.isEmpty && (exiledCopies gFreeReversed "Three Steps Ahead").size == 1
  let gFreeWith2 := withBlueMana gFreeNoMana ⟨0⟩ 2
  let gFreePaid := mustApply gFreeWith2 ⟨0⟩ .pay
  let freeCastSpreeOk := reversedWithoutSpreeCost && !gFreePaid.stack.isEmpty && (gFreePaid.player ⟨0⟩).manaPool.total == 0
  mvOk && spreeOrderOk && freeCastSpreeOk

/-! ## 2992–2993 — `Lorthos, the Tidemaker` -/

/- Rulings 2992 & 2993:
1. When `Lorthos, the Tidemaker` attacks and you pay `{8}` targeting opponent's creature,
   it taps and does NOT untap during opponent's next untap step, then untaps on the turn after.
2. If the affected creature is already untapped when its controller's untap step arrives,
   the "doesn't untap" effect expires and does not linger to a later turn (2992).
3. If the affected creature changes controllers before its old controller's untap step,
   it instead skips its NEW controller's next untap step (2993). -/
#guard
  -- 1. Skips opponent's next untap step
  let g0 := addPermanent (addPermanent marMain
    lorthosTheTidemaker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let lorth := namedPermanent g0 "Lorthos, the Tidemaker"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (skipTo g0 .beginningOfCombat 40)
  let g1 := withBlueMana g1 ⟨0⟩ 8
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[lorth.id])
  let g3 := match g2.pending with
    | .chooseTargets p => mustApply g2 p (.targets #[.permanent bear.id])
    | _ => g2
  let g4 := passBoth g3
  let g5 := match g4.pending with
    | .resolutionChoice p _ => mustApply g4 p .accept
    | _ => g4
  let g5 := match g5.pending with
    | .activateManaAbilities p => mustApply g5 p .pay
    | _ => g5
  let g5 := match g5.pending with
    | .chooseTargets p => mustApply g5 p (.targets #[.permanent bear.id])
    | _ => g5
  let g6 := Idle.settle g5 40
  let tappedAfterTrigger := (namedPermanent g6 "Grizzly Bears").status.tapped
  -- Advance to opponent's precombat main -> Bear is STILL tapped!
  let gOppMain := skipTo g6 .precombatMain 120
  let gOppMain :=
    if gOppMain.activePlayer == ⟨0⟩ then skipTo (passBoth gOppMain) .precombatMain 120
    else gOppMain
  let stayedTappedOnOppTurn := (namedPermanent gOppMain "Grizzly Bears").status.tapped
  -- Advance to opponent's NEXT turn -> Bear now untaps!
  let gMyNext := skipTo (passBoth gOppMain) .precombatMain 120
  let gMyNext :=
    if gMyNext.activePlayer == ⟨1⟩ then skipTo (passBoth gMyNext) .precombatMain 120
    else gMyNext
  let gOppNext := skipTo (passBoth gMyNext) .precombatMain 120
  let gOppNext :=
    if gOppNext.activePlayer == ⟨0⟩ then skipTo (passBoth gOppNext) .precombatMain 120
    else gOppNext
  let untappedTurnAfter := !(namedPermanent gOppNext "Grizzly Bears").status.tapped
  -- 2. Ruling 2992: if untapped before opponent's untap step, effect expires
  let bear6 := namedPermanent g6 "Grizzly Bears"
  let gUntapEarly := g6.untapPermanent bear6
  let gOppMain2 := skipTo gUntapEarly .precombatMain 120
  let gOppMain2 :=
    if gOppMain2.activePlayer == ⟨0⟩ then skipTo (passBoth gOppMain2) .precombatMain 120
    else gOppMain2
  let bearOpp2 := namedPermanent gOppMain2 "Grizzly Bears"
  let gTapLater := gOppMain2.becomeTapped bearOpp2
  let gMyNext2 := skipTo (passBoth gTapLater) .precombatMain 120
  let gMyNext2 :=
    if gMyNext2.activePlayer == ⟨1⟩ then skipTo (passBoth gMyNext2) .precombatMain 120
    else gMyNext2
  let gOppNext2 := skipTo (passBoth gMyNext2) .precombatMain 120
  let gOppNext2 :=
    if gOppNext2.activePlayer == ⟨0⟩ then skipTo (passBoth gOppNext2) .precombatMain 120
    else gOppNext2
  let expiredWhenUntapped := !(namedPermanent gOppNext2 "Grizzly Bears").status.tapped
  tappedAfterTrigger && stayedTappedOnOppTurn && untappedTurnAfter && expiredWhenUntapped

/-! ## 3000, 3009 — `Mechanized Production` -/

/- Rulings 3000 & 3009:
1. Enchanting `Horn of Greed` while controlling eight `Treasure` artifact tokens wins the
   game when `Mechanized Production`'s upkeep trigger resolves, even though the enchanted
   artifact is not a Treasure (3009).
2. Controlling seven `Treasure` artifact tokens plus one nonartifact permanent named
   `Treasure` does NOT win the game (3000). -/
#guard
  let treasureDef : CardDef := artifact "Treasure" ManaCost.empty "" (subtypes := #[.treasure])
  let nonArtifactTreasure : CardDef := creature "Treasure" ManaCost.empty #[] 1 1
  -- Case 1: 8 Treasure artifacts + Mechanized Production on Horn of Greed -> win! (3009)
  let gWin0 := addPermanent marMain hornOfGreed ⟨0⟩ ⟨0⟩
  let horn := namedPermanent gWin0 "Horn of Greed"
  let gWin0 := addAttachedAura gWin0 mechanizedProduction horn ⟨0⟩ ⟨0⟩
  let gWin0 := (List.range 8).foldl (fun acc _ => (acc.createToken ⟨0⟩ treasureDef).1) gWin0
  let gWinUp := skipTo (passBoth gWin0) .upkeep 120
  let gWinUp := if gWinUp.activePlayer == ⟨1⟩ then skipTo (passBoth gWinUp) .upkeep 120 else gWinUp
  let gWinRes := Idle.settle gWinUp 40
  let winsWith8OtherArtifacts := gWinRes.over && !(gWinRes.player ⟨0⟩).lost
  -- Case 2: 7 Treasure artifacts + 1 nonartifact creature named "Treasure" -> no win! (3000)
  let gNoWin0 := addPermanent (addPermanent marMain hornOfGreed ⟨0⟩ ⟨0⟩) nonArtifactTreasure ⟨0⟩ ⟨0⟩
  let horn2 := namedPermanent gNoWin0 "Horn of Greed"
  let gNoWin0 := addAttachedAura gNoWin0 mechanizedProduction horn2 ⟨0⟩ ⟨0⟩
  let gNoWin0 := (List.range 7).foldl (fun acc _ => (acc.createToken ⟨0⟩ treasureDef).1) gNoWin0
  let gNoWinUp := skipTo (passBoth gNoWin0) .upkeep 120
  let gNoWinUp := if gNoWinUp.activePlayer == ⟨1⟩ then skipTo (passBoth gNoWinUp) .upkeep 120 else gNoWinUp
  let gNoWinRes := Idle.settle gNoWinUp 40
  let needsAll8Artifacts := !gNoWinRes.over
  winsWith8OtherArtifacts && needsAll8Artifacts

/-! ## 3017, 3020, 3023 — `Monstrous Rage` (Monster Role token & Role SBA) -/

/- Rulings 3017, 3020, & 3023:
1. Casting `Monstrous Rage` on `Grizzly Bears` gives `+2/+0` until EOT plus a colorless
   Monster Role Aura token (`+1/+1` and trample): Bear becomes 5/3 with trample (3023).
2. Casting a second `Monstrous Rage` from the SAME player `⟨0⟩` creates a second Monster Role;
   the Role SBA (CR 704.5z) puts the older Role into its owner's graveyard, leaving only ONE
   Role attached to Bear (Bear becomes 7/3 this turn, not 8/4, 3020).
3. Opponent `⟨1⟩` casting `Monstrous Rage` on the same Bear creates a Monster Role controlled
   by `⟨1⟩`; BOTH Roles remain attached because they have different controllers (3017). -/
#guard
  let g0 := addPermanent
    (withRedMana (addToHand (addToHand marMain monstrousRage ⟨0⟩) monstrousRage ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let mr1 := handCardNamed g0 ⟨0⟩ "Monstrous Rage"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ mr1.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let roles1 := g1.battlefield.filter (fun o => o.attachedTo == some bear.id && g1.hasSubtype o .role)
  let bear1 := namedPermanent g1 "Grizzly Bears"
  let firstRoleOk :=
    roles1.size == 1 &&
    (g1.colors roles1[0]!).isColorless &&
    g1.hasType roles1[0]! .enchantment &&
    g1.hasSubtype roles1[0]! .aura &&
    g1.power bear1 == 5 && g1.toughness bear1 == 3 &&
    (g1.currentKeywords bear1).any (· == Keyword.trample)
  -- Second Monstrous Rage by same player ⟨0⟩ -> Role SBA removes older Role (3020)
  let mr2 := handCardNamed g1 ⟨0⟩ "Monstrous Rage"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ mr2.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let roles2 := g2.battlefield.filter (fun o => o.attachedTo == some bear.id && g2.hasSubtype o .role)
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let samePlayerSbaOk :=
    roles2.size == 1 &&
    roles2[0]!.id != roles1[0]!.id &&
    g2.power bear2 == 7 && g2.toughness bear2 == 3
  -- Opponent ⟨1⟩ casts Monstrous Rage on the same Bear -> both Roles coexist (3017)
  let g2Opp := withRedMana (addToHand g2 monstrousRage ⟨1⟩) ⟨1⟩ 2
  let g2Opp := mustApply g2Opp ⟨0⟩ .pass
  let mr3 := handCardNamed g2Opp ⟨1⟩ "Monstrous Rage"
  let g3 := Idle.settle (mustApply (proposeTargeted g2Opp ⟨1⟩ mr3.id (.permanent bear.id)) ⟨1⟩ .pay) 30
  let roles3 := g3.battlefield.filter (fun o => o.attachedTo == some bear.id && g3.hasSubtype o .role)
  let bear3 := namedPermanent g3 "Grizzly Bears"
  let diffPlayerCoexistOk :=
    roles3.size == 2 &&
    g3.power bear3 == 10 && g3.toughness bear3 == 4
  firstRoleOk && samePlayerSbaOk && diffPlayerCoexistOk

end Mtg.Engine.MarRulingTests.Part2

-- Merged from MarOracleTests3.lean
/-
# Engine behavior for Marvel Universe / Source Material Cards (MAR) judge rulings (part 3)

Live `Game` checks for official Gatherer MAR Oracle rulings covering:
- `Mystic Confluence` (`3027–3028`): repeatable mode selection (`allowRepeat`), printed
  mode order, and full fizzle when all chosen targets become illegal.
- `Nine Lives` (`3041`, `3043–3045`): damage prevention + incarnation counters,
  unpreventable damage still adding counters, CR 603.8 state trigger deduplication on stack
  and re-triggering if removed, and losing the game when it leaves the battlefield.
- `Opposition Agent` (`3049`, `3051`, `3053`): controlling opponent during library search,
  exiling found cards instead of putting them in hand, and casting them with off-color mana.
- `Primal Vigor` (`3059–3060`): symmetric doubling for ALL players' tokens and `+1/+1`
  counters, including creatures entering with counters.
- `Ravenous Tyrannosaurus` (`3062–3064`): Devour 3 and excess damage dealt to target
  creature's controller ignoring indestructible.
- `Reanimate` (`3068–3069`): losing life equal to the graveyard card's mana value even
  when a Clone copies a higher-MV permanent on the battlefield.
- `Savage Beating` (`3085`): combat-only timing, Entwine choosing both modes, and
  creating an additional combat phase directly after the current combat phase.
- `Saw in Half` (`3091–3093`): LKI power/toughness halved rounded up, and zero tokens
  created when target is indestructible or exiled by `Rest in Peace`.
- `Skithiryx, the Blight Dragon` (`3096–3097`, `3099–3100`, `3102`): Infect `-1 / -1`
  counters on creatures, poison counters on players, 10-poison SBA loss, and Regenerate.
- `Sundering Growth` (`3108`, `3111`): destroy artifact/enchantment + non-targeting
  populate, and no populate if target becomes illegal.
- `Unnatural Growth` (`3134–3135`): beginning-of-combat P/T doubling stacking with
  multiple copies.
- `Winds of Change` (`3137`): each player shuffles hand into library and draws that many.
- `Wolverine, Best There Is` (`3138–3139`): damage doubling, Regenerate, and end-step
  `+1/+1` counter when Wolverine dealt damage to another creature.
-/

namespace Mtg.Engine.MarRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def marMain3 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 3027–3028 — `Mystic Confluence` (repeatable modes) -/

/- Rulings 3027 & 3028:
1. Choosing mode 2 ("Draw a card") three times draws 3 cards.
2. Choosing mode 1 (return target creature) + mode 2 + mode 2: if target creature is
   destroyed in response, `Mystic Confluence` fizzles and draws 0 cards (3027). -/
#guard
  -- 1. Mode 2 chosen three times -> draw 3 cards
  let g0 := (List.range 5).foldl (fun acc _ => addToLibraryTop acc mountain ⟨0⟩)
    (withBlueMana (addToHand marMain3 mysticConfluence ⟨0⟩) ⟨0⟩ 5)
  let mc := handCardNamed g0 ⟨0⟩ "Mystic Confluence"
  let g1 := mustApply g0 ⟨0⟩ (.cast mc.id)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.chooseMode 2)) ⟨0⟩ (.chooseMode 2)) ⟨0⟩ (.chooseMode 2)
  let gRes := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let drawThreeOk := (gRes.player ⟨0⟩).hand.size == 3
  -- 2. Mode 1 + mode 2 + mode 2 fizzles when target creature is destroyed in response (3027)
  let gF0 := addPermanent (List.range 5 |>.foldl (fun acc _ => addToLibraryTop acc mountain ⟨0⟩)
    (withBlueMana (withBlackMana (withRedMana
      (addToHand (addToHand marMain3 mysticConfluence ⟨0⟩) terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 5))
    grizzlyBears ⟨1⟩ ⟨1⟩
  let mcF := handCardNamed gF0 ⟨0⟩ "Mystic Confluence"
  let bearF := namedPermanent gF0 "Grizzly Bears"
  let gF1 := mustApply (mustApply (mustApply (mustApply gF0 ⟨0⟩ (.cast mcF.id))
    ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.chooseMode 2)) ⟨0⟩ (.chooseMode 2)
  let gF2 := mustApply (mustApply gF1 ⟨0⟩ (.target (.permanent bearF.id))) ⟨0⟩ .pay
  let termF := handCardNamed gF2 ⟨0⟩ "Terminate"
  let gF3 := mustApply (proposeTargeted gF2 ⟨0⟩ termF.id (.permanent bearF.id)) ⟨0⟩ .pay
  let gFRes := Idle.settle gF3 40
  let fizzleDrawsZero := (gFRes.player ⟨0⟩).hand.isEmpty
  drawThreeOk && fizzleDrawsZero

/-! ## 3041, 3044–3045 — `Nine Lives` (state trigger & unpreventable damage) -/

/- Rulings 3041, 3044, & 3045:
1. Damage dealt to you by `Lightning Bolt` is prevented and puts 1 incarnation counter on
   `Nine Lives`.
2. Unpreventable damage (`cantBePrevented := true`) still deals damage AND still puts an
   incarnation counter on `Nine Lives` (3041).
3. Reaching 9 incarnation counters queues the state trigger once; adding a 10th counter
   while that trigger is on the stack does NOT queue a second trigger (3044).
4. Resolving the exile trigger causes `Nine Lives` to leave the battlefield and you lose
   the game (3045). -/
#guard
  let g0 := addPermanent (withRedMana (addToHand marMain3 lightningBolt ⟨1⟩) ⟨1⟩ 3)
    nineLives ⟨0⟩ ⟨0⟩
  let g0 := mustApply g0 ⟨0⟩ .pass
  let life0 := (g0.player ⟨0⟩).life
  let bolt := handCardNamed g0 ⟨1⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨1⟩ bolt.id (.player ⟨0⟩)) ⟨1⟩ .pay) 40
  let nl1 := namedPermanent g1 "Nine Lives"
  let preventedAndCounted :=
    (g1.player ⟨0⟩).life == life0 &&
    nl1.status.counterCount .incarnation == 1
  -- Unpreventable damage still adds an incarnation counter (3041)
  let gUnp := g1.dealDamageToPlayer ⟨0⟩ 2 (preventable := false) (source := some nl1)
  let nlUnp := namedPermanent gUnp "Nine Lives"
  let unpreventableStillCounts :=
    (gUnp.player ⟨0⟩).life == life0 - 2 &&
    nlUnp.status.counterCount .incarnation == 2
  -- Put 7 more incarnation counters (total 9) -> state trigger queues once!
  let g9 := (gUnp.addCounters nlUnp .incarnation 7).receivePriority ⟨0⟩
  let stackAfter9 := g9.stack.size
  -- Put 10th incarnation counter while trigger is still on stack -> NO second trigger (3044)
  let nl9 := namedPermanent g9 "Nine Lives"
  let g10 := (g9.addCounters nl9 .incarnation 1).receivePriority ⟨0⟩
  let noDuplicateOnStack := stackAfter9 == 1 && g10.stack.size == 1
  -- Let exile trigger and leaves-battlefield trigger resolve -> player ⟨0⟩ loses (3045)
  let gEnd := Idle.settle g10 40
  let lostOnLeave := gEnd.over && (gEnd.player ⟨0⟩).lost
  preventedAndCounted && unpreventableStillCounts && noDuplicateOnStack && lostOnLeave

/-! ## 3051, 3053 — `Opposition Agent` -/

/- Rulings 3051 & 3053:
While `⟨0⟩` controls `Opposition Agent`, opponent `⟨1⟩` casts `Steelshaper's Gift` (search
for an Equipment card). `⟨0⟩` makes the search choice (3053), finds `Sword of Fire and Ice`
in `⟨1⟩`'s library, exiles it instead of putting it in `⟨1⟩`'s hand (3051), and `⟨0⟩` can
cast `Sword of Fire and Ice` from exile spending any color of mana. -/
#guard
  let g0 := addPermanent (addToHand marMain3 steelshapersGift ⟨1⟩)
    oppositionAgent ⟨0⟩ ⟨0⟩
  -- Move to opponent ⟨1⟩'s main phase so they can cast sorcery Steelshaper's Gift
  let gOpp := skipTo g0 .precombatMain 120
  let gOpp :=
    if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .precombatMain 120
    else gOpp
  let gOpp := addToLibraryTop (withWhiteMana gOpp ⟨1⟩ 2) swordOfFireAndIce ⟨1⟩
  let gift := handCardNamed gOpp ⟨1⟩ "Steelshaper's Gift"
  let gCast := passBoth (mustApply (mustApply gOpp ⟨1⟩ (.cast gift.id)) ⟨1⟩ .pay)
  -- Player ⟨0⟩ (controller of Opposition Agent) must answer the search prompt! (3053)
  let agentControlsSearch :=
    match gCast.pending with
    | .resolutionChoice p _ => p == ⟨0⟩
    | _ => false
  let swInLib := (gCast.objects.find? (fun o => o.name == "Sword of Fire and Ice" && o.zone == .library ⟨1⟩)).get!
  let gPicked := Idle.settle (mustApply gCast ⟨0⟩ (.choosePermanents #[swInLib.id])) 40
  let exiledSw := exiledCopies gPicked "Sword of Fire and Ice"
  let oppHandHasSword := (gPicked.handObjects ⟨1⟩).any (·.name == "Sword of Fire and Ice")
  let exiledNotInHand := exiledSw.size == 1 && !oppHandHasSword
  -- Move back to ⟨0⟩'s main phase and cast Sword of Fire and Ice from exile using red mana
  let gMyMain := skipTo gPicked .precombatMain 120
  let gMyMain :=
    if gMyMain.activePlayer == ⟨1⟩ then skipTo (passBoth gMyMain) .precombatMain 120
    else gMyMain
  let gMyMain := withRedMana gMyMain ⟨0⟩ 3
  let gCastSw := Idle.settle (mustApply (mustApply gMyMain ⟨0⟩ (.cast exiledSw[0]!.id)) ⟨0⟩ .pay) 40
  let agentCanCastExiled :=
    onBattlefield gCastSw "Sword of Fire and Ice" &&
    (namedPermanent gCastSw "Sword of Fire and Ice").controller == some ⟨0⟩
  let lastSearch (g : Game) : Option (PlayerId × PlayerId × Array ObjectId) :=
    g.events.findSomeRev? fun e =>
      match e.change with
      | .rules (.player (.searched searcher libOwner found)) => some (searcher, libOwner, found)
      | _ => none
  -- Both finding and declining under Opposition Agent record `⟨1⟩` (the searching opponent)
  -- as the searcher, not `⟨0⟩` (the controller making choices for them) (CR 701.23 / ruling 3053).
  let foundEventOk := lastSearch gPicked == some (⟨1⟩, ⟨1⟩, #[swInLib.id])
  let gDeclined := Idle.settle (mustApply gCast ⟨0⟩ .decline) 40
  let declineEventOk := lastSearch gDeclined == some (⟨1⟩, ⟨1⟩, #[])
  -- Searching another player's library (e.g. Thada Adel) records `(searcher, libOwner)`
  -- on both finding and declining, and Opposition Agent does not override another player's library.
  let gOtherLib := addToLibraryTop g0 swordOfFireAndIce ⟨0⟩
  let swInP0Lib := (gOtherLib.objects.find? (fun o => o.name == "Sword of Fire and Ice" && o.zone == .library ⟨0⟩)).get!
  let gCrossStart := gOtherLib.beginLibrarySearchObj ⟨1⟩ (fun o => o.printed.isArtifact) "an artifact card"
    .hand (libraryOwner? := some ⟨0⟩)
  let crossSearcherKeepsChoice :=
    match gCrossStart.pending with
    | .resolutionChoice p _ => p == ⟨1⟩
    | _ => false
  let gCrossFound := Idle.settle (mustApply gCrossStart ⟨1⟩ (.choosePermanents #[swInP0Lib.id])) 40
  let gCrossDecline := Idle.settle (mustApply gCrossStart ⟨1⟩ .decline) 40
  let crossEventsOk :=
    lastSearch gCrossFound == some (⟨1⟩, ⟨0⟩, #[swInP0Lib.id]) &&
    lastSearch gCrossDecline == some (⟨1⟩, ⟨0⟩, #[])
  -- Direct 3-role separation (`chooser := ⟨0⟩`, `searcher? := some ⟨1⟩`, `libraryOwner? := some ⟨0⟩`)
  -- records `(⟨1⟩, ⟨0⟩)` on both non-empty and empty paths without conflating any role, while CR 400.3
  -- keeps a `.hand` move in the card owner's (`⟨0⟩`'s) hand and a `.battlefield` move enters under `searcher` (`⟨1⟩`).
  let gRoleFound := gOtherLib.finishLibrarySearch ⟨0⟩ #[swInP0Lib.id] .hand none "an artifact card"
    (libraryOwner? := some ⟨0⟩) (searcher? := some ⟨1⟩)
  let gRoleFoundBf := gOtherLib.finishLibrarySearch ⟨0⟩ #[swInP0Lib.id] (.battlefield false) none "an artifact card"
    (libraryOwner? := some ⟨0⟩) (searcher? := some ⟨1⟩)
  let gRoleDecline := gOtherLib.finishLibrarySearch ⟨0⟩ #[] .hand none "an artifact card"
    (libraryOwner? := some ⟨0⟩) (searcher? := some ⟨1⟩)
  let roleSepOk :=
    lastSearch gRoleFound == some (⟨1⟩, ⟨0⟩, #[swInP0Lib.id]) &&
    (gRoleFound.handObjects ⟨0⟩).any (·.name == "Sword of Fire and Ice") &&
    !(gRoleFound.handObjects ⟨1⟩).any (·.name == "Sword of Fire and Ice") &&
    gRoleFoundBf.battlefield.any (fun o => o.name == "Sword of Fire and Ice" && gRoleFoundBf.controlledBy o ⟨1⟩) &&
    lastSearch gRoleDecline == some (⟨1⟩, ⟨0⟩, #[])
  agentControlsSearch && exiledNotInHand && agentCanCastExiled &&
    foundEventOk && declineEventOk && crossSearcherKeepsChoice && crossEventsOk && roleSepOk

/-! ## 3059–3060 — `Primal Vigor` (symmetric doubling for all players) -/

/- Rulings 3059 & 3060:
1. While `⟨0⟩` controls `Primal Vigor`, opponent `⟨1⟩` creating 1 token creates 2 tokens,
   and putting 1 `+1/+1` counter on opponent's creature puts 2 `+1/+1` counters (3059).
2. Casting `Ravenous Tyrannosaurus` (Devour 3) and sacrificing 1 creature while `Primal
   Vigor` is on the battlefield enters with 6 `+1/+1` counters instead of 3 (3060). -/
#guard
  let g0 := addPermanent (addPermanent marMain3 primalVigor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bearOpp := namedPermanent g0 "Grizzly Bears"
  let tokDef : CardDef := creature "Saproling" ManaCost.empty #[.saproling] 1 1
  let (g1, _) := g0.createToken ⟨1⟩ tokDef
  let g2 := g1.addCounters bearOpp .plusOnePlusOne 1
  let oppTokCount := ((g2.permanentsOf ⟨1⟩).filter (·.name == "Saproling")).size
  let oppCounters := (namedPermanent g2 "Grizzly Bears").status.counterCount .plusOnePlusOne
  let symmetricOppOk := oppTokCount == 2 && oppCounters == 2
  -- Devour 3 + Primal Vigor -> enters with 6 +1/+1 counters (3060)
  let gDev0 := addPermanent (addPermanent
    (withRedMana (withGreenMana (addToHand marMain3 ravenousTyrannosaurus ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 2)
    primalVigor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let sacBear := namedPermanent gDev0 "Grizzly Bears"
  let trex := handCardNamed gDev0 ⟨0⟩ "Ravenous Tyrannosaurus"
  let gDev1 := passBoth (mustApply (mustApply gDev0 ⟨0⟩ (.cast trex.id)) ⟨0⟩ .pay)
  let gDev2 := mustApply gDev1 ⟨0⟩ (.choosePermanents #[sacBear.id])
  let gDev3 := match gDev2.pending with
    | .chooseReplacement p _ => mustApply gDev2 p .decline
    | _ => gDev2
  let gDevRes := Idle.settle gDev3 40
  let trexBf := namedPermanent gDevRes "Ravenous Tyrannosaurus"
  let etbDoubledOk :=
    !onBattlefield gDevRes "Grizzly Bears" &&
    trexBf.status.counterCount .plusOnePlusOne == 6
  symmetricOppOk && etbDoubledOk

/-! ## 3062–3064 — `Ravenous Tyrannosaurus` (Devour 3 & excess damage) -/

/- Rulings 3062 & 3063:
1. Casting `Ravenous Tyrannosaurus` and devouring 1 creature gives it 3 `+1/+1` counters (9/9).
2. Attacking with the 9/9 `Ravenous Tyrannosaurus` targeting opponent's 2/2 **indestructible**
   creature deals 2 damage to the indestructible creature (which survives!) and 7 excess
   damage to opponent `⟨1⟩`, ignoring indestructible (3062, 3063). -/
#guard
  let indes22 : CardDef :=
    { grizzlyBears with name := "Indestructible Bear", keywords := #[Keyword.indestructible] }
  let g0 := addPermanent (addPermanent
    (withRedMana (withGreenMana (addToHand marMain3 ravenousTyrannosaurus ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) indes22 ⟨1⟩ ⟨1⟩
  let sacBear := namedPermanent g0 "Grizzly Bears"
  let trexHand := handCardNamed g0 ⟨0⟩ "Ravenous Tyrannosaurus"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast trexHand.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[sacBear.id])
  let g2 := match g2.pending with
    | .chooseReplacement p _ => mustApply g2 p .decline
    | _ => g2
  let g3 := Idle.settle g2 40
  let trexBf := namedPermanent g3 "Ravenous Tyrannosaurus"
  let devour3Ok :=
    trexBf.status.counterCount .plusOnePlusOne == 3 &&
    g3.power trexBf == 9 && g3.toughness trexBf == 9
  -- Grant haste so it can attack this turn, target opponent's 2/2 indestructible creature
  let g4 := g3.createEffect (.keywordsUntilEot trexBf.id #[Keyword.haste])
  let g5 := passBoth (skipTo g4 .beginningOfCombat 40)
  let oppLifeBefore := (g5.player ⟨1⟩).life
  let indes := namedPermanent g5 "Indestructible Bear"
  let g6 := mustApply g5 ⟨0⟩ (.declareAttackers #[trexBf.id])
  let g7 := mustApply g6 ⟨0⟩ (.targets #[.permanent indes.id])
  let g8 := Idle.settle g7 40
  let indesAfter := namedPermanent g8 "Indestructible Bear"
  let excessDamageOk :=
    onBattlefield g8 "Indestructible Bear" &&
    indesAfter.status.damage == 2 &&
    (g8.player ⟨1⟩).life == oppLifeBefore - 7
  -- CR 113.2c / 702.82a–b: Multiple Devour instances work independently; sacrificing one
  -- creature for Devour 1 and one for Devour 2 yields 1 + 2 = 3 counters (not 6).
  let multiDevour : CardDef :=
    { (creature "Dual Devourer" (ManaCost.ofGeneric 2) #[.dinosaur] 2 2) with
      keywords := #[.counted .devour 1, .counted .devour 2] }
  let gMD0 := addPermanent (addPermanent (withGreenMana (addToHand marMain3 multiDevour ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨0⟩ ⟨0⟩
  let bearMD := namedPermanent gMD0 "Grizzly Bears"
  let balothMD := namedPermanent gMD0 "Rumbling Baloth"
  let mdHand := handCardNamed gMD0 ⟨0⟩ "Dual Devourer"
  let gMD1 := passBoth (mustApply (mustApply gMD0 ⟨0⟩ (.cast mdHand.id)) ⟨0⟩ .pay)
  -- Instance 0 (Devour 1): sacrifice Grizzly Bears, then decline to finish instance 0 (+1 counter)
  let gMD2 := mustApply gMD1 ⟨0⟩ (.choosePermanents #[bearMD.id])
  let gMD3 := mustApply gMD2 ⟨0⟩ .decline
  -- Instance 1 (Devour 2): sacrifice Rumbling Baloth, then decline to finish instance 1 (+2 counters)
  let gMD4 := mustApply gMD3 ⟨0⟩ (.choosePermanents #[balothMD.id])
  let gMD5 := match gMD4.pending with
    | .chooseReplacement p _ => mustApply gMD4 p .decline
    | _ => gMD4
  let gMDRes := Idle.settle gMD5 40
  let mdBf := namedPermanent gMDRes "Dual Devourer"
  let multiDevourOk :=
    !onBattlefield gMDRes "Grizzly Bears" &&
    !onBattlefield gMDRes "Rumbling Baloth" &&
    mdBf.status.counterCount .plusOnePlusOne == 3
  devour3Ok && excessDamageOk && multiDevourOk

/-! ## 3068–3069 — `Reanimate` (graveyard card MV, not Clone copy MV) -/

/- Ruling 3068:
Reanimating `Clever Impersonator` (MV 4 in graveyard) and choosing to have it enter as a
copy of `Ravenous Tyrannosaurus` (MV 6 on battlefield) causes you to lose 4 life (its
graveyard card MV), NOT 6 life. -/
#guard
  let g0 := addPermanent (addToGraveyard
    (withBlackMana (addToHand marMain3 reanimate ⟨0⟩) ⟨0⟩ 2)
    cleverImpersonator ⟨0⟩) ravenousTyrannosaurus ⟨1⟩ ⟨1⟩
  let ciGy := namedGraveyardCard g0 ⟨0⟩ "Clever Impersonator"
  let trex := namedPermanent g0 "Ravenous Tyrannosaurus"
  let rean := handCardNamed g0 ⟨0⟩ "Reanimate"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ rean.id (.card ciGy.id)) ⟨0⟩ .pay)
  let g2 := match g1.pending with
    | .chooseReplacement p _ => mustApply g1 p (.choosePermanents #[trex.id])
    | _ => g1
  let gRes := Idle.settle g2 40
  (gRes.player ⟨0⟩).life == life0 - 4 &&
    ((gRes.permanentsOf ⟨0⟩).filter (·.name == "Ravenous Tyrannosaurus")).size == 1

/-! ## 3085 — `Savage Beating` (Entwine & combat-only timing) -/

/- Ruling 3085:
1. `Savage Beating` cannot be cast during a main phase ("Cast this spell only during combat on your turn").
2. Cast during combat with Entwine paid (`{3}{R}{R}` + `{1}{R}` = 7 mana): chooses BOTH modes —
   creatures gain double strike, untap, and an extra combat phase begins directly after the
   current combat phase without a main phase in between. -/
#guard
  let g0 := addPermanent (withRedMana (addToHand marMain3 savageBeating ⟨0⟩) ⟨0⟩ 7)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let sbMain := handCardNamed g0 ⟨0⟩ "Savage Beating"
  let blockedInMain := !(g0.apply ⟨0⟩ (.cast sbMain.id)).isOk
  -- Enter combat, declare Grizzly Bears as attacker (tapping it), then cast entwined Savage Beating
  let gComb := passBoth (skipTo g0 .beginningOfCombat 40)
  let bear := namedPermanent gComb "Grizzly Bears"
  let gAtk := withRedMana (mustApply gComb ⟨0⟩ (.declareAttackers #[bear.id])) ⟨0⟩ 7
  let sbComb := handCardNamed gAtk ⟨0⟩ "Savage Beating"
  let g1 := mustApply gAtk ⟨0⟩ (.cast sbComb.id)
  let g2 := mustApply g1 ⟨0⟩ .accept -- pay Entwine!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let bearAfter := namedPermanent g3 "Grizzly Bears"
  -- Advance past blockers, combat damage, and end of combat: next step must be beginningOfCombat (3085)!
  let g4 := passBoth g3
  let g5 := mustApply g4 ⟨1⟩ (.declareBlockers #[])
  let g6 := skipTo g5 .endOfCombat 40
  let gAfterEoc := passBoth g6
  let entwineBothModesOk :=
    (g3.currentKeywords bearAfter).any (· == Keyword.doubleStrike) &&
    !bearAfter.status.tapped &&
    (g3.player ⟨0⟩).manaPool.total == 0 &&
    gAfterEoc.step == .beginningOfCombat
  blockedInMain && entwineBothModesOk

/-! ## 3091, 3093 — `Saw in Half` (LKI rounded-up P/T & no tokens on indestructible / RIP) -/

/- Rulings 3091 & 3093:
1. Casting `Saw in Half` on `Arasta of the Endless Web` (3/5) destroys it and creates TWO
   token copies with base P/T 2/3 (half of 3 and 5 rounded up, 3093).
2. Casting `Saw in Half` on an indestructible creature or while `Rest in Peace` is on the
   battlefield creates ZERO tokens (3091). -/
#guard
  -- 1. 3/5 Arasta -> two 2/3 copies (3093; note legend rule keeps 1 after SBA, so check pumped nonlegendary 3/5)
  let spider35 : CardDef := creature "Giant Spider Test" (ManaCost.ofGenericAndColor 2 .green) #[.spider] 3 5
  let g0 := addPermanent (withBlackMana (addToHand marMain3 sawInHalf ⟨0⟩) ⟨0⟩ 3)
    spider35 ⟨0⟩ ⟨0⟩
  let sp := namedPermanent g0 "Giant Spider Test"
  let sih := handCardNamed g0 ⟨0⟩ "Saw in Half"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sih.id (.permanent sp.id)) ⟨0⟩ .pay) 40
  let copies := (g1.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && o.name == "Giant Spider Test")
  let lkiHalfOk :=
    copies.size == 2 &&
    copies.all (fun t => g1.power t == 2 && g1.toughness t == 3)
  -- 2. Rest in Peace exiles instead of dying -> 0 tokens created (3091)
  let gRip0 := addPermanent (addPermanent (withBlackMana (addToHand marMain3 sawInHalf ⟨0⟩) ⟨0⟩ 3)
    restInPeace ⟨0⟩ ⟨0⟩) spider35 ⟨0⟩ ⟨0⟩
  let spR := namedPermanent gRip0 "Giant Spider Test"
  let sihR := handCardNamed gRip0 ⟨0⟩ "Saw in Half"
  let gRip1 := Idle.settle (mustApply (proposeTargeted gRip0 ⟨0⟩ sihR.id (.permanent spR.id)) ⟨0⟩ .pay) 40
  let ripZeroTokens := ((gRip1.permanentsOf ⟨0⟩).filter (·.printed.isToken)).isEmpty
  -- 3. Indestructible creature survives -> 0 tokens created (3091)
  let indes35 : CardDef := { spider35 with keywords := #[Keyword.indestructible] }
  let gInd0 := addPermanent (withBlackMana (addToHand marMain3 sawInHalf ⟨0⟩) ⟨0⟩ 3)
    indes35 ⟨0⟩ ⟨0⟩
  let spI := namedPermanent gInd0 "Giant Spider Test"
  let sihI := handCardNamed gInd0 ⟨0⟩ "Saw in Half"
  let gInd1 := Idle.settle (mustApply (proposeTargeted gInd0 ⟨0⟩ sihI.id (.permanent spI.id)) ⟨0⟩ .pay) 40
  let indesZeroTokens :=
    onBattlefield gInd1 "Giant Spider Test" &&
    ((gInd1.permanentsOf ⟨0⟩).filter (·.printed.isToken)).isEmpty
  lkiHalfOk && ripZeroTokens && indesZeroTokens

/-! ## 3096–3097, 3099–3100, 3102 — `Skithiryx, the Blight Dragon` (Infect & Regenerate) -/

/- Rulings 3096, 3097, 3099, & 3100:
1. Unblocked `Skithiryx` (4/4 Infect) deals 4 poison counters to opponent `⟨1⟩` without
   changing `⟨1⟩`'s life total (3099).
2. Blocking `Skithiryx` with a 5/5 creature puts 4 `-1 / -1` counters on the blocker (making
   it 1/1), NOT marked damage (3099).
3. Reaching 10 poison counters loses the game via SBA (3096).
4. Activating `{B}{B}: Regenerate Skithiryx` prevents `Infernal Grasp` from destroying
   Skithiryx, tapping it instead (3097, 3100). -/
#guard
  -- 1. Unblocked infect -> 4 poison counters, 0 life lost (3099)
  let g0 := addPermanent marMain3 skithiryxTheBlightDragon ⟨0⟩ ⟨0⟩
  let oppLife0 := (g0.player ⟨1⟩).life
  let gHit := Idle.settle (attackWith g0 #["Skithiryx, the Blight Dragon"]) 40
  let infectPlayerOk :=
    (gHit.player ⟨1⟩).life == oppLife0 &&
    (gHit.player ⟨1⟩).poison == 4
  -- 2. Blocked by a 5/5 -> 4 -1/-1 counters on blocker (3099)
  let bigFlyer : CardDef :=
    { (creature "Big Angel" (ManaCost.ofGeneric 5) #[.angel] 5 5) with keywords := #[Keyword.flying] }
  let gBlk0 := addPermanent (addPermanent marMain3 skithiryxTheBlightDragon ⟨0⟩ ⟨0⟩)
    bigFlyer ⟨1⟩ ⟨1⟩
  let gBlk := Idle.settle (attackWith gBlk0 #["Skithiryx, the Blight Dragon"]
    #[("Big Angel", "Skithiryx, the Blight Dragon")]) 40
  let angel := namedPermanent gBlk "Big Angel"
  let infectCreatureOk :=
    angel.status.counterCount .minusOneMinusOne == 4 &&
    angel.status.damage == 0 &&
    gBlk.power angel == 1 && gBlk.toughness angel == 1
  -- 3. 10 poison counters SBA loss (3096)
  let gPois := (gHit.record (GameEvent.poisoned gHit.turnNumber ⟨1⟩ 6 (cause := .oneShotEffect none none none))).checkSBA
  let tenPoisonLoses := gPois.over && (gPois.player ⟨1⟩).lost
  -- 4. Regenerate saves Skithiryx from Infernal Grasp and taps it (3097, 3100)
  let gReg0 := addPermanent (withBlackMana (addToHand marMain3 infernalGrasp ⟨0⟩) ⟨0⟩ 4)
    skithiryxTheBlightDragon ⟨0⟩ ⟨0⟩
  let skith := namedPermanent gReg0 "Skithiryx, the Blight Dragon"
  let gReg1 := Idle.settle (mustApply (mustApply gReg0 ⟨0⟩ (.activate skith.id 1)) ⟨0⟩ .pay) 40
  let grasp := handCardNamed gReg1 ⟨0⟩ "Infernal Grasp"
  let gReg2 := Idle.settle (mustApply (proposeTargeted gReg1 ⟨0⟩ grasp.id (.permanent skith.id)) ⟨0⟩ .pay) 40
  let skithAfter := namedPermanent gReg2 "Skithiryx, the Blight Dragon"
  let regenOk :=
    onBattlefield gReg2 "Skithiryx, the Blight Dragon" &&
    skithAfter.status.tapped &&
    skithAfter.status.regenerationShields == 0
  infectPlayerOk && infectCreatureOk && tenPoisonLoses && regenOk

/-! ## 3108, 3111 — `Sundering Growth` (Populate) -/

/- Rulings 3108 & 3111:
1. Casting `Sundering Growth` targeting opponent's `Horn of Greed` destroys it and
   populates your 3/3 Beast creature token (creating a second 3/3 Beast token, 3108).
2. If the target artifact is destroyed in response, `Sundering Growth` fizzles and you do
   NOT populate (3111). -/
#guard
  let beastDef : CardDef := creature "Beast" ManaCost.empty #[.beast] 3 3
  let g0 := addPermanent (withGreenMana (addToHand marMain3 sunderingGrowth ⟨0⟩) ⟨0⟩ 2)
    hornOfGreed ⟨1⟩ ⟨1⟩
  let (g0, _) := g0.createToken ⟨0⟩ beastDef
  let horn := namedPermanent g0 "Horn of Greed"
  let sg := handCardNamed g0 ⟨0⟩ "Sundering Growth"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sg.id (.permanent horn.id)) ⟨0⟩ .pay) 40
  let populateOk :=
    !onBattlefield g1 "Horn of Greed" &&
    ((g1.permanentsOf ⟨0⟩).filter (·.name == "Beast")).size == 2
  -- Fizzle -> no populate (3111)
  let gF0 := addPermanent (withGreenMana (addToHand (addToHand marMain3 sunderingGrowth ⟨0⟩)
    sunderingGrowth ⟨0⟩) ⟨0⟩ 4) hornOfGreed ⟨1⟩ ⟨1⟩
  let (gF0, _) := gF0.createToken ⟨0⟩ beastDef
  let hornF := namedPermanent gF0 "Horn of Greed"
  let sg1 := (gF0.handObjects ⟨0⟩)[0]!
  let sg2 := (gF0.handObjects ⟨0⟩)[1]!
  let gF1 := mustApply (proposeTargeted gF0 ⟨0⟩ sg1.id (.permanent hornF.id)) ⟨0⟩ .pay
  let gF2 := mustApply (proposeTargeted gF1 ⟨0⟩ sg2.id (.permanent hornF.id)) ⟨0⟩ .pay
  let gFRes := Idle.settle gF2 40
  -- First resolving Sundering Growth destroys Horn + populates (2 Beasts); second fizzles (still 2, not 3!)
  let fizzleNoPopOk := ((gFRes.permanentsOf ⟨0⟩).filter (·.name == "Beast")).size == 2
  populateOk && fizzleNoPopOk

/-! ## 3134–3135 — `Unnatural Growth` (stacking P/T doubling) -/

/- Ruling 3134:
Controlling two copies of `Unnatural Growth` doubles `Grizzly Bears` (2/2) to 4/4 on the
first beginning-of-combat trigger and to 8/8 on the second! -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent marMain3 unnaturalGrowth ⟨0⟩ ⟨0⟩)
    unnaturalGrowth ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gComb := Idle.settle (skipTo g0 .beginningOfCombat 40) 40
  let bear := namedPermanent gComb "Grizzly Bears"
  gComb.power bear == 8 && gComb.toughness bear == 8

/-! ## 3137 — `Winds of Change` -/

/- Ruling 3137:
Each player shuffles their hand into their library and draws that many cards: `⟨0⟩` had
2 other cards in hand (draws 2) and `⟨1⟩` had 3 cards in hand (draws 3). -/
#guard
  let g0 := emptyHand (withRedMana marMain3 ⟨0⟩ 2) ⟨1⟩
  let g0 := addToHand (addToHand (addToHand g0 windsOfChange ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let g0 := addToHand (addToHand (addToHand g0 island ⟨1⟩) plains ⟨1⟩) swamp ⟨1⟩
  let woc := handCardNamed g0 ⟨0⟩ "Winds of Change"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast woc.id)) ⟨0⟩ .pay) 40
  (gRes.player ⟨0⟩).hand.size == 2 && (gRes.player ⟨1⟩).hand.size == 3

/-! ## 3138–3139 — `Wolverine, Best There Is` -/

/- Rulings 3138 & 3139:
1. Unblocked 2/2 `Wolverine, Best There Is` deals 4 combat damage (doubled!).
2. Blocked by a 2/2 `Grizzly Bears` after activating `{1}{G}: Regenerate Wolverine`:
   Wolverine deals 4 combat damage to the Bear (destroying it), Wolverine regenerates and
   survives, and at the beginning of the end step gets a `+1/+1` counter (3/3)! -/
#guard
  -- 1. Unblocked Wolverine deals 4 damage
  let g0 := addPermanent marMain3 wolverineBestThereIs ⟨0⟩ ⟨0⟩
  let oppLife0 := (g0.player ⟨1⟩).life
  let gHit := Idle.settle (attackWith g0 #["Wolverine, Best There Is"]) 40
  let doubleDamageOk := (gHit.player ⟨1⟩).life == oppLife0 - 4
  -- 2. Blocked by Bear + Regenerate -> survives & gets +1/+1 counter at end step
  let gB0 := addPermanent (addPermanent (withGreenMana marMain3 ⟨0⟩ 2)
    wolverineBestThereIs ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let wolv := namedPermanent gB0 "Wolverine, Best There Is"
  let gB1 := Idle.settle (mustApply (mustApply gB0 ⟨0⟩ (.activate wolv.id 0)) ⟨0⟩ .pay) 40
  let gB2 := Idle.settle (attackWith gB1 #["Wolverine, Best There Is"]
    #[("Grizzly Bears", "Wolverine, Best There Is")]) 40
  let gEnd := Idle.settle (skipTo gB2 .end 60) 40
  let wolvEnd := namedPermanent gEnd "Wolverine, Best There Is"
  let regenAndCounterOk :=
    !onBattlefield gEnd "Grizzly Bears" &&
    onBattlefield gEnd "Wolverine, Best There Is" &&
    wolvEnd.status.counterCount .plusOnePlusOne == 1 &&
    gEnd.power wolvEnd == 3 && gEnd.toughness wolvEnd == 3
  doubleDamageOk && regenAndCounterOk


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (2917, "If either target is illegal"),
  (2918, "Primal Vigor"),
  (2919, "removed from the first permanent and put onto the second"),
  (2920, "can't move counters from a permanent onto itself"),
  (2921, "original division of damage still applies"),
  (2922, "Each chosen target must receive at least 1 damage"),
  (2933, "Comeuppance (not the original source) deals damage"),
  (2938, "Tokens still die while Dauthi Voidwalker is on the battlefield"),
  (2939, "nontoken creatures your opponents own won't die"),
  (2956, "poison counters"),
  (2957, "perform the actions in the order written"),
  (2962, "without paying its mana cost"),
  (2964, "follow the instructions in the order they are written"),
  (2967, "mana value of a spell with spree"),
  (2968, "second mode of Final Showdown doesn't target"),
  (2992, "untapped at the time its controller's next untap step begins"),
  (2993, "changes controllers before its old controller's next untap step"),
  (3000, "All eight of the permanents sharing a name must be artifacts"),
  (3009, "don't have to have the same name as the enchanted artifact"),
  (3017, "multiple Roles attached to it if each one is controlled by a different player"),
  (3020, "most recent timestamp is put into its owner's graveyard"),
  (3023, "Roles are colorless enchantment tokens"),
  (3027, "all of the targets become illegal"),
  (3028, "follow the instructions in the order they are written"),
  (3041, "can't be prevented, you still put an incarnation counter"),
  (3044, "won't trigger again"),
  (3045, "no matter how it leaves the battlefield"),
  (3051, "cards found in the search will be exiled"),
  (3053, "make all choices and decisions for that player"),
  (3059, "doesn't matter who controls the tokens or the creature"),
  (3060, "enter the battlefield with"),
  (3062, "ignore whether the creature won't actually be destroyed"),
  (3063, "deals damage to the target creature and its controller"),
  (3068, "mana value of the card in your graveyard"),
  (3069, "after the creature is already on the battlefield"),
  (3085, "There isn't a main phase between the two combat phases"),
  (3091, "indestructible"),
  (3093, "last on the battlefield to determine the power and toughness"),
  (3096, "ten or more poison counters loses the game"),
  (3097, "regeneration ability creates a replacement effect"),
  (3099, "-1/-1 counters being put on that creature or that many poison counters"),
  (3100, "all damage marked on Skithiryx is healed, it becomes tapped"),
  (3108, "Populate doesn't target the creature token"),
  (3111, "You won't populate"),
  (3134, "becomes a 4/4 creature when the first ability resolves and then becomes an 8/8"),
  (3137, "equal to the number of cards they shuffled into their own library"),
  (3139, "divided or assigned before doubling")
] == none

end Mtg.Engine.MarRulingTests.Part3
end
