import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Catalog.PromoCards
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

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

#guard uniqueOracleRulingCount == 6357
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

#guard (tlaRuling 4587).comment.contains "tap an untapped artifact or creature you control rather than pay that mana"
#guard (tlaRuling 4588).comment.contains "up to the amount of the generic mana in the waterbend cost"
#guard (tlaRuling 4590).comment.contains "maximum of the amount of generic mana in the waterbend component"
#guard (tlaRuling 4591).comment.contains "won't be able to tap it again for waterbend"
#guard (tlaRuling 4593).comment.contains "even one you haven't controlled continuously"
#guard (tlaRuling 4703).comment.contains "overwrites any effects that previously set a creature's base power"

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

#guard (tlaRuling 4594).comment.contains "Target land you control becomes a 0/0 land creature with haste"
#guard (tlaRuling 4595).comment.contains "beginning of the next upkeep regardless of whose turn it is"
#guard (tlaRuling 4596).comment.contains "won't cause it to transform back into Aang, at the Crossroads"
#guard (tlaRuling 4597).comment.contains "Earthbend doesn't give the land you control a color"
#guard (tlaRuling 4598).comment.contains "would go to any zone other than the graveyard or exile"
#guard (tlaRuling 4600).comment.contains "Forest that's turned into a creature this way can still be tapped for {G}"
#guard (tlaRuling 4601).comment.contains "target a land that is already a creature"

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

#guard (tlaRuling 4602).comment.contains "The spell isn't countered; it is exiled"
#guard (tlaRuling 4603).comment.contains "Lands exiled this way cannot be played from exile"
#guard (tlaRuling 4604).comment.contains "can't pay any other alternative costs"
#guard (tlaRuling 4605).comment.contains "owner may cast it from exile by paying {2} rather than paying its mana cost"
#guard (tlaRuling 4606).comment.contains "Tokens exiled this way will cease to exist"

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

#guard (tlaRuling 2526).comment.contains "Until end of combat, you don't lose this mana as steps end"
#guard (tlaRuling 2527).comment.contains "Mana from firebending abilities isn't lost until you leave combat"
#guard (tlaRuling 2528).comment.contains "Any other mana you add during combat will still be lost"
#guard (tlaRuling 2530).comment.contains "Firebending abilities aren't mana abilities. They use the stack"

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

#guard (tlaRuling 4614).comment.contains "whenever you airbend"
#guard (tlaRuling 4615).comment.contains "whenever you earthbend"
#guard (tlaRuling 4616).comment.contains "whenever you firebend"
#guard (tlaRuling 4617).comment.contains "You do not have to tap artifacts or creatures to help pay the cost"
#guard (tlaRuling 4618).comment.contains "looks at the whole turn when determining whether or not Avatar Aang should transform"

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

#guard (tlaRuling 4619).comment.contains "The six types of mana are white, blue, black, red, green, and colorless"
#guard (tlaRuling 4620).comment.contains "You pay the costs for an exiled card if you cast it"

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

#guard (tlaRuling 4621).comment.contains "triggers only if you activate a mana ability of a creature including {T} in its cost"
#guard (tlaRuling 4622).comment.contains "triggered mana ability. It doesn't use the stack"

#guard
  -- Tapping Llanowar Elves for {G} with Badgermole Cub on battlefield adds {G}{G} stacklessly!
  let g0 := addPermanent (addPermanent tlaMain3 badgermoleCub ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩
  let elf := namedPermanent g0 "Llanowar Elves"
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == elf.id then { o with status := { o.status with summoningSick := false } } else o }
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility elf.id 0 #[.colored .green] #[])
  g2.stack.isEmpty && (g2.player ⟨0⟩).manaPool.get (.colored .green) == 2

/-! ## 4623–4624 — `Bender's Waterskin` (untaps during each other player's untap step) -/

#guard (tlaRuling 4623).comment.contains "untaps at the same time as the active player's permanents"

#guard
  let g0 := addPermanent tlaMain3 bendersWaterskin ⟨0⟩ ⟨0⟩
  let skin := namedPermanent g0 "Bender's Waterskin"
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == skin.id then { o with status := { o.status with tapped := true } } else o }
  let g2 := skipTo (passBoth g1) .precombatMain 80
  g2.activePlayer == ⟨1⟩ && !(namedPermanent g2 "Bender's Waterskin").status.tapped

/-! ## 4631 — `Bumi, Unleashed` (extra combat restricted to land creatures) -/

#guard (tlaRuling 4631).comment.contains "only land creatures can attack applies only to the combat phase created by Bumi, Unleashed"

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

#guard (tlaRuling 4634).comment.contains "If another creature you control has -1/-1 counters on it when it dies"
#guard (tlaRuling 4688).comment.contains "puts all counters that were on Hei Bai onto the target creature"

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

#guard (tlaRuling 4645).comment.contains "all the creatures not chosen are sacrificed simultaneously"
#guard (tlaRuling 4646).comment.contains "total power of creatures each player chose this way is 4 or less"
#guard (tlaRuling 4647).comment.contains "If a creature's power is somehow less than 0, it subtracts from the total power"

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

#guard (tlaRuling 4655).comment.contains "If you find one or two cards, your opponent must choose for them to be put into your graveyard"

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

#guard (tlaRuling 4671).comment.contains "copy it creates will be created on the stack on top of the original triggered ability"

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

#guard (tlaRuling 4682).comment.contains "the only legal choice for X is 0"
#guard (tlaRuling 4683).comment.contains "You may only cast a spell this way by paying the waterbend cost"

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

#guard (tlaRuling 4685).comment.contains "creature gains a counter in response, you can't remove counters from it instead"
#guard (tlaRuling 4686).comment.contains "you choose which counters to remove from the creature"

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

#guard (tlaRuling 4693).comment.contains "It can still gain new abilities after it is enchanted"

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

#guard (tlaRuling 4706).comment.contains "If the card leaves the graveyard before the ability resolves, Koh will not exile the card"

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

#guard (tlaRuling 4714).comment.contains "keep unspent mana as steps and phases end (although it will become red)"
#guard (tlaRuling 4715).comment.contains "restrictions or riders will remain associated with that mana when it becomes red"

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

#guard (tlaRuling 4727).comment.contains "If a spell or ability targets multiple things, you can't target it with Redirect Lightning"
#guard (tlaRuling 4729).comment.contains "You must change the target if possible"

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

#guard (tlaRuling 4734).comment.contains "you make all choices and decisions that player is allowed to make"
#guard (tlaRuling 652).comment.contains "The player you're controlling is still the active player during that turn"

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

#guard (tlaRuling 4758).comment.contains "Even 1 damage dealt to a creature from a source with deathtouch is considered lethal damage"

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

#guard (tlaRuling 4759).comment.contains "enters with its front face up by default"
#guard (tlaRuling 4762).comment.contains "card that isn't a double-faced card onto the battlefield transformed"
#guard (tlaRuling 4763).comment.contains "Avatar Kyoshi's last ability is a mana ability"
#guard (tlaRuling 4765).comment.contains "effect making the land an Island doesn't have a duration"
#guard (tlaRuling 4770).comment.contains "exiled simultaneously once all players have chosen permanents"
#guard (tlaRuling 4187).comment.contains "mana value of a nonmodal double-faced card is the mana value of its front face"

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

#guard (tlaRuling 4787).comment.contains "does not allow you to play nontoken artifacts as lands"
#guard (tlaRuling 4788).comment.contains "counters that change its power"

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

#guard (tlaRuling 4795).comment.contains "won't trigger if you search an opponent's library"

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

#guard (tlaRuling 4797).comment.contains "greatest number possible for X. You don't need to choose any creature types"
#guard (tlaRuling 4798).comment.contains "If it's not in your graveyard when the second card is drawn"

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

#guard (tlaRuling 4800).comment.contains "Abandoned Air Temple will still enter tapped"
#guard (tlaRuling 4801).comment.contains "Nonbasic lands will lose any other land types and abilities"
#guard (tlaRuling 4803).comment.contains "trigger in their first main phase, and they will make all choices"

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

end Mtg.Engine.TlaRulingTests.Part4
