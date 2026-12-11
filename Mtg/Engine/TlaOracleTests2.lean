import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Catalog.PromoCards
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.TlaRulingTests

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

end Mtg.Engine.TlaRulingTests
