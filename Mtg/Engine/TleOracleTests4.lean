import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Avatar: The Last Airbender Extra (TLE) judge rulings (part 4)

Live `Game` checks for official Gatherer TLE Oracle rulings covering:
- **Princess Yue** (rulings `4912–4913`):
  returns as a legendary land named Moon (no longer a creature, `4912`) and
  coexists with a second Princess Yue without triggering the legend rule (`4913`).
- **Scout's Warning** (rulings `4924–4927`):
  grants flash to the next creature spell and multiple Scout's Warnings all
  apply to and expire on the very next creature spell cast (`4925`).
- **Searing Blood** (ruling `4928`):
  deals 2 damage to target creature and 3 damage to its controller when it dies.
- **Wan Shi Tong, All-Knowing** (ruling `4971`):
  scrying/reordering cards in library does NOT trigger it, while putting a card
  into a library from another zone DOES trigger it.
- **Fire Lord Ozai** (ruling `4881`), **Sokka, Swordmaster** (ruling `4931`),
  **Bosco, Just a Bear** (ruling `4830`), **Solid Ground** (ruling `4932`),
  **Swampbenders** (rulings `4943–4944`), and **Freedom Fighter Recruit** (ruling `4886`).
-/

namespace Mtg.Engine.TleRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tleMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTle4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingTle4 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingTle4 (mustApply g g.priority .pass) n

/-! ## 4912–4913 — `Princess Yue` -/

#guard (tleRuling 4912).comment.contains "land named Moon, she is no longer a creature"
#guard (tleRuling 4913).comment.contains "legendary creature named Princess Yue and a legendary land named Moon at the same time"

#guard
  -- 4912–4913: Princess Yue dies -> returns tapped as legendary land named Moon (not a creature!).
  -- A second Princess Yue on the battlefield coexists with Moon without legend-rule SBA!
  let g0 := addPermanent tleMain4 princessYue ⟨0⟩ ⟨0⟩
  let yue := namedPermanent g0 "Princess Yue"
  let g1 := Idle.settle (g0.move yue.id (.graveyard ⟨0⟩) none (verb := some .destroy)).1 40
  let moon := (g1.battlefield.find? (fun o => g1.name o == "Moon")).get!
  let isMoonLand := g1.isLand moon && !g1.isCreature moon && g1.hasSupertype moon .legendary &&
    moon.status.tapped && (g1.activatedAbilitiesOf moon).any (·.isManaAbility)
  -- Now add a second Princess Yue -> coexists with Moon (effective names differ: "Moon" vs "Princess Yue")!
  let g2 := Idle.settle (addPermanent g1 princessYue ⟨0⟩ ⟨0⟩) 20
  isMoonLand &&
    g2.battlefield.any (fun o => g2.name o == "Moon") &&
    g2.battlefield.any (fun o => g2.name o == "Princess Yue")

/-! ## 4924–4927 — `Scout's Warning` -/

#guard (tleRuling 4925).comment.contains "multiple Scout's Warnings on the same turn, they'll all apply to the very next creature spell"

#guard
  -- 4925: Cast TWO Scout's Warnings on opponent's turn -> cast 1st creature spell with flash ->
  -- BOTH Scout's Warning effects expire on that 1st creature spell, so a 2nd creature spell CANNOT be cast!
  let g0 := skipTo (passBoth tleMain4) .precombatMain 120 -- Player 1's turn!
  let g0 := withMana (withMana (addToHand (addToHand (addToHand (addToHand g0
    scoutsWarning ⟨0⟩) scoutsWarning ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ .white 2) ⟨0⟩ .green 4
  -- Player 1 passes priority to Player 0
  let g1 := mustApply g0 ⟨1⟩ .pass
  let sw1 := handCardNamed g1 ⟨0⟩ "Scout's Warning"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast sw1.id)) ⟨0⟩ .pay) 40
  let g3 := mustApply g2 ⟨1⟩ .pass
  let sw2 := handCardNamed g3 ⟨0⟩ "Scout's Warning"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast sw2.id)) ⟨0⟩ .pay) 40
  let g5 := mustApply g4 ⟨1⟩ .pass
  -- Cast 1st Grizzly Bears on opponent's turn using flash!
  let b1 := handCardNamed g5 ⟨0⟩ "Grizzly Bears"
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast b1.id)) ⟨0⟩ .pay) 40
  let g7 := mustApply g6 ⟨1⟩ .pass
  -- 2nd Grizzly Bears CANNOT be cast on opponent's turn because BOTH Scout's Warnings expired (4925)!
  let b2 := handCardNamed g7 ⟨0⟩ "Grizzly Bears"
  onBattlefield g6 "Grizzly Bears" && isErrTle4 (g7.apply ⟨0⟩ (.cast b2.id))

/-! ## 4928 — `Searing Blood` -/

#guard (tleRuling 4928).comment.contains "deal 3 damage to whoever controls the creature when it dies"

#guard
  -- 4928: Searing Blood deals 2 damage to opponent's 2/2 Grizzly Bears -> Bears dies ->
  -- delayed trigger deals 3 damage to Player 1!
  let g0 := withMana (addToHand (addPermanent tleMain4 grizzlyBears ⟨1⟩ ⟨1⟩)
    searingBlood ⟨0⟩) ⟨0⟩ .red 2
  let bears := namedPermanent g0 "Grizzly Bears"
  let sb := handCardNamed g0 ⟨0⟩ "Searing Blood"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sb.id))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  !onBattlefield g1 "Grizzly Bears" && life g1 ⟨1⟩ == 17

/-! ## 4971 — `Wan Shi Tong, All-Knowing` -/

#guard (tleRuling 4971).comment.contains "won't trigger when you scry, surveil, or otherwise reorder cards in your library"

#guard
  -- 4971: Scrying (putting a card on bottom of library from library) does NOT trigger Wan Shi Tong;
  -- Brainstorm (putting two cards from hand on top of library) DOES trigger Wan Shi Tong!
  let g0 := withMana (addToHand (addPermanent tleMain4 wanShiTongAllKnowing ⟨0⟩ ⟨0⟩)
    brainstorm ⟨0⟩) ⟨0⟩ .blue 1
  -- Scry 1 and put on bottom -> same-zone library move -> NO Spirit token created!
  let g1 := g0.beginScry ⟨0⟩ 1
  let topId := ((g1.findPlayer? ⟨0⟩).bind (·.library.back?)).get!
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.scry #[topId] #[])) 40
  let noTokenFromScry := (g2.battlefield.filter (fun o => g2.name o == "Spirit")).isEmpty
  -- Cast Brainstorm -> draws 3, puts 2 from hand onto top of library -> triggers Wan Shi Tong!
  let bs := handCardNamed g2 ⟨0⟩ "Brainstorm"
  let g3 := passUntilPendingTle4 (mustApply (mustApply g2 ⟨0⟩ (.cast bs.id)) ⟨0⟩ .pay) 20
  let handIds := ((g3.findPlayer? ⟨0⟩).map (·.hand)).getD #[]
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents (handIds.extract 0 2))) 40
  let spirits := g4.battlefield.filter (fun o => g4.name o == "Spirit" && g4.controlledBy o ⟨0⟩)
  noTokenFromScry && spirits.size == 2

/-! ## 4881, 4931, 4830, 4932, 4943–4944, 4886 — Key TLE card rulings -/

#guard (tleRuling 4830).comment.contains "Bosco will count himself as a legendary creature"
#guard (tleRuling 4881).comment.contains "Fire Lord Ozai's activated ability"
#guard (tleRuling 4886).comment.contains "Freedom Fighter Recruit's power functions in all zones"
#guard (tleRuling 4931).comment.contains "Sokka will count himself as an Ally"
#guard (tleRuling 4932).comment.contains "enters with that many plus one instead"
#guard (tleRuling 4943).comment.contains "Land cards not on the battlefield aren't affected by Swampbenders"
#guard (tleRuling 4944).comment.contains "land type Swamp in addition to its other types"

#guard
  -- Fire Lord Ozai attacks -> optionally sacrifices Hill Giant (3/3) -> adds {R}{R}{R} (equal to its power)!
  let g0 := { addPermanent (addPermanent tleMain4 fireLordOzai ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩ with
    objects := (addPermanent (addPermanent tleMain4 fireLordOzai ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩).objects.map fun o =>
      if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }
  let ozai := namedPermanent g0 "Fire Lord Ozai"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := passUntilPendingTle4 (mustApply g1 ⟨0⟩ (.declareAttackers #[ozai.id] (some ⟨1⟩) #[] #[] #[])) 10
  let g4 := mustApply g2 ⟨0⟩ (.sacrifice giant.id)
  let redMana := ((g4.findPlayer? ⟨0⟩).map (·.manaPool.red)).getD 0
  !onBattlefield g4 "Hill Giant" && redMana == 3

#guard
  -- 4931: Sokka, Swordmaster counts himself as an Ally -> Hook Swords ({2}{R/W}) costs {1} less = {1}{R/W}!
  let g0 := addToHand (addPermanent tleMain4 sokkaSwordmaster ⟨0⟩ ⟨0⟩) hookSwords ⟨0⟩
  let hs := handCardNamed g0 ⟨0⟩ "Hook Swords"
  g0.playManaCost { hs with controller := some ⟨0⟩ } (g0.baseCard hs) ==
    ManaCost.ofGenericAndHybrids 1 .red .white

#guard
  -- 4830: Casting Bosco, Just a Bear ({4}{G}, 4/4) counts himself as a legendary creature -> creates 1 Food token!
  let g0 := withMana (addToHand tleMain4 boscoJustABear ⟨0⟩) ⟨0⟩ .green 5
  let bCard := handCardNamed g0 ⟨0⟩ "Bosco, Just a Bear"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bCard.id)) ⟨0⟩ .pay) 40
  let foods := g1.battlefield.filter (fun o => g1.name o == "Food" && g1.controlledBy o ⟨0⟩)
  onBattlefield g1 "Bosco, Just a Bear" && foods.size == 1

#guard
  -- 4932: Solid Ground increases +1/+1 counters put on a controlled permanent by 1:
  -- casting Solid Ground earthbends 3 on a Forest -> puts 3 + 1 = 4 +1/+1 counters on it!
  let g0 := withMana (addToHand (addPermanent tleMain4 forest ⟨0⟩ ⟨0⟩) solidGround ⟨0⟩) ⟨0⟩ .green 4
  let f := namedPermanent g0 "Forest"
  let sg := handCardNamed g0 ⟨0⟩ "Solid Ground"
  let g1 := passUntilPendingTle4 (mustApply (mustApply g0 ⟨0⟩ (.cast sg.id)) ⟨0⟩ .pay) 20
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent f.id))) 40
  let fAfter := namedPermanent g2 "Forest"
  fAfter.status.plusOnePlusOne == 4 && g2.isCreature fAfter && g2.power fAfter == 4

#guard
  -- 4943–4944: Swampbenders makes battlefield Plains a Swamp (can tap for {B} as well as {W}),
  -- without affecting Plains in hand!
  let g0 := addToHand (addPermanent (addPermanent tleMain4 swampbenders ⟨0⟩ ⟨0⟩)
    plains ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let bfPlains := namedPermanent g0 "Plains"
  let handPlains := handCardNamed g0 ⟨0⟩ "Plains"
  g0.hasSubtype bfPlains .swamp && g0.hasSubtype bfPlains .plains &&
    !g0.hasSubtype handPlains .swamp

#guard
  -- 4886: Freedom Fighter Recruit's CDA power functions in hand as well as on the battlefield!
  let g0 := addToHand (addPermanent (addPermanent tleMain4 grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩ ⟨0⟩) freedomFighterRecruit ⟨0⟩
  let ffrHand := handCardNamed g0 ⟨0⟩ "Freedom Fighter Recruit"
  g0.power ffrHand == 2

end Mtg.Engine.TleRulingTests
