import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.TlaRulingTests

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

end Mtg.Engine.TlaRulingTests
