import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for FINAL FANTASY Commander (FIC) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for Wave C high-precision FIC
rulings:
- **`Gatta and Luzzu`** (`5862`, `CR 615.12`): prevents damage to target
  creature you control and puts that many `+1/+1` counters on it; when damage
  can't be prevented (`Impractical Joke`), damage is still dealt AND the
  `+1/+1` counters are STILL placed on it.
- **`Garland, Royal Kidnapper`** (`5858`, `6027`, `6028`): ETB makes target
  opponent the monarch, triggering Garland to steal that opponent's creature
  for as long as they're the monarch (`+2/+2`, can't be sacrificed); losing
  monarch reverts control immediately, and losing monarch while the trigger is
  on the stack prevents control from being gained at all.
- **`Noctis, Heir Apparent`** (`5834`): `{3}` exiles Noctis and returns it
  tapped and attacking at its owner's next declare attackers step even when
  the owner declares zero attackers, and it can't be blocked that combat.
- **`Sin, Unending Cataclysm`** (`5879`, `5948`, `5949`): as-enters removes
  all counters from chosen permanents and enters with twice that many `+1/+1`
  counters; dies trigger puts all counter kinds (not just `+1/+1`) onto target
  creature you control and shuffles Sin into owner's library (fizzling cleanly
  if target becomes illegal).
- **`Summon: Magus Sisters` & `Umaro, Raging Yeti`** (`5790`, `5791`, `5909`,
  `5910`, `5987`): random mode selection happens on the stack before targets,
  strictly excluding modes with no legal targets.
- **`Judgment of Alexander`**: prevents damage from opponent's creature and
  queues reflexive trigger for your commander creature to deal damage equal to
  its power to that creature, while preventing noncreature damage (Lightning
  Bolt) without triggering the creature-only reflexive ability.
-/

namespace Mtg.Engine.FicRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ficMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyCreaturesFic3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Gatta and Luzzu` (`5862`, `CR 615.12`) -/

#guard (ficRuling 5862).comment.contains "If damage that can't be prevented is dealt to the target creature"

#guard
  -- 5862: Gatta and Luzzu prevents normal damage to target creature and puts that many +1/+1 counters on it;
  -- when damage can't be prevented (CR 615.12), damage IS dealt AND the +1/+1 counters are STILL put on it!
  let unprevSpell := fromOracle [
    "Wild Slash Test",
    "{R}",
    "Instant",
    "Damage can't be prevented this turn.",
    "Wild Slash Test deals 2 damage to any target."
  ]
  -- (a) Normal preventable Lightning Bolt (3 damage) -> 0 damage marked, +3 +1/+1 counters!
  let gA0 := withWhiteMana (withRedMana (addPermanent (addToHand (addToHand ficMain3 gattaAndLuzzu ⟨0⟩) lightningBolt ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) ⟨0⟩ 6
  let glH := handCardNamed gA0 ⟨0⟩ "Gatta and Luzzu"
  let gA1 := passBoth (mustApply (mustApply gA0 ⟨0⟩ (.cast glH.id)) ⟨0⟩ .pay)
  let bearA := namedPermanent gA1 "Grizzly Bears"
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ (.target (.permanent bearA.id))) 40
  let gA3 := mustApply gA2 ⟨0⟩ .pass
  let boltA := handCardNamed gA3 ⟨1⟩ "Lightning Bolt"
  let gA4 := Idle.settle (mustApply (mustApply (mustApply gA3 ⟨1⟩ (.cast boltA.id)) ⟨1⟩ (.target (.permanent bearA.id))) ⟨1⟩ .pay) 40
  let bearAFinal := namedPermanent gA4 "Grizzly Bears"
  let normalOk := bearAFinal.status.damage == 0 && bearAFinal.status.plusOnePlusOne == 3
  -- (b) Unpreventable 2 damage -> 2 damage IS marked AND 2 +1/+1 counters are STILL put on Grizzly Bears (5862)!
  let gB0 := withWhiteMana (withRedMana (addPermanent (addToHand (addToHand ficMain3 gattaAndLuzzu ⟨0⟩) unprevSpell ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨1⟩ 4) ⟨0⟩ 6
  let glH2 := handCardNamed gB0 ⟨0⟩ "Gatta and Luzzu"
  let gB1 := passBoth (mustApply (mustApply gB0 ⟨0⟩ (.cast glH2.id)) ⟨0⟩ .pay)
  let bearB := namedPermanent gB1 "Grizzly Bears"
  let gB2 := Idle.settle (mustApply gB1 ⟨0⟩ (.target (.permanent bearB.id))) 40
  let gB3 := mustApply gB2 ⟨0⟩ .pass
  let wsB := handCardNamed gB3 ⟨1⟩ "Wild Slash Test"
  let gB4 := Idle.settle (mustApply (mustApply (mustApply gB3 ⟨1⟩ (.cast wsB.id)) ⟨1⟩ (.target (.permanent bearB.id))) ⟨1⟩ .pay) 40
  let bearBFinal := namedPermanent gB4 "Grizzly Bears"
  let unprevOk := bearBFinal.status.damage == 2 && bearBFinal.status.plusOnePlusOne == 2
  normalOk && unprevOk

/-! ## `Garland, Royal Kidnapper` (`5858`, `6027`, `6028`) -/

#guard (ficRuling 5858).comment.contains "can't try to sacrifice a creature you control but don't own"
#guard (ficRuling 6027).comment.contains "creatures you control but don't own can't be sacrificed for any reason"
#guard (ficRuling 6028).comment.contains "if that opponent stops being the monarch before it resolves, you won't gain control"

#guard
  -- 6027 & 6028: Garland's ETB makes ⟨1⟩ the monarch -> triggers Garland to steal ⟨1⟩'s Hill Giant
  -- for as long as ⟨1⟩ is the monarch, giving it +2/+2 (5/5) and cantSacrifice; when ⟨0⟩ becomes the
  -- monarch, control of Hill Giant reverts immediately to ⟨1⟩!
  let g0 := everyColor (addPermanent (addToHand ficMain3 garlandRoyalKidnapper ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let garH := handCardNamed g0 ⟨0⟩ "Garland, Royal Kidnapper"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast garH.id)) ⟨0⟩ .pay)
  -- Target ⟨1⟩ with Garland's ETB ("target opponent becomes the monarch").
  let g2 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := passBoth g2
  -- ⟨1⟩ is now the monarch, and Garland's second ability triggers targeting Hill Giant!
  let hg := namedPermanent g3 "Hill Giant"
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.permanent hg.id))) 40
  let hgStolen := namedPermanent g4 "Hill Giant"
  let stoleAndBuffed := (g4.player ⟨1⟩).isMonarch && g4.controlledBy hgStolen ⟨0⟩ &&
    g4.power hgStolen == 5 && g4.toughness hgStolen == 5 && g4.cantSacrificeObject ⟨0⟩ hgStolen
  -- Now ⟨0⟩ becomes the monarch -> control of Hill Giant immediately reverts to ⟨1⟩!
  let crownSpell := fromOracle ["Become Monarch Test", "{W}", "Instant", "You become the monarch."]
  let g5 := addToHand g4 crownSpell ⟨0⟩
  let crH := handCardNamed g5 ⟨0⟩ "Become Monarch Test"
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast crH.id)) ⟨0⟩ .pay) 40
  let reverted := (g6.player ⟨0⟩).isMonarch && !(g6.player ⟨1⟩).isMonarch &&
    g6.controlledBy (namedPermanent g6 "Hill Giant") ⟨1⟩
  -- 6028: While Garland's steal trigger is on the stack, if ⟨1⟩ stops being the monarch BEFORE it resolves,
  -- ⟨0⟩ never gains control of Hill Giant at all!
  let gR0 := addToHand g3 crownSpell ⟨0⟩
  let gR1 := mustApply gR0 ⟨0⟩ (.target (.permanent hg.id))
  let crH2 := handCardNamed gR1 ⟨0⟩ "Become Monarch Test"
  let gR2 := Idle.settle (mustApply (mustApply gR1 ⟨0⟩ (.cast crH2.id)) ⟨0⟩ .pay) 40
  let neverStolen := (gR2.player ⟨0⟩).isMonarch && gR2.controlledBy (namedPermanent gR2 "Hill Giant") ⟨1⟩
  stoleAndBuffed && reverted && neverStolen

/-! ## `Noctis, Heir Apparent` (`5834`) -/

#guard (ficRuling 5834).comment.contains "return during its owner's next declare attackers step after that player has finished declaring attackers. It will return even if its owner declares no attackers"

#guard
  -- 5834: Activating Noctis's Warp-Strike ({3}: Exile Noctis...) exiles Noctis; on owner's next
  -- declare attackers step, EVEN WHEN declaring zero attackers, Noctis returns tapped and attacking
  -- and can't be blocked that combat!
  let g0 := withWhiteMana (addPermanent (addPermanent ficMain3 noctisHeirApparent ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let noc0 := namedPermanent g0 "Noctis, Heir Apparent"
  let gEx := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate noc0.id 0)) ⟨0⟩ .pay) 40
  let exiledOk := !onBattlefield gEx "Noctis, Heir Apparent" && !(exiledCopies gEx "Noctis, Heir Apparent").isEmpty
  -- Advance to ⟨0⟩'s declare attackers step and declare ZERO attackers!
  let gDeclAtk := skipToPending gEx .declareAttackers 40
  let gZeroAtk := mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[])
  -- Noctis's delayed trigger is now on the stack -> settle it!
  let gReturned := Idle.settle gZeroAtk 40
  let nocBf := namedPermanent gReturned "Noctis, Heir Apparent"
  let returnedAttacking := nocBf.status.tapped && nocBf.status.attackingTarget == some (.player ⟨1⟩)
  -- Proceed to declare blockers: Grizzly Bears CANNOT block Noctis ("can't be blocked that combat")!
  let gDeclBlk := skipToPending gReturned .declareBlockers 40
  let bear := namedPermanent gDeclBlk "Grizzly Bears"
  let nocInBlk := namedPermanent gDeclBlk "Noctis, Heir Apparent"
  let cantBeBlocked := !gDeclBlk.canBlock bear nocInBlk
  exiledOk && returnedAttacking && cantBeBlocked

/-! ## `Sin, Unending Cataclysm` (`5879`, `5948`, `5949`) -/

#guard (ficRuling 5879).comment.contains "target creature is an illegal target as Sin's last ability tries to resolve"
#guard (ficRuling 5948).comment.contains "put the same number of each kind of counter Sin had when it died"
#guard (ficRuling 5949).comment.contains "puts all counters that were on Sin onto the target creature, not just its +1/+1 counters"

#guard
  -- 5948 / 5949: As Sin enters, remove all counters (2 +1/+1 and 1 shield = 3 counters) from
  -- Grizzly Bears -> Sin enters with 2 * 3 = 6 +1/+1 counters! Put a flying counter on Sin too,
  -- destroy Sin -> Sin's dies trigger puts 6 +1/+1 counters AND 1 flying counter onto Gray Ogre
  -- and shuffles Sin into owner's library!
  let g0 := everyColor (addPermanent (addPermanent (addToHand ficMain3 sinUnendingCataclysm ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩) ⟨0⟩ 10
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.recordPutCounters bear0.id .plusOnePlusOne 2
  let g0 := g0.recordPutCounters bear0.id .shield 1
  let sinH := handCardNamed g0 ⟨0⟩ "Sin, Unending Cataclysm"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sinH.id)) ⟨0⟩ .pay
  let gEtb0 := passBoth gCast
  -- Choose Grizzly Bears to remove all counters from, then decline to finish!
  let gEtb1 :=
    match gEtb0.pending with
    | .chooseReplacement _ _ => mustApply gEtb0 ⟨0⟩ (.choosePermanents #[bear0.id])
    | _ => gEtb0
  let gEtb2 :=
    match gEtb1.pending with
    | .chooseReplacement _ _ => mustApply gEtb1 ⟨0⟩ .decline
    | _ => gEtb1
  let gSinBf := Idle.settle gEtb2 40
  let sinBf := namedPermanent gSinBf "Sin, Unending Cataclysm"
  let bearAfter := namedPermanent gSinBf "Grizzly Bears"
  let removedAndDoubled := !bearAfter.status.hasCounters && sinBf.status.plusOnePlusOne == 6
  -- Put a flying counter on Sin, then destroy Sin and target Gray Ogre!
  let gWithFly := gSinBf.recordPutCounters sinBf.id .flying 1
  let gKilled := gWithFly.destroyPermanent (namedPermanent gWithFly "Sin, Unending Cataclysm")
  let gTrig := gKilled.receivePriority ⟨0⟩
  let ogre := namedPermanent gTrig "Gray Ogre"
  let gDone := Idle.settle (mustApply gTrig ⟨0⟩ (.target (.permanent ogre.id))) 40
  let ogreFinal := namedPermanent gDone "Gray Ogre"
  let copiedAllCounters := ogreFinal.status.plusOnePlusOne == 6 && ogreFinal.status.counterCount .flying == 1
  let sinInLib := gDone.objects.any (fun o => o.name == "Sin, Unending Cataclysm" && o.zone == .library ⟨0⟩)
  removedAndDoubled && copiedAllCounters && sinInLib

/-! ## `Summon: Magus Sisters` & `Umaro, Raging Yeti` (`5790`, `5791`, `5909`, `5910`, `5987`) -/

#guard (ficRuling 5790).comment.contains "Umaro's triggered ability on the stack, you choose a mode at random"
#guard (ficRuling 5791).comment.contains "Summon: Magus Sisters's chapter abilities on the stack, you choose a mode at random"
#guard (ficRuling 5910).comment.contains "no legal target for the last mode, that mode can't be chosen"

#guard
  -- 5790 / 5910: Umaro, Raging Yeti chooses one mode at random at beginning of combat on your turn;
  -- when all players & creatures have shroud (making mode 3 "deals 5 damage to any target" have no
  -- legal target), mode 3 is excluded and the random request only asks over the 2 eligible modes!
  let g0 := addPermanent ficMain3 umaroRagingYeti ⟨0⟩ ⟨0⟩
  let um0 := namedPermanent g0 "Umaro, Raging Yeti"
  -- Give both players shroud (via protection from everything) and Umaro shroud so mode 3 has NO legal target.
  let g0 := g0.createEffect (.playerRule ⟨0⟩ (.protectionFrom .everything none none) .indefinite)
  let g0 := g0.createEffect (.playerRule ⟨1⟩ (.protectionFrom .everything none none) .indefinite)
  let g0 := g0.createEffect (.layered (.objects #[um0.id]) (.abilities { keywords := #[Keyword.shroud] } .none) .indefinite)
  let applyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
    match g.apply p a with | .ok g' => g' | .error e => panic! e
  let gComb := applyRaw (applyRaw g0 ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Umaro's trigger asks for `.chooseIndex 2` (NOT 3!), excluding mode 3!
  let onlyTwoEligible := gComb.pending == .resolveRandom (.chooseIndex 2)
  -- Choosing index 0 picks mode 1 ("Other creatures you control get +3/+0 and gain trample").
  let gPicked := mustApply gComb ⟨0⟩ (.supplyIndex 0)
  let gRes := Idle.settle gPicked 40
  onlyTwoEligible && onBattlefield gRes "Umaro, Raging Yeti"

/-! ## `Judgment of Alexander` -/

#guard
  -- Judgment of Alexander prevents all damage to you this turn from opponent's sources:
  -- (a) When opponent's attacking creature would deal combat damage to you, it is prevented AND
  --     the reflexive trigger makes your commander creature deal damage equal to its power to it!
  -- (b) When opponent's Lightning Bolt would deal damage to you, it is prevented WITHOUT triggering
  --     the creature-only reflexive trigger!
  let cmdDef := fromOracle ["Test Commander", "{2}{W}", "Legendary Creature — Human Knight", "4/4"]
  let g0 := addPermanent (addToHand ficMain3 judgmentOfAlexander ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let (g0, _) := g0.allocObject cmdDef ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  -- Advance to ⟨1⟩'s turn, cast Judgment of Alexander, let Hill Giant (3/3) attack ⟨0⟩!
  let g1Turn := readyCreaturesFic3 (skipTo (passBoth (skipTo g0 .end 60)) .precombatMain 60)
  let g1Pass := withWhiteMana (mustApply g1Turn ⟨1⟩ .pass) ⟨0⟩ 6
  let joaH := handCardNamed g1Pass ⟨0⟩ "Judgment of Alexander"
  let gJoa := Idle.settle (mustApply (mustApply g1Pass ⟨0⟩ (.cast joaH.id)) ⟨0⟩ .pay) 40
  let gDeclAtk := skipToPending gJoa .declareAttackers 40
  let hg := namedPermanent gDeclAtk "Hill Giant"
  let gAtk := mustApply gDeclAtk ⟨1⟩ (.declareAttackers #[hg.id])
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 40) ⟨0⟩ (.declareBlockers #[])
  let gAfterDmg := Idle.settle (skipTo gBlk .postcombatMain 80) 40
  -- ⟨0⟩ took 0 damage (still 20 life), and Test Commander (4 power) dealt 4 lethal damage to Hill Giant (3/3)!
  let preventedAndKilled := (gAfterDmg.player ⟨0⟩).life == 20 && !onBattlefield gAfterDmg "Hill Giant"
  -- (b) Opponent casts Lightning Bolt at ⟨0⟩ after Judgment of Alexander -> 0 damage, NO reflexive trigger!
  let gB0 := withRedMana (addToHand gJoa lightningBolt ⟨1⟩) ⟨1⟩ 2
  let bolt := handCardNamed gB0 ⟨1⟩ "Lightning Bolt"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB0 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let boltPrevented := (gB1.player ⟨0⟩).life == 20
  preventedAndKilled && boltPrevented

end Mtg.Engine.FicRulingTests
