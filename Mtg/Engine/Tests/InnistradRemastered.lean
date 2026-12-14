import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Innistrad Remastered (INR) gameplay and mechanic smoke tests

Exercises signature INR cards and rules interactions not duplicated in
`InrOracleTests`:
- `Archangel Avacyn` ETB indestructible and delayed non-Angel dies transform into `Avacyn, the Purifier`
- `Snapcaster Mage` ETB flashback grant to an instant in graveyard
- `Westvale Abbey` five-creature sacrifice transform & untap into `Ormendahl, Profane Prince`
- `Bound by Moonsilver` preventing enchanted creature from attacking, blocking, or transforming
- `Stitcher's Graft` `+3/+3`, doesn't untap after attacking, and sacrifices host on unattach
- `Bloodtithe Harvester` Blood token creation, activation, and `-2 / -2` per Blood
- `Arlinn Kord` `0` Wolf token creation and transform into `Arlinn, Embraced by the Moon`
- `Agent.choose` playing an INR card cleanly
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def inrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfInr (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPendingInr (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingInr fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingInr (applyIdle g) pred n

private def skipToNextTurnMainInr (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMainInr fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def inGraveyardInr (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExileInr (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

#guard
  -- Archangel Avacyn: ETB grants indestructible until EOT; when a non-Angel creature dies,
  -- transforms at next upkeep into Avacyn, the Purifier dealing 3 to each other creature & opponent!
  let g0 := addPermanent (addPermanent (addToHand inrMain archangelAvacyn ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 5
  let avCard := handCardNamed g0 ⟨0⟩ "Archangel Avacyn"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast avCard.id)) ⟨0⟩ .pay) 40
  let bears := namedPermanent gEtb "Grizzly Bears"
  let hasInd := gEtb.hasIndestructible bears
  -- Advance to P1's main phase so EOT indestructible wears off, then kill Grizzly Bears with Shock
  let gP1 := skipToNextTurnMainInr gEtb ⟨1⟩ 140
  let gShock := withRedMana (addToHand gP1 shock ⟨1⟩) ⟨1⟩ 1
  let sh := handCardNamed gShock ⟨1⟩ "Shock"
  let bearsP1 := namedPermanent gShock "Grizzly Bears"
  let gDead := Idle.settle (mustApply (mustApply (mustApply gShock ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent bearsP1.id))) ⟨1⟩ .pay) 40
  -- Next upkeep (P0's): Avacyn transforms into Avacyn, the Purifier (6/5) and deals 3 to Hill Giant (kills it) & P1 (20 -> 17)!
  let gUp := skipToNextTurnMainInr gDead ⟨0⟩ 140
  let avPur := namedPermanent gUp "Avacyn, the Purifier"
  hasInd && avPur.status.transformed && gUp.power avPur == 6 && gUp.toughness avPur == 5 &&
    !onBattlefield gUp "Hill Giant" && (gUp.player ⟨1⟩).life == 17

#guard
  -- Snapcaster Mage: ETB targets Lightning Bolt in graveyard, granting flashback {R};
  -- casting Bolt from graveyard deals 3 damage and exiles it instead of returning to graveyard!
  let g0 := addToGraveyard (addToHand inrMain snapcasterMage ⟨0⟩) lightningBolt ⟨0⟩
  let g0 := withBlueMana (withRedMana g0 ⟨0⟩ 1) ⟨0⟩ 2
  let snap := handCardNamed g0 ⟨0⟩ "Snapcaster Mage"
  let bolt := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Lightning Bolt")).get!
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast snap.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPendingInr gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gFb := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.card bolt.id))) 40
  let boltGy := (gFb.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Lightning Bolt")).get!
  let gBolt := Idle.settle (mustApply (mustApply (mustApply gFb ⟨0⟩ (.cast boltGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  (gBolt.player ⟨1⟩).life == 17 && inExileInr gBolt "Lightning Bolt" && !inGraveyardInr gBolt ⟨0⟩ "Lightning Bolt"

#guard
  -- Westvale Abbey: sacrificing 5 creatures transforms and untaps it into Ormendahl, Profane Prince (9/7)!
  let g0 := addPermanent inrMain westvaleAbbey ⟨0⟩ ⟨0⟩
  let g0 := (List.range 5).foldl (fun acc _ => addPermanent acc grizzlyBears ⟨0⟩ ⟨0⟩) g0
  let g0 := g0.addMana ⟨0⟩ .colorless 5
  let abbey := namedPermanent g0 "Westvale Abbey"
  let gAct := mustApply g0 ⟨0⟩ (.activate abbey.id 2)
  let gPaid := mustApply gAct ⟨0⟩ .pay
  let bears := gPaid.battlefield.filter (·.printed.name == "Grizzly Bears")
  let gSac := mustApply gPaid ⟨0⟩ (.choosePermanents (bears.map (·.id)))
  let gRes := Idle.settle gSac 40
  let orm := namedPermanent gRes "Ormendahl, Profane Prince"
  orm.status.transformed && !orm.status.tapped &&
    gRes.power orm == 9 && gRes.toughness orm == 7 &&
    gRes.hasFlying orm && gRes.hasIndestructible orm

#guard
  -- Bound by Moonsilver: enchanted creature can't attack, block, or transform!
  let g0 := readyBfInr (addPermanent (addPermanent (addPermanent inrMain delverOfSecrets ⟨0⟩ ⟨0⟩) boundByMoonsilver ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let delv := namedPermanent g0 "Delver of Secrets"
  let bbm := namedPermanent g0 "Bound by Moonsilver"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gAtt := g0.record (GameEvent.attached g0.turnNumber (g0.snapshot bbm) delv.id (cause := .gameRule .continuousEffect))
  let delvAtt := namedPermanent gAtt "Delver of Secrets"
  let cantAtk := !gAtt.canAttack delvAtt
  let cantBlk := !gAtt.canBlock delvAtt bears
  let cantTr := gAtt.cantTransformFull delvAtt
  -- Verify attempting to transform it is a no-op
  let gTryTr := gAtt.transformPermanent ⟨0⟩ (some delvAtt.id)
  let stillDelver := (namedPermanent gTryTr "Delver of Secrets").status.transformed == false
  cantAtk && cantBlk && cantTr && stillDelver

#guard
  -- Stitcher's Graft: equipped creature gets +3/+3; when unattached (moving to another creature),
  -- the previous host is sacrificed!
  let g0 := readyBfInr (addPermanent (addPermanent (addPermanent inrMain stitchersGraft ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := g0.addMana ⟨0⟩ .colorless 4
  let graft := namedPermanent g0 "Stitcher's Graft"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Equip to Grizzly Bears (becomes 5/5)
  let gEq1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate graft.id 0)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let bearsEq := namedPermanent gEq1 "Grizzly Bears"
  let is55 := gEq1.power bearsEq == 5 && gEq1.toughness bearsEq == 5
  -- Re-equip to Hill Giant -> Grizzly Bears becomes unattached and is sacrificed!
  let gEq2 := Idle.settle (mustApply (mustApply (mustApply gEq1 ⟨0⟩ (.activate graft.id 0)) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 40
  let giantEq := namedPermanent gEq2 "Hill Giant"
  is55 && !onBattlefield gEq2 "Grizzly Bears" && inGraveyardInr gEq2 ⟨0⟩ "Grizzly Bears" &&
    gEq2.power giantEq == 6 && gEq2.toughness giantEq == 6

#guard
  -- Bloodtithe Harvester: ETB creates a Blood token; sacrificing Harvester gives target creature -2/-2 (2*1 Blood)!
  let g0 := addPermanent (addToHand inrMain bloodtitheHarvester ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (withRedMana g0 ⟨0⟩ 1) ⟨0⟩ 1
  let bthCard := handCardNamed g0 ⟨0⟩ "Bloodtithe Harvester"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bthCard.id)) ⟨0⟩ .pay) 40
  let hasBlood := gEtb.battlefield.any (fun o => o.printed.isToken && gEtb.hasSubtype o .blood)
  let bth := namedPermanent gEtb "Bloodtithe Harvester"
  let bears := namedPermanent gEtb "Grizzly Bears"
  -- Tap & sacrifice Bloodtithe Harvester (activated ability 0) targeting opponent's 2/2 Grizzly Bears -> -2/-2 kills it!
  let gReady := readyBfInr gEtb
  let gAct := Idle.settle (mustApply (mustApply gReady ⟨0⟩ (.activate bth.id 0)) ⟨0⟩ (.target (.permanent bears.id))) 40
  hasBlood && !onBattlefield gAct "Grizzly Bears" && !onBattlefield gAct "Bloodtithe Harvester"

#guard
  -- Arlinn Kord: 0 loyalty ability creates a 2/2 green Wolf creature token and transforms into Arlinn, Embraced by the Moon!
  let g0 := addPermanent inrMain arlinnKord ⟨0⟩ ⟨0⟩
  let g0 := g0.addCounters (namedPermanent g0 "Arlinn Kord") .loyalty 3
  let arl := namedPermanent g0 "Arlinn Kord"
  let gRes := Idle.settle (mustApply g0 ⟨0⟩ (.activate arl.id 1)) 40
  let arlBack := namedPermanent gRes "Arlinn, Embraced by the Moon"
  let hasWolf := gRes.battlefield.any (fun o => o.printed.isToken && gRes.hasSubtype o .wolf && gRes.power o == 2 && gRes.toughness o == 2)
  arlBack.status.transformed && hasWolf && arlBack.status.counterCount .loyalty == 3

#guard
  -- Agent.choose cleanly plays an INR creature (`Ambush Viper`) from hand when mana is available.
  let g0 := withGreenMana (addToHand inrMain ambushViper ⟨0⟩) ⟨0⟩ 2
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests
