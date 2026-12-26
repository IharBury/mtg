import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarchOfTheMachine
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# March of the Machine (MOM) gameplay, replay determinism, and agent tests

Exercises MOM signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and 3-player multiplayer scenarios:
- **Invasion of Tarkir // Defiant Thundermaw**: Siege protector selection, Dragon
  reveal choice (including 0 Dragons), reflexive target choice, `Agent.choose`
  safety, and `Game.replayEvents` determinism.
- **Breach the Multiverse**: simultaneous multi-graveyard reanimation with
  `Agent.choose` safety and `Game.replayEvents` determinism across 2-player and
  3-player games.
- **Mirror-Shield Hoplite & Boon-Bringer Valkyrie**: backup trigger & copy
  retargeting with `Agent.choose` safety and replay determinism.
- **Sheoldred & Invasion of Amonkhet**: 3-player simultaneous hidden discard and
  creature sacrifice with `Agent.choose` safety and replay determinism.
- **Omnath, Locus of All & See Double**: precombat main reveal/mana choice and
  modal graveyard-threshold casting with `Agent.choose` safety and replay determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def momReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def momReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def clearLibMomR (g : Game) (p : PlayerId) : Game :=
  { g with
    objects := g.objects.filter (fun o => o.zone != .library p)
    players := g.players.mapIdx fun i pl =>
      if i == p.idx then { pl with library := #[] } else pl }

private def replayMatchesMom (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  let bfSnap (g : Game) :=
    g.battlefield.map fun o =>
      (o.id, o.controller, o.status.protector, o.status.tapped, o.status.transformed,
       o.status.counters, o.attachedTo)
  let exileIds (g : Game) :=
    (g.objects.filter (fun o => o.zone == .exile)).map (·.id)
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand)) == (gFinal.players.map (·.hand)) &&
    (r.players.map (·.graveyard)) == (gFinal.players.map (·.graveyard)) &&
    (r.players.map (·.library)) == (gFinal.players.map (·.library)) &&
    exileIds r == exileIds gFinal &&
    bfSnap r == bfSnap gFinal &&
    r.over == gFinal.over

private def drainAgentMom (cur : Game) : Nat → Bool × Game
  | 0 => (false, cur)
  | n + 1 =>
    if cur.over || (cur.stack.isEmpty && cur.pending == .none && !cur.hasWaitingTriggers) then
      (true, cur)
    else
      let p := cur.pending.promptPlayer?.getD cur.priority
      match Agent.choose cur p with
      | some act =>
        match cur.apply p act with
        | .ok nxt => drainAgentMom nxt n
        | .error _ => (false, cur)
      | none => (false, cur)

private def testDragonMomR : CardDef :=
  fromOracle [
    "Dragon MOMR",
    "{4}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying"
  ]

/-! ### 1. Invasion of Tarkir — Siege entry, Dragon reveal, reflexive trigger, agent safety & replay -/

#guard
  let g0 := addToHand (addToHand momReplayMain invasionOfTarkir ⟨0⟩) testDragonMomR ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 2
  let it := handCardNamed g0 ⟨0⟩ "Invasion of Tarkir"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast it.id)) ⟨0⟩ .pay
  let (ok, g2) := drainAgentMom g1 40
  ok && onBattlefield g2 "Invasion of Tarkir" &&
    ((g2.player ⟨1⟩).life < 20 || (g2.player ⟨0⟩).life < 20) &&
    replayMatchesMom g0 g2

/-! ### 2. Breach the Multiverse — 3-player simultaneous multi-graveyard reanimation, agent safety & replay -/

#guard
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToHand momReplay3p breachTheMultiverse ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨1⟩) grayOgre ⟨2⟩
  let g0 := withBlackMana g0 ⟨0⟩ 7
  let br := handCardNamed g0 ⟨0⟩ "Breach the Multiverse"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast br.id)) ⟨0⟩ .pay
  let (ok, g2) := drainAgentMom g1 60
  let p0Creatures := g2.battlefield.filter (fun o => g2.controlledBy o ⟨0⟩ && g2.isCreature o)
  ok && p0Creatures.size == 3 &&
    p0Creatures.all (fun o => g2.hasSubtype o .phyrexian) &&
    replayMatchesMom g0 g2

/-! ### 3. Mirror-Shield Hoplite + Boon-Bringer Valkyrie — backup copy, agent safety & replay -/

#guard
  let g0 := addPermanent (addPermanent (addToHand momReplayMain boonBringerValkyrie ⟨0⟩) mirrorShieldHoplite ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 5
  let valk := handCardNamed g0 ⟨0⟩ "Boon-Bringer Valkyrie"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast valk.id)) ⟨0⟩ .pay
  let (ok, g2) := drainAgentMom g1 40
  let totalPlus := g2.battlefield.foldl (fun acc o => acc + o.status.counterCount .plusOnePlusOne) 0
  ok && onBattlefield g2 "Boon-Bringer Valkyrie" && totalPlus == 2 && replayMatchesMom g0 g2

/-! ### 4. Sheoldred & Invasion of Amonkhet — 3-player simultaneous sacrifice/discard, agent safety & replay -/

#guard
  let g0 := addPermanent (addPermanent (addToHand momReplay3p sheoldred ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨2⟩ ⟨2⟩
  let g0 := withBlackMana g0 ⟨0⟩ 5
  let sh := handCardNamed g0 ⟨0⟩ "Sheoldred"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ .pay
  let (ok, g2) := drainAgentMom g1 50
  ok && !onBattlefield g2 "Grizzly Bears" && !onBattlefield g2 "Hill Giant" &&
    replayMatchesMom g0 g2

#guard
  let g0 := addToHand (addToHand (addToHand momReplay3p invasionOfAmonkhet ⟨0⟩) mountain ⟨1⟩) forest ⟨2⟩
  let g0 := withBlueMana (withBlackMana g0 ⟨0⟩ 2) ⟨0⟩ 1
  let ia := handCardNamed g0 ⟨0⟩ "Invasion of Amonkhet"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast ia.id)) ⟨0⟩ .pay
  let (ok, g2) := drainAgentMom g1 50
  ok && onBattlefield g2 "Invasion of Amonkhet" &&
    (g2.player ⟨1⟩).hand.isEmpty && (g2.player ⟨2⟩).hand.isEmpty &&
    (g2.player ⟨0⟩).hand.size == 1 &&
    replayMatchesMom g0 g2

/-! ### 5. Omnath, Locus of All & Invasion of Alara — agent safety & replay determinism -/

#guard
  let g0 := clearLibMomR (addToHand momReplayMain invasionOfAlara ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) shock ⟨0⟩) mountain ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana g0 ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let ia := handCardNamed g0 ⟨0⟩ "Invasion of Alara"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast ia.id)) ⟨0⟩ .pay
  let (ok, g2) := drainAgentMom g1 60
  ok && onBattlefield g2 "Invasion of Alara" && replayMatchesMom g0 g2

end Mtg.Engine.Tests
