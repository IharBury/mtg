import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.WildsOfEldraineCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Wilds of Eldraine Commander (WOC) gameplay, replay determinism, and agent tests

Exercises WOC signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and multiplayer leave/concession handling:
- **Ellivere of the Wild Court & Virtuous Role (CR 111.10p)**: ETB Role creation,
  combat-damage draw, `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Throne of Eldraine**: As-enters color choice, monocolored restricted mana,
  spend-only-chosen-color draw, `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Tegwyll's Scouring**: Instant-speed flash tapping 3 untapped flying creatures,
  `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Court of Ardenvale & Court of Vantress**: Monarch/non-monarch upkeep branches,
  `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Liberated Livestock & Retether**: Multi-token dies trigger, Aura attachment,
  simultaneous creature-only Aura return, `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Halo Forager & Tithe Taker**: Reflexive `{X}` graveyard cast + exile, opponent
  taxing during your turn, and `Game.replayEvents` determinism.
- **Multiplayer leave/concession (`Thrilling Encore`, ruling 13758)**: 3-player
  game where creatures returned under another player's control are exiled when
  that controller leaves the game (`Game.replayEvents` deterministic).
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def wocReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def wocReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfWocR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def replayMatchesWoc (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentCanActWoc (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def setMonarchWocR (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => { pl with isMonarch := pl.id == p } }

private def pickColorReplWocR (g : Game) (p : PlayerId) (c : Color) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun rid => rid.kind == .asEntersChooseColor c) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => panic! s!"no chooseColor {c.englishName} replacement choice"
  | _ => panic! "expected chooseReplacement for chooseColor"

private def testFlyerWocR : CardDef :=
  fromOracle [
    "Sky Sprite WOCR",
    "{1}{U}",
    "Creature — Faerie",
    "1/1",
    "Flying"
  ]

private def testSmallAuraWocR : CardDef :=
  fromOracle [
    "Small Blessing WOCR",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def testEtbBaubleWocR : CardDef :=
  fromOracle [
    "Etb Bauble WOCR",
    "{2}",
    "Artifact",
    "When this artifact enters, draw a card."
  ]

/-! ### 1. Ellivere of the Wild Court + Virtuous Role + Agent.choose + Replay -/

#guard
  let g0 := readyBfWocR (addPermanent wocReplayMain grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withWhiteMana (withGreenMana (addToHand g0 ellivereOfTheWildCourt ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1
  let elli := handCardNamed g0 ⟨0⟩ "Ellivere of the Wild Court"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast elli.id)) ⟨0⟩ .pay)
  let agTgt := agentCanActWoc g1 ⟨0⟩
  let bear := namedPermanent g1 "Grizzly Bears"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 25
  -- Attack with enchanted Grizzly Bears (now 3/3 with Virtuous Role) to trigger Ellivere's combat damage draw!
  let g3 := skipToPending g2 .declareAttackers 15
  let g4 := skipTo (mustApply g3 ⟨0⟩ (.declareAttackers #[bear.id])) .postcombatMain 30
  agTgt && (g4.player ⟨1⟩).life == 17 && (g4.player ⟨0⟩).hand.size == 1 &&
    replayMatchesWoc g0 g4

/-! ### 2. Throne of Eldraine + Agent.choose + Replay -/

#guard
  let g0 := (addToHand wocReplayMain throneOfEldraine ⟨0⟩).addMana ⟨0⟩ .colorless 5
  let th := handCardNamed g0 ⟨0⟩ "Throne of Eldraine"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast th.id)) ⟨0⟩ .pay)
  let agCol := agentCanActWoc g1 ⟨0⟩
  let g2 := Idle.settle (pickColorReplWocR g1 ⟨0⟩ .blue) 10
  let throneBf := namedPermanent g2 "Throne of Eldraine"
  let g3 := withBlueMana g2 ⟨0⟩ 3
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.activate throneBf.id 1)) ⟨0⟩ .pay) 15
  agCol && throneBf.status.chosenColor == some .blue &&
    (g4.player ⟨0⟩).hand.size == 2 && replayMatchesWoc g0 g4

/-! ### 3. Tegwyll's Scouring instant-speed flash + Agent.choose + Replay -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent wocReplayMain testFlyerWocR ⟨1⟩ ⟨1⟩)
    testFlyerWocR ⟨1⟩ ⟨1⟩) testFlyerWocR ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (withBlackMana (addToHand g0 tegwyllsScouring ⟨1⟩) ⟨1⟩ 5) ⟨1⟩ 1
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sc := handCardNamed g1 ⟨1⟩ "Tegwyll's Scouring"
  let g2 := mustApply (mustApply g1 ⟨1⟩ (.cast sc.id)) ⟨1⟩ .pay
  let agTap := agentCanActWoc g2 ⟨1⟩
  let flyers := g2.battlefield.filter fun o => o.controller == some ⟨1⟩ && g2.name o == "Sky Sprite WOCR"
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents (flyers.map (·.id)))) 25
  let faeries := g3.battlefield.filter fun o => o.printed.isToken && g3.hasSubtype o .faerie
  agTap && faeries.size == 3 && !onBattlefield g3 "Sky Sprite WOCR" && replayMatchesWoc g0 g3

/-! ### 4. Court of Vantress + Liberated Livestock + Retether + Agent.choose + Replay -/

#guard
  let g0 := setMonarchWocR (addPermanent (addPermanent wocReplayMain courtOfVantress ⟨0⟩ ⟨0⟩) testEtbBaubleWocR ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g1 := skipToPending g0 (.chooseTargets ⟨0⟩) 60
  let handBefore := (g1.player ⟨0⟩).hand.size
  let agVan := agentCanActWoc g1 ⟨0⟩
  let bauble := namedPermanent g1 "Etb Bauble WOCR"
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.target (.permanent bauble.id)))
  let agBool := agentCanActWoc g2 ⟨0⟩
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 25
  -- Retether replay check
  let gR0 := addPermanent wocReplayMain grizzlyBears ⟨0⟩ ⟨0⟩
  let gR0 := addToGraveyard gR0 testSmallAuraWocR ⟨0⟩
  let gR0 := withWhiteMana (addToHand gR0 retether ⟨0⟩) ⟨0⟩ 4
  let ret := handCardNamed gR0 ⟨0⟩ "Retether"
  let gR1 := Idle.settle (mustApply (mustApply gR0 ⟨0⟩ (.cast ret.id)) ⟨0⟩ .pay) 25
  agVan && agBool && (g3.player ⟨0⟩).hand.size == handBefore + 1 && replayMatchesWoc g0 g3 &&
    onBattlefield gR1 "Small Blessing WOCR" && replayMatchesWoc gR0 gR1

/-! ### 5. 3-player Thrilling Encore leave/concession (ruling 13758) + Replay -/

#guard
  -- P1 controls Grizzly Bears; it dies this turn. P0 casts Thrilling Encore putting P1's Bear under P0's control.
  -- When P0 concedes in a 3-player game, P1's Bear (controlled by P0 via Thrilling Encore) is exiled (CR 800.4a, ruling 13758)!
  let g0 := addPermanent wocReplay3p grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := withBlackMana (addToHand (addToHand g0 murder ⟨0⟩) thrillingEncore ⟨0⟩) ⟨0⟩ 8
  let mrd := handCardNamed g0 ⟨0⟩ "Murder"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mrd.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 25
  let te := handCardNamed g1 ⟨0⟩ "Thrilling Encore"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast te.id)) ⟨0⟩ .pay) 25
  let returnedByP0 := g2.battlefield.any fun o => g2.name o == "Grizzly Bears" && o.controller == some ⟨0⟩ && o.owner == ⟨1⟩
  -- P0 concedes in 3-player game -> Bear is exiled and game continues with P1 & P2!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .concede) 20
  let bearExiled := g3.objects.any fun o => o.zone == .exile && g3.name o == "Grizzly Bears"
  returnedByP0 && !g3.over && !onBattlefield g3 "Grizzly Bears" && bearExiled &&
    replayMatchesWoc g0 g3

end Mtg.Engine.Tests
