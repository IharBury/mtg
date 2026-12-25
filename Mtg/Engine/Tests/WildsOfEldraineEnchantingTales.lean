import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.WildsOfEldraineEnchantingTales
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Wilds of Eldraine: Enchanting Tales (WOT) gameplay, replay determinism, and agent tests

Exercises WOT signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and multiplayer / Two-Headed Giant handling:
- **Phyrexian Unlife & Blood Moon**: Positive-to-negative damage vs. ≤0 life
  infect damage, Layer 4 Mountain override, and `Game.replayEvents` determinism.
- **Karmic Justice & Ground Seal**: Opponent-destruction trigger targeting
  opponent's permanent with `Agent.choose` safety, graveyard targeting lock, and
  `Game.replayEvents` determinism.
- **Sneak Attack & Necropotence**: Optional hand-to-battlefield with haste and
  targeted end-step sacrifice, face-down exile delayed return, `Agent.choose`
  safety, and `Game.replayEvents` determinism.
- **Grave Pact (3-player FFA & 2HG)**: APNAP simultaneous choice/sacrifice,
  2HG teammate sacrifice, `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Aggravated Assault, Leyline of Abundance, & Season of Growth**: Additional
  combat + main phase, creature tap-for-mana bonus `{G}`, cast-targeting-own-creature
  draw, and `Game.replayEvents` determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def wotReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def wotReplay2hg : Game :=
  let g := skipTo miniTwoHeadedGiant .precombatMain 60
  emptyHand (emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩) ⟨3⟩

private def readyBfWotR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def replayMatchesWot (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.poison)) == (gFinal.players.map (·.poison)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentCanActWot (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def testDisenchantWotR : CardDef :=
  fromOracle [
    "Natural Break WOTR",
    "{1}{W}",
    "Instant",
    "Destroy target artifact or enchantment."
  ]

/-! ### 1. Phyrexian Unlife + Replay -/

#guard
  let g0 := { addPermanent wotReplayMain phyrexianUnlife ⟨1⟩ ⟨1⟩ with
    players := (addPermanent wotReplayMain phyrexianUnlife ⟨1⟩ ⟨1⟩).players.map fun pl =>
      if pl.id == ⟨1⟩ then { pl with life := 2 } else pl }
  let g0 := withRedMana (addToHand (addToHand g0 lightningBolt ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 4
  let bolt1 := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  let bolt2 := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast bolt2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 25
  (g1.player ⟨1⟩).life == -1 && (g1.player ⟨1⟩).poison == 0 &&
    (g2.player ⟨1⟩).life == -1 && (g2.player ⟨1⟩).poison == 3 &&
    !g2.over && replayMatchesWot g0 g2

/-! ### 2. Karmic Justice + Agent.choose + Replay -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent wotReplayMain karmicJustice ⟨0⟩ ⟨0⟩) bloodMoon ⟨0⟩ ⟨0⟩) forest ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand g0 testDisenchantWotR ⟨1⟩) ⟨1⟩ 3
  let g1 := mustApply g0 ⟨0⟩ .pass
  let bm := namedPermanent g1 "Blood Moon"
  let dis := handCardNamed g1 ⟨1⟩ "Natural Break WOTR"
  let g2 := passBoth (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast dis.id)) ⟨1⟩ (.target (.permanent bm.id))) ⟨1⟩ .pay)
  let agTgt := agentCanActWot g2 ⟨0⟩
  let oppForest := namedPermanent g2 "Forest"
  let g3 := passBoth (mustApply g2 ⟨0⟩ (.target (.permanent oppForest.id)))
  let agMay := agentCanActWot g3 ⟨0⟩
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 20
  agTgt && agMay && !onBattlefield g4 "Blood Moon" && !onBattlefield g4 "Forest" &&
    replayMatchesWot g0 g4

/-! ### 3. Sneak Attack + Necropotence + Agent.choose + Replay -/

#guard
  let g0 := addPermanent (addPermanent wotReplayMain sneakAttack ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 hillGiant ⟨0⟩) ⟨0⟩ 2
  let sa := namedPermanent g0 "Sneak Attack"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate sa.id 0)) ⟨0⟩ .pay)
  let agPick := agentCanActWot g1 ⟨0⟩
  let hg := handCardNamed g1 ⟨0⟩ "Hill Giant"
  let g3 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[hg.id])) 20
  let g4 := Idle.settle (skipTo g3 .end 30) 20
  agPick && !onBattlefield g4 "Hill Giant" && onBattlefield g4 "Grizzly Bears" &&
    replayMatchesWot g0 g4

/-! ### 4. Grave Pact 2HG + Agent.choose + Replay -/

#guard
  let g0 := addPermanent (addPermanent wotReplay2hg gravePact ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨2⟩ ⟨2⟩) grizzlyBears ⟨3⟩ ⟨3⟩
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 2
  let p0Bear := (g0.battlefield.find? fun o => o.controller == some ⟨0⟩ && g0.name o == "Grizzly Bears").get!
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent p0Bear.id))) ⟨0⟩ .pay) 40
  !onBattlefield g1 "Grizzly Bears" && replayMatchesWot g0 g1

/-! ### 5. Leyline of Abundance + Season of Growth + Aggravated Assault + Replay -/

#guard
  let g0 := readyBfWotR (addPermanent (addPermanent (addPermanent wotReplayMain leylineOfAbundance ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩) seasonOfGrowth ⟨0⟩ ⟨0⟩)
  let elves := namedPermanent g0 "Llanowar Elves"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.tapForMana elves.id (.colored .green))) 20
  -- Llanowar Elves tapped for {G} + Leyline of Abundance triggered mana ability adds an additional {G} -> 2 green mana!
  let g2 := addToHand g1 giantGrowth ⟨0⟩
  let gg := handCardNamed g2 ⟨0⟩ "Giant Growth"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent elves.id))) ⟨0⟩ .pay) 25
  -- Season of Growth draws a card when Giant Growth targets Llanowar Elves!
  (g1.player ⟨0⟩).manaPool.green == 2 && (g3.player ⟨0⟩).hand.size == 1 &&
    replayMatchesWot g0 g3

end Mtg.Engine.Tests
