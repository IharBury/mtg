import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheBrothersWarRetroArtifacts
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# The Brothers' War Retro Artifacts (BRR) gameplay, replay determinism, and agent tests

Exercises BRR signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on every new interactive
prompt, and 3-player multiplayer scenarios:
- **Phyrexian Processor**: `asEntersPayLifePrompt` (`Agent.choose` safety),
  LKI `etbLifePaid` preservation across battlefield departure, and replay
  determinism.
- **Elsewhere Flask**: `ResolutionChoiceKind.basicLandType` (`Agent.choose`
  safety), CR 305.7 basic-land-type override, and replay determinism.
- **Sundering Titan** (3-player multiplayer): `chooseOnePerSubtype` prompt chain
  across three players, `Agent.choose` safety, and replay determinism.
- **Precursor Golem** (3-player multiplayer): cross-player Golem copying,
  copy-order prompt (`Agent.choose` safety), and replay determinism.
- **Caged Sun**: `asEntersChooseColor` (`Agent.choose` safety), triggered mana
  ability without stack, and replay determinism.
- **Semblance Anvil & Phyrexian Revoker**: Imprint & nonland card name prompts
  (`Agent.choose` safety), and replay determinism.
- **Defense Grid** (3-player multiplayer): +{3} cost increase on both opponents'
  turns and +{0} on the active player's own turn.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests

private def brrReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def brrReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def replayMatchesBrr (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.turnNumber == gFinal.turnNumber &&
    r.over == gFinal.over

private def agentCanActBrr (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def stepToChoiceBrrR (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ => g
    | _ => stepToChoiceBrrR (applyIdle g) n

private def payIfNeededBrrR (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .activateManaAbilities _ => mustApply g p .pay
  | _ => g

/-! ### 1. Phyrexian Processor — Agent safety & replay determinism (including LKI) -/

#guard
  let g0 := withGreenMana (addToHand brrReplayMain phyrexianProcessor ⟨0⟩) ⟨0⟩ 8
  let pp := handCardNamed g0 ⟨0⟩ "Phyrexian Processor"
  let gPrompt := stepToChoiceBrrR (mustApply (mustApply g0 ⟨0⟩ (.cast pp.id)) ⟨0⟩ .pay) 20
  let agentOk := agentCanActBrr gPrompt ⟨0⟩
  let g1 := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseX 4)) 20
  let proc := namedPermanent g1 "Phyrexian Processor"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.activate proc.id 0)) ⟨0⟩ .pay
  let g3 := g2.destroyPermanent (g2.object! proc.id)
  let gFinal := Idle.settle g3 20
  agentOk && (gFinal.player ⟨0⟩).life == 16 &&
    gFinal.battlefield.any (fun o => o.printed.isToken && gFinal.power o == 4) &&
    replayMatchesBrr g0 gFinal

/-! ### 2. Elsewhere Flask — Agent safety & replay determinism -/

#guard
  let g0 := withGreenMana (addPermanent (addToHand brrReplayMain elsewhereFlask ⟨0⟩) forest ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let ef := handCardNamed g0 ⟨0⟩ "Elsewhere Flask"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ef.id)) ⟨0⟩ .pay) 20
  let flask := namedPermanent g1 "Elsewhere Flask"
  let gPrompt := stepToChoiceBrrR (payIfNeededBrrR (mustApply g1 ⟨0⟩ (.activate flask.id 0)) ⟨0⟩) 20
  let agentOk := agentCanActBrr gPrompt ⟨0⟩
  let gFinal := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseName "Mountain")) 20
  let f := namedPermanent gFinal "Forest"
  agentOk && gFinal.subtypes f == #[.mountain] && replayMatchesBrr g0 gFinal

/-! ### 3. 3-Player Sundering Titan — Agent safety & replay determinism -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent brrReplay3p forest ⟨0⟩ ⟨0⟩) forest ⟨1⟩ ⟨1⟩) island ⟨2⟩ ⟨2⟩
  let g0 := withGreenMana (addToHand g0 sunderingTitan ⟨0⟩) ⟨0⟩ 8
  let st := handCardNamed g0 ⟨0⟩ "Sundering Titan"
  let oppForest := ((g0.permanentsOf ⟨1⟩).find? (·.name == "Forest")).get!
  let gPrompt := stepToChoiceBrrR (mustApply (mustApply g0 ⟨0⟩ (.cast st.id)) ⟨0⟩ .pay) 30
  let agentOk := agentCanActBrr gPrompt ⟨0⟩
  let gFinal := Idle.settle (mustApply gPrompt ⟨0⟩ (.choosePermanents #[oppForest.id])) 30
  agentOk &&
    (gFinal.permanentsOf ⟨0⟩).any (·.name == "Forest") &&
    !(gFinal.permanentsOf ⟨1⟩).any (·.name == "Forest") &&
    !(gFinal.permanentsOf ⟨2⟩).any (·.name == "Island") &&
    replayMatchesBrr g0 gFinal

/-! ### 4. 3-Player Precursor Golem — Agent safety & replay determinism -/

#guard
  let g0 := withGreenMana (addToHand (addToHand brrReplay3p precursorGolem ⟨0⟩) giantGrowth ⟨0⟩) ⟨0⟩ 6
  let g0 := addPermanent g0 lodestoneGolem ⟨2⟩ ⟨2⟩
  let pgCard := handCardNamed g0 ⟨0⟩ "Precursor Golem"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pgCard.id)) ⟨0⟩ .pay) 30
  let pg := namedPermanent g1 "Precursor Golem"
  let gg := handCardNamed g1 ⟨0⟩ "Giant Growth"
  -- Add extra {1} for Lodestone Golem's tax on Giant Growth!
  let g1 := withGreenMana g1 ⟨0⟩ 1
  let gOrder := stepToChoiceBrrR (mustApply (proposeTargeted g1 ⟨0⟩ gg.id (.permanent pg.id)) ⟨0⟩ .pay) 20
  let agentOk := agentCanActBrr gOrder ⟨0⟩
  let gFinal := Idle.settle gOrder 40
  -- All 4 Golems across p0 and p2 got +3/+3!
  let lg := namedPermanent gFinal "Lodestone Golem"
  agentOk && gFinal.power lg == 8 && gFinal.toughness lg == 6 && replayMatchesBrr g0 gFinal

/-! ### 5. Caged Sun, Semblance Anvil, Phyrexian Revoker — Agent safety & replay determinism -/

#guard
  let g0 := withGreenMana (addPermanent (addToHand brrReplayMain cagedSun ⟨0⟩) forest ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let cs := handCardNamed g0 ⟨0⟩ "Caged Sun"
  let gPrompt := stepToChoiceBrrR (mustApply (mustApply g0 ⟨0⟩ (.cast cs.id)) ⟨0⟩ .pay) 20
  let agentOk := agentCanActBrr gPrompt ⟨0⟩
  let greenRepl := match gPrompt.pending with
    | .chooseReplacement _ choices => choices.find? (fun c => c.kind == .asEntersChooseColor .green)
    | _ => none
  let g1 := match greenRepl with
    | some rid => Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseReplacement rid)) 20
    | none => gPrompt
  let g2 := g1.emptyManaPools
  let f := namedPermanent g2 "Forest"
  let gFinal := mustApply g2 ⟨0⟩ (.tapForMana f.id (.colored .green))
  agentOk && (gFinal.player ⟨0⟩).manaPool.countWhere (fun u => u.mana == .colored .green) == 2 && replayMatchesBrr g0 gFinal

#guard
  let g0 := withGreenMana (addToHand (addToHand brrReplayMain semblanceAnvil ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 3
  let sa := handCardNamed g0 ⟨0⟩ "Semblance Anvil"
  let gPrompt := stepToChoiceBrrR (mustApply (mustApply g0 ⟨0⟩ (.cast sa.id)) ⟨0⟩ .pay) 20
  let agentOk := agentCanActBrr gPrompt ⟨0⟩
  let bear := handCardNamed gPrompt ⟨0⟩ "Grizzly Bears"
  let gPick := match gPrompt.pending with
    | .resolutionChoice p (.chooseBool ..) => stepToChoiceBrrR (mustApply gPrompt p .accept) 10
    | _ => gPrompt
  let gFinal := Idle.settle (match gPick.pending with
    | .resolutionChoice p (.chooseObjects ..) => mustApply gPick p (.choosePermanents #[bear.id])
    | _ => gPick) 20
  agentOk && replayMatchesBrr g0 gFinal

#guard
  let g0 := addPermanent (withGreenMana (addToHand brrReplayMain phyrexianRevoker ⟨0⟩) ⟨0⟩ 2) staffOfDomination ⟨1⟩ ⟨1⟩
  let pr := handCardNamed g0 ⟨0⟩ "Phyrexian Revoker"
  let gPrompt := stepToChoiceBrrR (mustApply (mustApply g0 ⟨0⟩ (.cast pr.id)) ⟨0⟩ .pay) 20
  let agentOk := agentCanActBrr gPrompt ⟨0⟩
  let gFinal := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseName "Staff of Domination")) 20
  agentOk && replayMatchesBrr g0 gFinal

/-! ### 6. 3-Player Defense Grid -/

#guard
  let g0 := addPermanent (addToHand (addToHand (addToHand brrReplay3p shock ⟨0⟩) shock ⟨1⟩) shock ⟨2⟩) defenseGrid ⟨1⟩ ⟨1⟩
  let sh0 := handCardNamed g0 ⟨0⟩ "Shock"
  let sh1 := handCardNamed g0 ⟨1⟩ "Shock"
  let sh2 := handCardNamed g0 ⟨2⟩ "Shock"
  -- Active player is 0: p0 pays {R}, both p1 and p2 pay {3}{R}
  let c0 := g0.playManaCost sh0 sh0.printed
  let c1 := g0.playManaCost sh1 sh1.printed
  let c2 := g0.playManaCost sh2 sh2.printed
  c0.genericCount == 0 && c0.coloredCount .red == 1 &&
    c1.genericCount == 3 && c1.coloredCount .red == 1 &&
    c2.genericCount == 3 && c2.coloredCount .red == 1

end Mtg.Engine.Tests
