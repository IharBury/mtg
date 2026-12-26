import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.MysteryBoosterCommanderAcorn
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Deck

/-! ## Consolidated from `SoaOracleTests.lean` -/

section
-- Merged from SoaOracleTests.lean
/-!
# Secrets of Strixhaven Mystical Archive (SOA) Oracle rulings table invariants

Every official Gatherer judge ruling for *Secrets of Strixhaven Mystical Archive* (SOA)
is recorded in `uniqueOracleRulings`. Full SOA catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SOA rulings live in `Mtg.Engine.SoaOracleTests2`,
`Mtg.Engine.SoaOracleTests3`, and `Mtg.Engine.Tests.SecretsOfStrixhavenMysticalArchive`.
-/

namespace Mtg.Engine.SoaRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueSoaOracleRulingCount == 155
#guard uniqueSoaOracleRulings.all (fun r => (soaRuling r.id).id == r.id)
#guard uniqueSoaOracleRulings.all (fun r => r.sets.any (· == "soa"))
#guard (uniqueSoaOracleRulings.filter (fun r => r.id ≥ 3842)).size == 57

end Mtg.Engine.SoaRulingTests.Part1

-- Merged from SoaOracleTests2.lean
/-
# Engine behavior for Secrets of Strixhaven Mystical Archive (SOA) judge rulings (part 2)

Live `Game` checks for official Gatherer SOA Oracle rulings (`3842–3868`, plus shared rulings):
- **`Ad Nauseam`** (`3842–3844`): deciding one revealed card at a time; `{X}` cards have
  mana value 0 in library; continuing to reveal at 0 or less life drops life further negative
  and loses to SBA only once you stop.
- **`Akroma's Will`** (`3845–3846`): protection from each color excludes colorless; controlling
  any commander unlocks choosing both modes.
- **`Angel's Grace`** (`837, 840, 841, 3847–3854`): split second blocks spells/non-mana
  abilities while allowing Morph turn-face-up and triggered abilities; damage-to-1 does not
  prevent damage (lifelink still gains full life and commander combat damage is still tracked);
  loss of life is unaffected; damage at `< 1` life drops further below 0; opponents can't win
  and you can't lose this turn; concession still loses; can't pay more life than you have.
- **`Berserk`** (`3855`): cast only before the combat damage step; doubles power and grants
  trample; destroys the target at next end step if it attacked this turn even if it stops
  being a creature.
- **`Bring to Light`** (`3856–3860`): Converge MV bound equals colors of mana spent; `{X}`
  cards cast free force X = 0; optional/mandatory additional costs still work; instant/sorcery
  goes to graveyard; cast during resolution ignoring type timing while obeying other cast
  restrictions; declined card remains exiled.
- **`Bulk Up`** (`31–32, 753, 3861`): doubling power grants `+X/+0` locked on resolution;
  Flashback exiles afterward and preserves printed MV 2.
- **`Crackle with Power`** (`3862`): X = 1 costs `{3}{R}{R}` for 5 damage to 1 target;
  X = 2 costs `{6}{R}{R}` for 10 damage to each of 2 targets.
- **`Daze`** (`3863`): alternative cost returns an Island and keeps printed MV 2.
- **`Deflecting Palm`** (`3864–3865`): non-targeted source choice on resolution (works on
  hexproof sources), prevents next damage (combat or noncombat) and deals it to that source's
  controller, expires after one hit, and lets the affected player order multiple prevention/
  replacement effects under CR 616.1.
- **`Disdainful Stroke`** (`3866–3867`): face-down spell has MV 0 (illegal target); `{X}` spell
  on stack uses chosen X for MV.
- **`Force of Will`** (`3868`): alternative cost pays 1 life and exiles a blue card; MV stays 5.
-/

namespace Mtg.Engine.SoaRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def soaMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 160
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 160

private def advanceUntilOver (g : Game) : Nat → Game
  | 0 => g
  | n + 1 => if g.over then g else advanceUntilOver (applyIdle g) n

private def commanderSoaMain (cmd0 cmd1 : CardDef) : Game :=
  let deck := Array.replicate 40 mountain
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck, commanders := #[cmd0], hasCommander := true },
      { name := "P1", deck, commanders := #[cmd1], hasCommander := true }
    ]
    format := .limited
    seed := 20260905
    startingPlayer := some 0
  }
  let g :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 60
    | .error e => panic! e
  emptyHand (emptyHand g ⟨0⟩) ⟨1⟩

/-! ## 3842–3844 — `Ad Nauseam` -/

/- Rulings 3842 & 3843:
1. Reveal top card (`Hill Giant`, MV 4) -> hand, lose 4 life (20 -> 16), pause for one-at-a-time choice.
2. Accept -> reveal `Crackle with Power` (`{X}{X}{X}{R}{R}`, MV 2 in library because X = 0) -> hand,
   lose 2 life (16 -> 14), pause again.
3. Decline -> stops cleanly with both cards in hand at 14 life. -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (emptyLibrary soaMain ⟨0⟩)
    grizzlyBears ⟨0⟩) crackleWithPower ⟨0⟩) hillGiant ⟨0⟩
  let g0 := withBlackMana (addToHand g0 adNauseam ⟨0⟩) ⟨0⟩ 5
  let an := handCardNamed g0 ⟨0⟩ "Ad Nauseam"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast an.id)) ⟨0⟩ .pay)
  let step1Ok :=
    inHand g1 ⟨0⟩ "Hill Giant" && (g1.player ⟨0⟩).life == 16 &&
    match g1.pending with
    | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩
    | _ => false
  let g2 := mustApply g1 ⟨0⟩ .accept
  let step2Ok :=
    inHand g2 ⟨0⟩ "Crackle with Power" && (g2.player ⟨0⟩).life == 14 &&
    match g2.pending with
    | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩
    | _ => false
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .decline) 20
  step1Ok && step2Ok && !g3.over && (g3.player ⟨0⟩).life == 14 &&
    !inHand g3 ⟨0⟩ "Grizzly Bears"

/- Ruling 3844: Starting at 2 life, revealing `Hill Giant` (MV 4) drops life to -2 without ending
the game yet; accepting reveals `Grizzly Bears` (MV 2) dropping life to -4; declining finishes
resolution and triggers SBA loss immediately. -/
#guard
  let g0 := (addToLibraryTop (addToLibraryTop (addToLibraryTop (emptyLibrary soaMain ⟨0⟩)
    mountain ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩).setLifeTotal ⟨0⟩ 2
  let g0 := withBlackMana (addToHand g0 adNauseam ⟨0⟩) ⟨0⟩ 5
  let an := handCardNamed g0 ⟨0⟩ "Ad Nauseam"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast an.id)) ⟨0⟩ .pay)
  let negAlive := !g1.over && (g1.player ⟨0⟩).life == -2
  let g2 := mustApply g1 ⟨0⟩ .accept
  let deeperNegAlive := !g2.over && (g2.player ⟨0⟩).life == -4 && inHand g2 ⟨0⟩ "Grizzly Bears"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .decline) 20
  negAlive && deeperNegAlive && g3.over && g3.result == some (.won ⟨1⟩)

/-! ## 3845–3846 — `Akroma's Will` -/

/- Rulings 3845 & 3846:
1. Without a commander, `Akroma's Will` allows only one mode. Choosing mode 1 grants lifelink,
   indestructible, and protection from each color (blocking red `Lightning Bolt`, while a
   colorless burn spell can still target and damage it, 3845).
2. With ANY commander on the battlefield, both modes can be chosen (3846), granting flying,
   vigilance, double strike, lifelink, indestructible, and protection from each color. -/
#guard
  let colorlessPing : CardDef :=
    fromOracle ["Colorless Ping", "{1}", "Instant", "Colorless Ping deals 1 damage to target creature."]
  let g0 := addPermanent (withWhiteMana (withRedMana
    (addToHand (addToHand (addToHand soaMain akromasWill ⟨0⟩) lightningBolt ⟨1⟩) colorlessPing ⟨1⟩)
    ⟨1⟩ 2) ⟨0⟩ 4) grizzlyBears ⟨0⟩ ⟨0⟩
  let aw := handCardNamed g0 ⟨0⟩ "Akroma's Will"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast aw.id)) ⟨0⟩ (.chooseMode 1)
  -- Without commander, choosing only 1 mode moves straight to mana payment (no second mode offered)
  let singleModeOnly := g1.pending != .chooseMode ⟨0⟩
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 20
  let g2 := mustApply g2 ⟨0⟩ .pass
  let bear := namedPermanent g2 "Grizzly Bears"
  let bolt := handCardNamed g2 ⟨1⟩ "Lightning Bolt"
  let ping := handCardNamed g2 ⟨1⟩ "Colorless Ping"
  let redBlocked := !(g2.apply ⟨1⟩ (.cast bolt.id) >>= (·.apply ⟨1⟩ (.target (.permanent bear.id)))).isOk
  let colorlessOk :=
    (g2.apply ⟨1⟩ (.cast ping.id) >>= (·.apply ⟨1⟩ (.target (.permanent bear.id)))).isOk
  -- Ruling 3846: Controlling any commander enables choosing both modes
  let anyCmd : CardDef :=
    fromOracle ["Any Commander", "{1}{W}", "Legendary Creature — Soldier", "2/2"]
  let gC0 := commanderSoaMain anyCmd anyCmd
  let cmdObj := (gC0.objects.find? fun o => o.zone == .command && o.owner == ⟨0⟩).get!
  let gC1 := Idle.settle (mustApply (mustApply (withWhiteMana gC0 ⟨0⟩ 6) ⟨0⟩ (.cast cmdObj.id)) ⟨0⟩ .pay) 20
  let gC1 := addToHand gC1 akromasWill ⟨0⟩
  let awC := handCardNamed gC1 ⟨0⟩ "Akroma's Will"
  let gC2 := mustApply (mustApply (mustApply (mustApply gC1 ⟨0⟩ (.cast awC.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay
  let gC3 := Idle.settle gC2 20
  let cmdBf := namedPermanent gC3 "Any Commander"
  let bothModesOk :=
    gC3.hasSimpleKeyword cmdBf .flying && gC3.hasSimpleKeyword cmdBf .vigilance &&
    gC3.hasSimpleKeyword cmdBf .doubleStrike && gC3.hasSimpleKeyword cmdBf .lifelink &&
    gC3.hasSimpleKeyword cmdBf .indestructible &&
    gC3.hasKeyword cmdBf (fun | .protection .allColors => true | _ => false) &&
    !(gC3.hasKeyword cmdBf (fun | .protection .colorless => true | _ => false))
  singleModeOnly && redBlocked && colorlessOk && bothModesOk

/-! ## 837, 840–841, 3847–3854 — `Angel's Grace` -/

/- Rulings 837, 841, 3851, 3852: Split second while `Angel's Grace` is on the stack:
1. Opponent cannot cast `Lightning Bolt` in response (837).
2. A triggered ability watching spell casts still triggers and resolves above `Angel's Grace` (3852).
3. Opponent CAN turn a face-down Morph creature face up while `Angel's Grace` is on the stack (3851).
4. After `Angel's Grace` resolves, opponent can cast `Lightning Bolt` again (841). -/
#guard
  let castWatcher : CardDef :=
    fromOracle [
      "Spell Watcher", "{1}{U}", "Creature — Wizard", "1/1",
      "Whenever an opponent casts a spell, you gain 2 life."
    ]
  let morphGuy : CardDef :=
    fromOracle [
      "Morph Guard", "{2}{W}", "Creature — Soldier", "3/3",
      "Morph {W}"
    ]
  -- Cast Morph Guard face down on P1's main phase, then advance to P0's main phase
  let gM0 := advanceToPlayerMain soaMain ⟨1⟩
  let gM0 := withWhiteMana (addToHand gM0 morphGuy ⟨1⟩) ⟨1⟩ 3
  let mgCard := handCardNamed gM0 ⟨1⟩ "Morph Guard"
  let gM1 := Idle.settle (mustApply (mustApply (mustApply gM0 ⟨1⟩ (.cast mgCard.id))
    ⟨1⟩ (.announceAlternativeCast true)) ⟨1⟩ .pay) 20
  let g0 := advanceToPlayerMain gM1 ⟨0⟩
  let g0 := addPermanent (withWhiteMana (withRedMana
    (addToHand (addToHand g0 angelsGrace ⟨0⟩) lightningBolt ⟨1⟩)
    ⟨1⟩ 2) ⟨0⟩ 4) castWatcher ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana g0 ⟨1⟩ 2
  let fdObj := ((g0.permanentsOf ⟨1⟩).find? (·.status.faceDown)).get!
  let ag := handCardNamed g0 ⟨0⟩ "Angel's Grace"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast ag.id)) ⟨0⟩ .pay
  -- Spell Watcher trigger is put on stack above Angel's Grace (3852)!
  let triggerStacked := g1.stack.size == 2
  -- Resolve the trigger while Angel's Grace is still on stack -> P1 gains 2 life (20 -> 22)
  let g2 := passBoth g1
  let triggerResolved := (g2.player ⟨1⟩).life == 22 && g2.stack.size == 1
  -- P0 passes priority to P1 with Angel's Grace still on stack
  let g3 := mustApply g2 ⟨0⟩ .pass
  let bolt := handCardNamed g3 ⟨1⟩ "Lightning Bolt"
  let boltBlockedDuringSS := !(g3.apply ⟨1⟩ (.cast bolt.id)).isOk
  -- Ruling 3851: P1 can turn face-down Morph creature face up during split second!
  let fdNow := (g3.findObject? fdObj.id).get!
  let turnUpIdx := ((g3.activatedAbilitiesOf fdNow).findIdx? (·.isTurnFaceUp)).get!
  let g4 := mustApply (mustApply g3 ⟨1⟩ (.activate fdObj.id turnUpIdx)) ⟨1⟩ .pay
  let turnedFaceUpOk := !((g4.findObject? fdObj.id).get!.status.faceDown)
  -- Let Angel's Grace resolve; after resolution P1 can cast Lightning Bolt again (841)!
  let g5 := Idle.settle g4 20
  let g5 := mustApply g5 ⟨0⟩ .pass
  let boltAllowedAfterSS := (g5.apply ⟨1⟩ (.cast bolt.id)).isOk
  triggerStacked && triggerResolved && boltBlockedDuringSS && turnedFaceUpOk && boltAllowedAfterSS

/- Rulings 3847, 3848, 3849, 3853, 3854:
1. Lifelink 5/5 deals 5 combat damage to P0 at 3 life -> P0 clamped to 1, P1 gains 5 life (3847).
2. `Lose 3 life` drops P0 from 1 to -2 (lose-life not clamped, 3848), and P0 does not lose this turn.
3. Taking 3 damage from `Lightning Bolt` at -2 life (`< 1`) drops P0 to -5 (not clamped to 1, 3849).
4. Can't pay 1 life at -5 life (3854).
5. Opponents can't win this turn (win-the-game spell does not win while Angel's Grace active).
6. Next turn, once Angel's Grace expires, SBA kills P0!
7. Conceding on the Angel's Grace turn still immediately loses (3853). -/
#guard
  let lifelink55 : CardDef :=
    fromOracle ["Lifelink Beast", "{3}{W}", "Creature — Beast", "5/5", "Lifelink"]
  let lose3 : CardDef :=
    fromOracle ["Life Drain Test", "{B}", "Instant", "Target player loses 3 life."]
  let winNow : CardDef :=
    fromOracle ["Win Test", "{U}", "Instant", "You win the game."]
  let payLifeSpell : CardDef :=
    fromOracle ["Pay Life Test", "{B}", "Instant", "As an additional cost to cast this spell, pay 3 life.", "Draw a card."]
  -- Set up on P1's turn so Lifelink Beast can attack P0
  let g0 := addPermanent soaMain lifelink55 ⟨1⟩ ⟨1⟩
  let gOpp := skipTo g0 .beginningOfCombat 120
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .beginningOfCombat 120 else gOpp
  let g1 := (withWhiteMana (withBlackMana (withRedMana (withBlueMana
    (addToHand (addToHand (addToHand (addToHand (addToHand gOpp angelsGrace ⟨0⟩)
      lose3 ⟨1⟩) lightningBolt ⟨1⟩) winNow ⟨1⟩) payLifeSpell ⟨0⟩)
    ⟨1⟩ 2) ⟨1⟩ 2) ⟨1⟩ 2) ⟨0⟩ 4).setLifeTotal ⟨0⟩ 3
  let g1 := withBlackMana g1 ⟨0⟩ 2
  -- P1 passes to P0 in beginning of combat; P0 resolves Angel's Grace
  let g1 := mustApply g1 ⟨1⟩ .pass
  let ag := handCardNamed g1 ⟨0⟩ "Angel's Grace"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast ag.id)) ⟨0⟩ .pay) 20
  -- Check Ruling 3853 on a branch: conceding on the Angel's Grace turn immediately loses
  let gConcede := mustApply g2 ⟨0⟩ .concede
  let concedeOk := gConcede.over && gConcede.result == some (.won ⟨1⟩)
  -- Advance to declare attackers and attack with 5/5 lifelink
  let g3 := passBoth g2
  let beast := namedPermanent g3 "Lifelink Beast"
  let g4 := mustApply g3 ⟨1⟩ (.declareAttackers #[beast.id])
  let g5 := mustApply (passBoth g4) ⟨0⟩ (.declareBlockers #[])
  let g6 := Idle.settle (passBoth g5) 30
  -- Ruling 3847: P0 reduced from 3 to 1 (not -2), P1 gained 5 life (20 -> 25)!
  let lifelinkOk := !g6.over && (g6.player ⟨0⟩).life == 1 && (g6.player ⟨1⟩).life == 25
  -- Ruling 3854: At 1 life, P0 can't pay 3 life cost even though P0 can't lose!
  let cantPayMoreLife := !(g6.canPayLife ⟨0⟩ 3)
  -- Ruling 3848: P1 casts Lose 3 life on P0 -> P0 drops from 1 to -2 and stays alive!
  let g7 := withBlueMana (withRedMana (withBlackMana (skipTo g6 .postcombatMain 40) ⟨1⟩ 2) ⟨1⟩ 2) ⟨1⟩ 2
  let l3 := handCardNamed g7 ⟨1⟩ "Life Drain Test"
  let g8 := Idle.settle (mustApply (proposeTargeted g7 ⟨1⟩ l3.id (.player ⟨0⟩)) ⟨1⟩ .pay) 20
  let loseLifeOk := !g8.over && (g8.player ⟨0⟩).life == -2 && !(g8.canPayLife ⟨0⟩ 1)
  -- Ruling 3849: Bolt at -2 life (`< 1`) drops P0 further to -5!
  let bolt := handCardNamed g8 ⟨1⟩ "Lightning Bolt"
  let g9 := Idle.settle (mustApply (proposeTargeted g8 ⟨1⟩ bolt.id (.player ⟨0⟩)) ⟨1⟩ .pay) 20
  let belowZeroOk := !g9.over && (g9.player ⟨0⟩).life == -5
  -- Opponents can't win this turn: P1 casts "You win the game" -> game NOT over!
  let wn := handCardNamed g9 ⟨1⟩ "Win Test"
  let g10 := Idle.settle (mustApply (mustApply g9 ⟨1⟩ (.cast wn.id)) ⟨1⟩ .pay) 20
  let oppCantWinOk := !g10.over
  -- Advance to next turn: Angel's Grace expires at cleanup, SBA kills P0 at -5 life!
  let g11 := advanceUntilOver (passBoth g10) 160
  let expiresNextTurnOk := g11.over && g11.result == some (.won ⟨1⟩)
  concedeOk && lifelinkOk && cantPayMoreLife && loseLifeOk && belowZeroOk && oppCantWinOk && expiresNextTurnOk

/- Ruling 3850: In a Commander game, combat damage dealt by a commander is still tracked
even when `Angel's Grace` keeps your life total at 1. -/
#guard
  let cmd44 : CardDef :=
    fromOracle ["Commander Giant", "{2}{R}", "Legendary Creature — Giant", "4/4"]
  let g0 := commanderSoaMain cmd44 cmd44
  -- Put P1's commander onto battlefield and advance to P1's combat
  let cmd1 := (g0.objects.find? fun o => o.zone == .command && o.owner == ⟨1⟩).get!
  let g1 := advanceToPlayerMain g0 ⟨1⟩
  let g2 := Idle.settle (mustApply (mustApply (withRedMana g1 ⟨1⟩ 4) ⟨1⟩ (.cast cmd1.id)) ⟨1⟩ .pay) 20
  let g3 := advanceToPlayerMain (advanceToPlayerMain g2 ⟨0⟩) ⟨1⟩
  let g3 := skipTo g3 .beginningOfCombat 80
  let g3 := (withWhiteMana (addToHand g3 angelsGrace ⟨0⟩) ⟨0⟩ 2).setLifeTotal ⟨0⟩ 1
  let g3 := mustApply g3 ⟨1⟩ .pass
  let ag := handCardNamed g3 ⟨0⟩ "Angel's Grace"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast ag.id)) ⟨0⟩ .pay) 20
  let g5 := passBoth g4
  let cBf := namedPermanent g5 "Commander Giant"
  let g6 := mustApply g5 ⟨1⟩ (.declareAttackers #[cBf.id])
  let g7 := mustApply (passBoth g6) ⟨0⟩ (.declareBlockers #[])
  let g8 := Idle.settle (passBoth g7) 30
  (g8.player ⟨0⟩).life == 1 && !g8.over &&
    g8.events.any (fun ev =>
      match ev.change with
      | .rules (.damage (.dealt items)) =>
        items.any fun item =>
          item.source.isCommander && item.source.name == "Commander Giant" &&
            item.recipient == .player ⟨0⟩ && item.amount == 4 && item.combat
      | _ => false)

/- CR 120.4c / 614.1a (Worship / Angel's Grace simultaneous lifelink):
1. P0 starts at 3 life with Angel's Grace and a 4/4 lifelink blocker; P1 attacks with a 5/5
   (unblocked) and a 2/2 (blocked by P0's 4/4 lifelink). Simultaneous combat lifelink (+4) and
   damage (-5) produce net life 2 >= 1, so Angel's Grace does NOT apply (ends at 2, NOT 5!).
2. Same setup against an unblocked 8/8: net life 3 + 4 - 8 = -1 < 1 (with preLife 3 >= 1),
   so Angel's Grace clamps P0 to 1 life (NOT 1 + 4 = 5!).
3. Noncombat simultaneous lifelink: P0 at 3 life with Angel's Grace casts a lifelink spell
   dealing 5 damage to each player (+10 lifelink, -5 damage -> 8 life, NOT 1 + 10 = 11!). -/
#guard
  let lifelink44 : CardDef :=
    fromOracle ["Lifelink Guard", "{2}{W}", "Creature — Knight", "4/4", "Lifelink"]
  let vanilla55 : CardDef :=
    fromOracle ["Vanilla Five", "{4}{G}", "Creature — Beast", "5/5"]
  let vanilla88 : CardDef :=
    fromOracle ["Vanilla Eight", "{6}{G}", "Creature — Beast", "8/8"]
  let runCombatCase (atkDef : CardDef) : Int :=
    let g0 := addPermanent (addPermanent (addPermanent soaMain atkDef ⟨1⟩ ⟨1⟩)
      grizzlyBears ⟨1⟩ ⟨1⟩) lifelink44 ⟨0⟩ ⟨0⟩
    let gOpp := skipTo g0 .beginningOfCombat 120
    let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .beginningOfCombat 120 else gOpp
    let g1 := (withWhiteMana (addToHand gOpp angelsGrace ⟨0⟩) ⟨0⟩ 2).setLifeTotal ⟨0⟩ 3
    let g1 := mustApply g1 ⟨1⟩ .pass
    let ag := handCardNamed g1 ⟨0⟩ "Angel's Grace"
    let g2 := passBoth (Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast ag.id)) ⟨0⟩ .pay) 20)
    let big := namedPermanent g2 atkDef.name
    let bear := namedPermanent g2 "Grizzly Bears"
    let guard := namedPermanent g2 "Lifelink Guard"
    let g3 := mustApply g2 ⟨1⟩ (.declareAttackers #[big.id, bear.id])
    let g4 := mustApply (passBoth g3) ⟨0⟩ (.declareBlockers #[(guard.id, bear.id)])
    let g5 := Idle.settle (passBoth g4) 40
    (g5.player ⟨0⟩).life
  let worshipNetTwo := runCombatCase vanilla55 == 2
  let clampedWithLifelinkOne := runCombatCase vanilla88 == 1
  -- Noncombat simultaneous lifelink
  let lifelinkQuake : CardDef :=
    fromOracle ["Lifelink Quake", "{2}{R}", "Instant", "Lifelink",
      "Lifelink Quake deals 5 damage to each player."]
  let gN0 := (withWhiteMana (withRedMana
    (addToHand (addToHand soaMain angelsGrace ⟨0⟩) lifelinkQuake ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1).setLifeTotal ⟨0⟩ 3
  let agN := handCardNamed gN0 ⟨0⟩ "Angel's Grace"
  let gN1 := Idle.settle (mustApply (mustApply gN0 ⟨0⟩ (.cast agN.id)) ⟨0⟩ .pay) 20
  let lq := handCardNamed gN1 ⟨0⟩ "Lifelink Quake"
  let gN2 := Idle.settle (mustApply (mustApply gN1 ⟨0⟩ (.cast lq.id)) ⟨0⟩ .pay) 20
  let noncombatLifelinkOk := (gN2.player ⟨0⟩).life == 8
  -- 4. CR 120.4c + CR 810.9 (Two-Headed Giant shared life):
  -- Team 0 (`⟨0⟩`, `⟨1⟩`) at shared life 3 with Angel's Grace on `⟨0⟩`, simultaneous +4 lifelink
  -- and 4 damage to EACH teammate (`3 + 4 - 4 - 4 = -1`) must clamp shared team life to 1 (NOT -1!).
  -- With +7 lifelink (`3 + 7 - 4 - 4 = 2`), clamp does not interfere (ends at 2).
  -- Starting at 0 life with +4 lifelink (`0 + 4 - 4 - 4 = -4`), preLife < 1 so ends at -4.
  let run2hgCase (startLife : Int) (lifelinkAmt : Nat) : Int × Int :=
    let deck2hg := Array.replicate 40 mountain
    let g0 : Game :=
      match Start.start {
        seats := #[
          { name := "T0A", deck := deck2hg, teammate := some ⟨1⟩ },
          { name := "T0B", deck := deck2hg, teammate := some ⟨0⟩ },
          { name := "T1A", deck := deck2hg, teammate := some ⟨3⟩ },
          { name := "T1B", deck := deck2hg, teammate := some ⟨2⟩ }
        ]
        format := .limited
        seed := 20260907
        startingPlayer := some 0
      } with
      | .ok g => skipTo g .precombatMain 80
      | .error e => panic! e
    let g0 := withWhiteMana (addToHand g0 angelsGrace ⟨0⟩) ⟨0⟩ 1
    let ag := handCardNamed g0 ⟨0⟩ "Angel's Grace"
    let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ag.id)) ⟨0⟩ .pay) 40
    let g1 := (g1.setLifeTotal ⟨0⟩ startLife).setLifeTotal ⟨1⟩ startLife
    -- Record simultaneous damage event: +lifelinkAmt life gain for `⟨0⟩` (shared team) and
    -- 4 noncombat damage to `⟨0⟩` and 4 to `⟨1⟩` in the same damage event.
    let lifelinkSrc : CardDef :=
      fromOracle ["Team Lifelink Src", "{1}{W}", "Creature — Knight", "4/4", "Lifelink"]
    let dmgSrc : CardDef :=
      fromOracle ["Team Burn Src", "{1}{R}", "Creature — Giant", "4/4"]
    let g1 := addPermanent (addPermanent (addPermanent g1 lifelinkSrc ⟨0⟩ ⟨0⟩)
      dmgSrc ⟨2⟩ ⟨2⟩) grizzlyBears ⟨2⟩ ⟨2⟩
    let llObj := namedPermanent g1 "Team Lifelink Src"
    let burnObj := namedPermanent g1 "Team Burn Src"
    let bearObj := namedPermanent g1 "Grizzly Bears"
    let g2 := g1.withBatch none fun g =>
      let startIdx := g.events.size
      let g := g.dealDamageFrom (g.name llObj) bearObj (Int.ofNat lifelinkAmt)
        (source := some llObj) (suppressLifelink := true)
      let g := g.dealDamageToPlayer ⟨0⟩ 4 (source := some burnObj) (suppressLifelink := true)
      let g := g.dealDamageToPlayer ⟨1⟩ 4 (source := some burnObj) (suppressLifelink := true)
      g.applyAggregatedLifelinkSince startIdx
    ((g2.player ⟨0⟩).life, (g2.player ⟨1⟩).life)
  let twoHgClampedOne := run2hgCase 3 4 == (1, 1)
  let twoHgNetTwo := run2hgCase 3 7 == (2, 2)
  let twoHgBelowZero := run2hgCase 0 4 == (-4, -4)
  worshipNetTwo && clampedWithLifelinkOne && noncombatLifelinkOk &&
    twoHgClampedOne && twoHgNetTwo && twoHgBelowZero

/-! ## 3855 — `Berserk` -/

/- Ruling 3855 + Berserk timing and attack-check semantics:
1. Casting `Berserk` during postcombat main is rejected (cast only before combat damage step).
2. Casting `Berserk` on an attacking 3/3 doubles its power to 6/3 with trample.
3. Even if that attacking permanent stops being a creature before the end step (e.g., an animated
   artifact/land whose creature animation wears off or an effect that turns it into a noncreature),
   it is STILL destroyed when the end-step delayed trigger resolves (3855).
4. Casting `Berserk` on a creature that does NOT attack this turn does NOT destroy it at end step. -/
#guard
  -- 1. Postcombat main cast rejected
  let gPost := skipTo (addPermanent soaMain grizzlyBears ⟨0⟩ ⟨0⟩) .postcombatMain 80
  let gPost := withGreenMana (addToHand gPost berserk ⟨0⟩) ⟨0⟩ 2
  let bPost := handCardNamed gPost ⟨0⟩ "Berserk"
  let postRejected := !(gPost.apply ⟨0⟩ (.cast bPost.id)).isOk
  -- 2. Non-attacking creature survives end step
  let gNoAtk := addPermanent (withGreenMana (addToHand soaMain berserk ⟨0⟩) ⟨0⟩ 2) grizzlyBears ⟨0⟩ ⟨0⟩
  let bNA := handCardNamed gNoAtk ⟨0⟩ "Berserk"
  let bearNA := namedPermanent gNoAtk "Grizzly Bears"
  let gNoAtk2 := Idle.settle (mustApply (proposeTargeted gNoAtk ⟨0⟩ bNA.id (.permanent bearNA.id)) ⟨0⟩ .pay) 20
  let pumpedOk := gNoAtk2.power (namedPermanent gNoAtk2 "Grizzly Bears") == 4 &&
    gNoAtk2.hasSimpleKeyword (namedPermanent gNoAtk2 "Grizzly Bears") .trample
  let gNoAtkEnd := Idle.settle (skipTo gNoAtk2 .end 80) 30
  let nonAttackerSurvives := onBattlefield gNoAtkEnd "Grizzly Bears"
  -- 3. Ruling 3855: Attacking creature turned into a noncreature land (`Imprisoned in the Moon`)
  -- before end step is STILL destroyed when Berserk's delayed trigger resolves!
  let gAtk0 := addPermanent (withGreenMana (addToHand (addToHand soaMain berserk ⟨0⟩) imprisonedInTheMoon ⟨0⟩) ⟨0⟩ 2)
    rumblingBaloth ⟨0⟩ ⟨0⟩
  let gAtk1 := passBoth (skipTo gAtk0 .beginningOfCombat 40)
  let gAtk1 := withGreenMana gAtk1 ⟨0⟩ 2
  let baloth := namedPermanent gAtk1 "Rumbling Baloth"
  let gAtk2 := mustApply gAtk1 ⟨0⟩ (.declareAttackers #[baloth.id])
  let bAtk := handCardNamed gAtk2 ⟨0⟩ "Berserk"
  let gAtk3 := Idle.settle (mustApply (proposeTargeted gAtk2 ⟨0⟩ bAtk.id (.permanent baloth.id)) ⟨0⟩ .pay) 20
  let atkPumpedOk := gAtk3.power (namedPermanent gAtk3 "Rumbling Baloth") == 8 &&
    gAtk3.hasSimpleKeyword (namedPermanent gAtk3 "Rumbling Baloth") .trample
  let gAtk4 := mustApply (passBoth gAtk3) ⟨1⟩ (.declareBlockers #[])
  let gAtkPost := withBlueMana (Idle.settle (skipTo gAtk4 .postcombatMain 40) 30) ⟨0⟩ 3
  -- Turn Rumbling Baloth into a noncreature land before the end step
  let moon := handCardNamed gAtkPost ⟨0⟩ "Imprisoned in the Moon"
  let balPost := namedPermanent gAtkPost "Rumbling Baloth"
  let gNonCr := Idle.settle (mustApply (proposeTargeted gAtkPost ⟨0⟩ moon.id (.permanent balPost.id)) ⟨0⟩ .pay) 20
  let stoppedBeingCreature := !(gNonCr.isCreature (namedPermanent gNonCr "Rumbling Baloth"))
  let gEnd := Idle.settle (skipTo gNonCr .end 40) 30
  let destroyedEvenAsNoncreature := !onBattlefield gEnd "Rumbling Baloth" &&
    inGraveyard gEnd ⟨0⟩ "Rumbling Baloth"
  postRejected && pumpedOk && nonAttackerSurvives && atkPumpedOk &&
    stoppedBeingCreature && destroyedEvenAsNoncreature

/- CR 506.8d: "Cast this spell only before the combat damage step" (without "during combat")
refers only to the FIRST combat phase of the turn; casting `Berserk` during an extra combat
phase's beginning-of-combat or declare-attackers step is rejected. -/
#guard
  let extraCombatSpell : CardDef :=
    fromOracle ["Extra Combat Test", "{2}{R}", "Sorcery",
      "After this main phase, there is an additional combat phase followed by an additional main phase."]
  let g0 := addPermanent (withGreenMana (withRedMana
    (addToHand (addToHand soaMain berserk ⟨0⟩) extraCombatSpell ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩
  -- Complete turn 1's first combat phase into postcombat main, then cast Extra Combat Test
  let gPost := withGreenMana (withRedMana (skipTo g0 .postcombatMain 100) ⟨0⟩ 3) ⟨0⟩ 2
  let ec := handCardNamed gPost ⟨0⟩ "Extra Combat Test"
  let gEC := Idle.settle (mustApply (mustApply gPost ⟨0⟩ (.cast ec.id)) ⟨0⟩ .pay) 20
  -- Advance into the SECOND combat phase's beginning of combat and declare attackers steps
  let g2ndBoc := withGreenMana (skipTo (passBoth gEC) .beginningOfCombat 40) ⟨0⟩ 2
  let b1 := handCardNamed g2ndBoc ⟨0⟩ "Berserk"
  let rejectedIn2ndBoc := g2ndBoc.step == .beginningOfCombat && !(g2ndBoc.apply ⟨0⟩ (.cast b1.id)).isOk
  let g2ndAtk := withGreenMana (passBoth g2ndBoc) ⟨0⟩ 2
  let bear2 := namedPermanent g2ndAtk "Grizzly Bears"
  let g2ndAtk := mustApply g2ndAtk ⟨0⟩ (.declareAttackers #[bear2.id])
  let b2 := handCardNamed g2ndAtk ⟨0⟩ "Berserk"
  let rejectedIn2ndAtk := g2ndAtk.step == .declareAttackers && !(g2ndAtk.apply ⟨0⟩ (.cast b2.id)).isOk
  rejectedIn2ndBoc && rejectedIn2ndAtk

/-! ## 3856–3860 — `Bring to Light` -/

#guard (soaRuling 3859).comment.contains "ignoring" || (soaRuling 3859).comment.contains "Timing restrictions based on the card's type are ignored"

/- Rulings 3856–3860:
1. Converge with 2 colors (`{G}{U}` + `{3}` green/blue): can find MV 2 (`Stargaze`, `{X}{B}{B}`),
   NOT MV 4 (`Hill Giant`). Casting `Stargaze` free forces X = 0 (3856) and sends it to graveyard (3858).
2. Exiling `Burst Lightning` (MV 1) and declining to cast leaves it in exile (3860).
3. Exiling `Burst Lightning` and accepting allows paying optional Kicker `{4}` for 4 damage (3857).
4. Casting `Bring to Light` during postcombat main exiles `Berserk` (MV 1): casting it is
   blocked by Berserk's `"Cast this spell only before the combat damage step"` restriction (3859). -/
#guard
  -- 1. Converge 2 colors finds Stargaze (MV 2), excludes Hill Giant (MV 4), forces X = 0, goes to GY
  let g0 := addToLibraryTop (addToLibraryTop (emptyLibrary soaMain ⟨0⟩) hillGiant ⟨0⟩) stargaze ⟨0⟩
  let g0 := withGreenMana (withBlueMana (addToHand g0 bringToLight ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let btl := handCardNamed g0 ⟨0⟩ "Bring to Light"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast btl.id)) ⟨0⟩ .pay)
  let (convergeFiltered, sgId) :=
    match g1.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      let hasSg := spec.candidates.any (fun id => (g1.object! id).name == "Stargaze")
      let hasHg := spec.candidates.any (fun id => (g1.object! id).name == "Hill Giant")
      let id := (spec.candidates.find? (fun id => (g1.object! id).name == "Stargaze")).get!
      (hasSg && !hasHg, id)
    | _ => (false, ⟨0⟩)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[sgId])
  -- Cast exiled Stargaze without paying mana cost -> X forced to 0 (3856), resolves to GY (3858)
  let sgExId := (g2.objects.find? fun o => o.zone == .exile && o.name == "Stargaze").get!.id
  let g2c := mustApply g2 ⟨0⟩ (.cast sgExId)
  let g2c := if g2c.pending == .activateManaAbilities ⟨0⟩ then mustApply g2c ⟨0⟩ .pay else g2c
  let g3 := Idle.settle g2c 40
  let xZeroAndGyOk := inGraveyard g3 ⟨0⟩ "Stargaze" && !inExile g3 "Stargaze" &&
    (g3.player ⟨0⟩).life == 20
  -- 2. Declining to cast leaves card in exile (3860)
  let gD0 := addToLibraryTop (emptyLibrary soaMain ⟨0⟩) burstLightning ⟨0⟩
  let gD0 := withGreenMana (withBlueMana (addToHand gD0 bringToLight ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let btlD := handCardNamed gD0 ⟨0⟩ "Bring to Light"
  let gD1 := passBoth (mustApply (mustApply gD0 ⟨0⟩ (.cast btlD.id)) ⟨0⟩ .pay)
  let blId := match gD1.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates[0]!
    | _ => ⟨0⟩
  let gD2 := mustApply gD1 ⟨0⟩ (.choosePermanents #[blId])
  let gDeclined := Idle.settle (mustApply gD2 ⟨0⟩ .decline) 20
  let declinedStaysExiled := inExile gDeclined "Burst Lightning" && !inGraveyard gDeclined ⟨0⟩ "Burst Lightning"
  -- 3. Casting exiled Burst Lightning allows paying optional Kicker {4} for 4 damage (3857)
  let blExId := (gD2.objects.find? fun o => o.zone == .exile && o.name == "Burst Lightning").get!.id
  let gK0 := withRedMana gD2 ⟨0⟩ 4
  let gK1 := mustApply gK0 ⟨0⟩ (.cast blExId)
  let gK2 := mustApply (mustApply (mustApply gK1 ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gK3 := Idle.settle gK2 30
  let kickedFreeOk := (gK3.player ⟨1⟩).life == 16 && inGraveyard gK3 ⟨0⟩ "Burst Lightning"
  -- 4. Ruling 3859: Exiling Berserk during postcombat main cannot be cast because of Berserk's cast restriction
  let gR0 := skipTo (addToLibraryTop (emptyLibrary soaMain ⟨0⟩) berserk ⟨0⟩) .postcombatMain 80
  let gR0 := addPermanent (withGreenMana (withBlueMana (addToHand gR0 bringToLight ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let btlR := handCardNamed gR0 ⟨0⟩ "Bring to Light"
  let gR1 := passBoth (mustApply (mustApply gR0 ⟨0⟩ (.cast btlR.id)) ⟨0⟩ .pay)
  let brId := match gR1.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates[0]!
    | _ => ⟨0⟩
  let gR2 := Idle.settle (mustApply gR1 ⟨0⟩ (.choosePermanents #[brId])) 20
  let castRestrictionRespected := inExile gR2 "Berserk" &&
    gR2.power (namedPermanent gR2 "Grizzly Bears") == 2
  convergeFiltered && xZeroAndGyOk && declinedStaysExiled && kickedFreeOk && castRestrictionRespected

/-! ## 31–32, 753, 3861 — `Bulk Up` -/

/- Rulings 31, 32, 753, 3861:
1. Casting `Bulk Up` on a 4/4 `Rumbling Baloth` grants `+4/+0` -> 8/4; a subsequent minus-1/minus-1
   (`Locust Spray`) makes it 7/3 (not 6/3, confirming `+X/+0` locked at resolution, 3861).
2. Casting `Bulk Up` from graveyard via Flashback `{4}{R}{R}` keeps its stack MV at 2 (753)
   and exiles it on resolution instead of returning to graveyard (31, 32). -/
#guard
  let g0 := addPermanent (withRedMana
    (addToHand (addToHand soaMain bulkUp ⟨0⟩) locustSpray ⟨0⟩) ⟨0⟩ 8)
    rumblingBaloth ⟨0⟩ ⟨0⟩
  let bu := handCardNamed g0 ⟨0⟩ "Bulk Up"
  let bal := namedPermanent g0 "Rumbling Baloth"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ bu.id (.permanent bal.id)) ⟨0⟩ .pay) 20
  let doubledOk := g1.power (namedPermanent g1 "Rumbling Baloth") == 8 &&
    g1.toughness (namedPermanent g1 "Rumbling Baloth") == 4
  let g1 := withBlackMana g1 ⟨0⟩ 1
  let ls := handCardNamed g1 ⟨0⟩ "Locust Spray"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ ls.id (.permanent bal.id)) ⟨0⟩ .pay) 20
  let lockedPumpOk := g2.power (namedPermanent g2 "Rumbling Baloth") == 7 &&
    g2.toughness (namedPermanent g2 "Rumbling Baloth") == 3
  -- Flashback Bulk Up from graveyard
  let buGy := namedGraveyardCard g2 ⟨0⟩ "Bulk Up"
  let g3 := mustApply (proposeTargeted g2 ⟨0⟩ buGy.id (.permanent bal.id)) ⟨0⟩ .pay
  let stackMv2 := match (g3.stack.back?).bind (g3.findObject? ·.objectId) with
    | some o => g3.objectManaValue o == 2
    | none => false
  let g4 := Idle.settle g3 20
  let flashbackExiled := inExile g4 "Bulk Up" && !inGraveyard g4 ⟨0⟩ "Bulk Up" &&
    g4.power (namedPermanent g4 "Rumbling Baloth") == 14
  doubledOk && lockedPumpOk && stackMv2 && flashbackExiled

/-! ## 3862 — `Crackle with Power` -/

/- Ruling 3862:
1. X = 1 costs `{3}{R}{R}` (5 mana) and deals 5 damage to 1 target.
2. X = 2 costs `{6}{R}{R}` (8 mana) and deals 10 damage to each of 2 targets. -/
#guard
  let g0 := addPermanent (withRedMana (addToHand soaMain crackleWithPower ⟨0⟩) ⟨0⟩ 5)
    rumblingBaloth ⟨1⟩ ⟨1⟩
  let cwp := handCardNamed g0 ⟨0⟩ "Crackle with Power"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cwp.id)) ⟨0⟩ (.chooseX 1))
    ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let g2 := Idle.settle g1 20
  let x1Ok := (g2.player ⟨0⟩).manaPool.total == 0 && (g2.player ⟨1⟩).life == 15
  -- X = 2: 8 mana, 10 damage to player 1 and 10 damage to Rumbling Baloth (destroying it)
  let gB0 := addPermanent (withRedMana (addToHand soaMain crackleWithPower ⟨0⟩) ⟨0⟩ 8)
    rumblingBaloth ⟨1⟩ ⟨1⟩
  let cwp2 := handCardNamed gB0 ⟨0⟩ "Crackle with Power"
  let bal := namedPermanent gB0 "Rumbling Baloth"
  let gB1 := mustApply (mustApply (mustApply (mustApply gB0 ⟨0⟩ (.cast cwp2.id)) ⟨0⟩ (.chooseX 2))
    ⟨0⟩ (.targets #[.player ⟨1⟩, .permanent bal.id])) ⟨0⟩ .pay
  let gB2 := Idle.settle gB1 20
  let x2Ok := (gB2.player ⟨0⟩).manaPool.total == 0 && (gB2.player ⟨1⟩).life == 10 &&
    !onBattlefield gB2 "Rumbling Baloth"
  x1Ok && x2Ok

/-! ## 3863 — `Daze` -/

/- Ruling 3863: Casting `Daze` by returning an Island to hand (alternative cost) keeps its stack
mana value at 2 and counters target spell unless its controller pays `{1}`. -/
#guard
  let g0 := addPermanent (withRedMana (addToHand (addToHand soaMain shock ⟨0⟩) daze ⟨1⟩) ⟨0⟩ 1)
    island ⟨1⟩ ⟨1⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let g1 := mustApply g1 ⟨0⟩ .pass
  let shStack := (g1.stack.back?).get!.objectId
  let dz := handCardNamed g1 ⟨1⟩ "Daze"
  let isl := namedPermanent g1 "Island"
  let g2 := mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast dz.id))
    ⟨1⟩ (.announceAlternativeCast true)) ⟨1⟩ (.target (.card shStack))
  let g2 := if g2.pending == .activateManaAbilities ⟨1⟩ then mustApply g2 ⟨1⟩ .pay else g2
  let g2 := match g2.pending with
    | .resolutionChoice p _ => mustApply g2 p (.choosePermanents #[isl.id])
    | _ => g2
  let dazeMv2 := match (g2.stack.back?).bind (g2.findObject? ·.objectId) with
    | some o => g2.objectManaValue o == 2
    | none => false
  let g3 := Idle.settle g2 30
  dazeMv2 && inHand g3 ⟨1⟩ "Island" && inGraveyard g3 ⟨0⟩ "Shock" && (g3.player ⟨1⟩).life == 20

/-! ## 3864–3865 — `Deflecting Palm` -/

/- Rulings 3864 & 3865:
1. Non-targeted choice on resolution works on opponent's **hexproof** 4/4 attacker; its combat
   damage is prevented and `Deflecting Palm` deals 4 damage to opponent (3864).
2. Noncombat source (`Lightning Bolt` on stack): prevented and deals 3 to opponent, AND expires
   after that one prevented event (a second Bolt is NOT prevented).
3. CR 616.1 (3865): With both `Deflecting Palm` and another prevention effect (`Prevent the next 2
   damage` / `Prevent all damage`) applying to the same damage to you, you get `.chooseReplacement`
   and choose which applies first! -/
#guard
  -- 1. Hexproof attacking creature: combat damage prevented and dealt to opponent (3864)
  let hexBeast : CardDef :=
    fromOracle ["Hexproof Beast", "{3}{G}", "Creature — Beast", "4/4", "Hexproof"]
  let g0 := addPermanent soaMain hexBeast ⟨1⟩ ⟨1⟩
  let gOpp := skipTo g0 .beginningOfCombat 120
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .beginningOfCombat 120 else gOpp
  let g1 := withRedMana (withWhiteMana (addToHand gOpp deflectingPalm ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let g1 := mustApply g1 ⟨1⟩ .pass
  let dp := handCardNamed g1 ⟨0⟩ "Deflecting Palm"
  let hb := namedPermanent g1 "Hexproof Beast"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast dp.id)) ⟨0⟩ .pay)
  let g3 := match g2.pending with
    | .resolutionChoice p _ => mustApply g2 p (.choosePermanents #[hb.id])
    | _ => g2
  let g4 := passBoth (Idle.settle g3 20)
  let g5 := mustApply g4 ⟨1⟩ (.declareAttackers #[hb.id])
  let g6 := mustApply (passBoth g5) ⟨0⟩ (.declareBlockers #[])
  let g7 := Idle.settle (passBoth g6) 30
  let combatReflectOk := (g7.player ⟨0⟩).life == 20 && (g7.player ⟨1⟩).life == 16
  -- 2. Noncombat spell damage on stack + one-shot expiry
  let gN0 := withRedMana (withWhiteMana
    (addToHand (addToHand (addToHand soaMain lightningBolt ⟨1⟩) lightningBolt ⟨1⟩) deflectingPalm ⟨0⟩)
    ⟨0⟩ 1) ⟨0⟩ 1
  let gN0 := withRedMana gN0 ⟨1⟩ 2
  let gN1 := mustApply gN0 ⟨0⟩ .pass
  let bolt1 := handCardNamed gN1 ⟨1⟩ "Lightning Bolt"
  let gN2 := mustApply (proposeTargeted gN1 ⟨1⟩ bolt1.id (.player ⟨0⟩)) ⟨1⟩ .pay
  let bolt1StackId := (gN2.stack.back?).get!.objectId
  let gN2 := mustApply gN2 ⟨1⟩ .pass
  let dpN := handCardNamed gN2 ⟨0⟩ "Deflecting Palm"
  let gN3 := passBoth (mustApply (mustApply gN2 ⟨0⟩ (.cast dpN.id)) ⟨0⟩ .pay)
  let gN4 := match gN3.pending with
    | .resolutionChoice p _ => mustApply gN3 p (.choosePermanents #[bolt1StackId])
    | _ => gN3
  let gN5 := Idle.settle gN4 30
  let firstBoltReflected := (gN5.player ⟨0⟩).life == 20 && (gN5.player ⟨1⟩).life == 17
  -- Second Bolt is NOT prevented (next-time-only consumed)
  let gN6 := mustApply gN5 ⟨0⟩ .pass
  let bolt2 := handCardNamed gN6 ⟨1⟩ "Lightning Bolt"
  let gN7 := Idle.settle (mustApply (proposeTargeted gN6 ⟨1⟩ bolt2.id (.player ⟨0⟩)) ⟨1⟩ .pay) 30
  let secondBoltHits := (gN7.player ⟨0⟩).life == 17 && (gN7.player ⟨1⟩).life == 17
  -- 3. Ruling 3865 (CR 616.1): Deflecting Palm + Comeuppance -> affected player chooses order!
  let gR0 := withRedMana (withWhiteMana
    (addToHand (addToHand (addToHand soaMain deflectingPalm ⟨0⟩) comeuppance ⟨0⟩) lightningBolt ⟨1⟩)
    ⟨0⟩ 6) ⟨0⟩ 2
  let gR0 := withRedMana gR0 ⟨1⟩ 1
  let com := handCardNamed gR0 ⟨0⟩ "Comeuppance"
  let gR1 := Idle.settle (mustApply (mustApply gR0 ⟨0⟩ (.cast com.id)) ⟨0⟩ .pay) 20
  let gR1 := mustApply gR1 ⟨0⟩ .pass
  let bR := handCardNamed gR1 ⟨1⟩ "Lightning Bolt"
  let gR2 := mustApply (proposeTargeted gR1 ⟨1⟩ bR.id (.player ⟨0⟩)) ⟨1⟩ .pay
  let bRId := (gR2.stack.back?).get!.objectId
  let gR2 := mustApply gR2 ⟨1⟩ .pass
  let dpR := handCardNamed gR2 ⟨0⟩ "Deflecting Palm"
  let gR3 := passBoth (mustApply (mustApply gR2 ⟨0⟩ (.cast dpR.id)) ⟨0⟩ .pay)
  let gR4 := match gR3.pending with
    | .resolutionChoice p _ => mustApply gR3 p (.choosePermanents #[bRId])
    | _ => gR3
  let gR5 := passBoth gR4
  let choiceOffered :=
    match gR5.pending with
    | .chooseReplacement p choices => p == ⟨0⟩ && choices.size ≥ 2
    | _ => false
  combatReflectOk && firstBoltReflected && secondBoltHits && choiceOffered

/- CR 120.7: `Deflecting Palm`'s candidate list includes permanents, spells on the stack,
objects referred to by objects on the stack (such as a sacrificed creature whose activated
damage ability is on the stack), and face-up objects in the command zone, while EXCLUDING
unreferenced cards in graveyards and exile. Choosing the sacrificed creature in the graveyard
prevents its stacked ability's damage and reflects it to its controller. -/
#guard
  let sacPinger : CardDef :=
    fromOracle ["Sac Pinger", "{R}", "Creature — Goblin", "1/1",
      "Sacrifice Sac Pinger: Sac Pinger deals 2 damage to target player."]
  let g0 := addPermanent (addPermanent (addToGraveyard (insertObject
    (withRedMana (withWhiteMana (addToHand (addToHand soaMain deflectingPalm ⟨0⟩) lightningBolt ⟨1⟩)
      ⟨0⟩ 2) ⟨0⟩ 2)
    rumblingBaloth ⟨1⟩ .exile) hillGiant ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) sacPinger ⟨1⟩ ⟨1⟩
  let g0 := withRedMana g0 ⟨1⟩ 2
  let g1 := mustApply g0 ⟨0⟩ .pass
  -- P1 activates Sac Pinger (sacrificing it to graveyard; ability is now on the stack)
  let sp := namedPermanent g1 "Sac Pinger"
  let g2 := mustApply (mustApply g1 ⟨1⟩ (.activate sp.id 0)) ⟨1⟩ (.target (.player ⟨0⟩))
  let g2 := if g2.pending == .activateManaAbilities ⟨1⟩ then mustApply g2 ⟨1⟩ .pay else g2
  -- P1 also casts Lightning Bolt targeting P0 while holding priority
  let bolt := handCardNamed g2 ⟨1⟩ "Lightning Bolt"
  let g3 := mustApply (proposeTargeted g2 ⟨1⟩ bolt.id (.player ⟨0⟩)) ⟨1⟩ .pay
  let g3 := mustApply g3 ⟨1⟩ .pass
  let dp := handCardNamed g3 ⟨0⟩ "Deflecting Palm"
  let g4 := passBoth (mustApply (mustApply g3 ⟨0⟩ (.cast dp.id)) ⟨0⟩ .pay)
  let bearId := (namedPermanent g4 "Grizzly Bears").id
  let boltStackId := (g4.stack.find? (fun se => (g4.object! se.objectId).name == "Lightning Bolt")).get!.objectId
  let sacGyId := (namedGraveyardCard g4 ⟨1⟩ "Sac Pinger").id
  let unrefGyId := (namedGraveyardCard g4 ⟨1⟩ "Hill Giant").id
  let unrefExId := (g4.objects.find? (fun o => o.zone == .exile && o.name == "Rumbling Baloth")).get!.id
  let (candsOk, g5) :=
    match g4.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      let ok :=
        spec.candidates.contains bearId &&
        spec.candidates.contains boltStackId &&
        spec.candidates.contains sacGyId &&
        !spec.candidates.contains unrefGyId &&
        !spec.candidates.contains unrefExId
      -- Choose Sac Pinger in graveyard -> its stacked ability's 2 damage is prevented & reflected!
      (ok, Idle.settle (mustApply g4 p (.choosePermanents #[sacGyId])) 40)
    | _ => (false, g4)
  -- Bolt (3) hits P0 (20 -> 17); Sac Pinger's 2 damage is prevented and reflected to P1 (20 -> 18)!
  let reflectedSacAbilityOk := (g5.player ⟨0⟩).life == 17 && (g5.player ⟨1⟩).life == 18
  -- Face-up commander in command zone is also a legal CR 120.7 damage source
  let cmdCard : CardDef :=
    fromOracle ["Zone Commander", "{2}{R}", "Legendary Creature — Wizard", "2/2"]
  let gC0 := commanderSoaMain cmdCard cmdCard
  let cmdId := (gC0.objects.find? fun o => o.zone == .command && o.owner == ⟨1⟩).get!.id
  let gC1 := withRedMana (withWhiteMana (addToHand gC0 deflectingPalm ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let dpC := handCardNamed gC1 ⟨0⟩ "Deflecting Palm"
  let gC2 := passBoth (mustApply (mustApply gC1 ⟨0⟩ (.cast dpC.id)) ⟨0⟩ .pay)
  let cmdAllowed :=
    match gC2.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates.contains cmdId
    | _ => false
  candsOk && reflectedSacAbilityOk && cmdAllowed

/-! ## 3866–3868 — `Disdainful Stroke` & `Force of Will` -/

/- Rulings 3866, 3867, 3868:
1. Face-down morph spell on stack has MV 0 -> `Disdainful Stroke` cannot target it (3866).
2. `Stargaze` (`{X}{B}{B}`) with X = 1 (MV 3) cannot be targeted by `Disdainful Stroke`;
   with X = 2 (MV 4) it CAN be targeted and countered (3867).
3. `Force of Will` cast via alternative cost (pay 1 life + exile a blue card from hand)
   has MV 5 on the stack -> CAN be targeted and countered by `Disdainful Stroke` (3868)! -/
#guard
  -- 1. Face-down morph spell (printed MV 5, face-down MV 0) rejected by Disdainful Stroke (3866)
  let bigMorph : CardDef :=
    fromOracle ["Big Morph", "{4}{G}", "Creature — Beast", "5/5", "Morph {4}{G}"]
  let gM0 := withBlueMana (withGreenMana
    (addToHand (addToHand soaMain bigMorph ⟨0⟩) disdainfulStroke ⟨1⟩) ⟨0⟩ 5) ⟨1⟩ 2
  let bm := handCardNamed gM0 ⟨0⟩ "Big Morph"
  let gM1 := mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast bm.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gM1 := mustApply gM1 ⟨0⟩ .pass
  let bmStack := (gM1.stack.back?).get!.objectId
  let dsM := handCardNamed gM1 ⟨1⟩ "Disdainful Stroke"
  let faceDownRejected :=
    !(gM1.apply ⟨1⟩ (.cast dsM.id) >>= (·.apply ⟨1⟩ (.target (.card bmStack)))).isOk
  -- 2. Stargaze X=1 (MV 3) rejected, X=2 (MV 4) accepted and countered (3867)
  let gX1 := withBlueMana (withBlackMana
    (addToHand (addToHand soaMain stargaze ⟨0⟩) disdainfulStroke ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 2
  let sg1 := handCardNamed gX1 ⟨0⟩ "Stargaze"
  let gX1b := mustApply (mustApply (mustApply gX1 ⟨0⟩ (.cast sg1.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay
  let gX1b := mustApply gX1b ⟨0⟩ .pass
  let sg1Stack := (gX1b.stack.back?).get!.objectId
  let ds1 := handCardNamed gX1b ⟨1⟩ "Disdainful Stroke"
  let x1Rejected :=
    !(gX1b.apply ⟨1⟩ (.cast ds1.id) >>= (·.apply ⟨1⟩ (.target (.card sg1Stack)))).isOk
  let gX2 := withBlueMana (withBlackMana
    (addToHand (addToHand soaMain stargaze ⟨0⟩) disdainfulStroke ⟨1⟩) ⟨0⟩ 5) ⟨1⟩ 2
  let sg2 := handCardNamed gX2 ⟨0⟩ "Stargaze"
  let gX2b := mustApply (mustApply (mustApply gX2 ⟨0⟩ (.cast sg2.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  let gX2b := mustApply gX2b ⟨0⟩ .pass
  let sg2Stack := (gX2b.stack.back?).get!.objectId
  let ds2 := handCardNamed gX2b ⟨1⟩ "Disdainful Stroke"
  let gX2c := Idle.settle (mustApply (proposeTargeted gX2b ⟨1⟩ ds2.id (.card sg2Stack)) ⟨1⟩ .pay) 20
  let x2Countered := inGraveyard gX2c ⟨0⟩ "Stargaze" && (gX2c.player ⟨0⟩).life == 20
  -- 3. Force of Will alt-cast (pay 1 life + exile Sleight of Hand): MV is still 5 -> targetable by Disdainful Stroke (3868)
  let gF0 := withRedMana (withBlueMana
    (addToHand (addToHand (addToHand (addToHand soaMain shock ⟨0⟩) disdainfulStroke ⟨0⟩)
      forceOfWill ⟨1⟩) sleightOfHand ⟨1⟩) ⟨0⟩ 2) ⟨0⟩ 1
  let shF := handCardNamed gF0 ⟨0⟩ "Shock"
  let gF1 := mustApply (proposeTargeted gF0 ⟨0⟩ shF.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let gF1 := mustApply gF1 ⟨0⟩ .pass
  let shFStack := (gF1.stack.back?).get!.objectId
  let fow := handCardNamed gF1 ⟨1⟩ "Force of Will"
  let soh := handCardNamed gF1 ⟨1⟩ "Sleight of Hand"
  let gF2 := mustApply (mustApply (mustApply (mustApply gF1 ⟨1⟩ (.cast fow.id))
    ⟨1⟩ (.announceAlternativeCast true)) ⟨1⟩ (.target (.card shFStack))) ⟨1⟩ .pay
  let gF2 := match gF2.pending with
    | .resolutionChoice p _ => mustApply gF2 p (.choosePermanents #[soh.id])
    | _ => gF2
  let fowStack := (gF2.stack.back?).get!.objectId
  let fowMv5 := gF2.objectManaValue (gF2.object! fowStack) == 5 &&
    (gF2.player ⟨1⟩).life == 19 && inExile gF2 "Sleight of Hand"
  let gF3 := mustApply gF2 ⟨1⟩ .pass
  let dsF := handCardNamed gF3 ⟨0⟩ "Disdainful Stroke"
  let gF4 := Idle.settle (mustApply (proposeTargeted gF3 ⟨0⟩ dsF.id (.card fowStack)) ⟨0⟩ .pay) 30
  let fowCounteredAndShockResolved := inGraveyard gF4 ⟨1⟩ "Force of Will" && (gF4.player ⟨1⟩).life == 17
  faceDownRejected && x1Rejected && x2Countered && fowMv5 && fowCounteredAndShockResolved

end Mtg.Engine.SoaRulingTests.Part2

-- Merged from SoaOracleTests3.lean
/-
# Engine behavior for Secrets of Strixhaven Mystical Archive (SOA) judge rulings (part 3)

Live `Game` checks for official Gatherer SOA Oracle rulings (`3869–3898`, plus shared rulings):
- **`Glimpse of Nature`** (`3869`): delayed draw trigger resolves before the creature spell
  that triggered it, even if that creature spell is countered.
- **`Jeska's Will`** (`3870–3872`): counts opponent's hand on resolution; controlling a
  commander enables both modes; land timing and spell costs still apply to exiled cards;
  unplayed exiled cards remain exiled.
- **`Knockout Maneuver`** (`3873–3874`): requires both targets to cast; illegal opponent
  target skips damage while still putting `+1/+1` counter; illegal own target skips both.
- **`Living End`** (`3875–3877`): no normal cast, cast via Suspend 3; black color indicator;
  simultaneous exile -> sacrifice -> return; replacement-exiled sacrificed creatures are
  NOT returned.
- **`Return the Favor`** (`3878–3886`): Spree mode 0 copies spells/abilities preserving X,
  divided damage, modes, paid kicker, and activation cost choices without triggering cast
  triggers and with optional new targets; mode 1 rejects multi-target spells even with
  illegal targets and must change target on resolution if a legal alternative exists.
- **`Shamanic Revelation`** (`3887`): Ferocious life gain finishes before draw triggers go
  on the stack.
- **`Smallpox`** (`3888–3890`): sequential simultaneous steps (life -> discard -> APNAP
  creature sac -> APNAP land sac); lands see creature sacrifice while creatures don't see
  land sacrifice; all triggers wait until resolution finishes.
- **`Stargaze`** (`3891–3892`): fewer than X cards all go to hand (0 to graveyard) and still
  lose X life; fewer than 2X cards looks at whole library and still loses X life.
- **`Triumph of the Hordes`** (`3893`): multiple instances of infect are redundant.
- **`Vampiric Tutor`** (`3894`): shuffle and put on top is a single action, losing 2 life.
- **`Veil of Summer`** (`3895–3897`): counterable before resolution; draws at most 1 card;
  counterspells still target uncounterable spells and resolve additional effects; hexproof
  from blue and from black.
- **`Winds of Abandon`** (`3898`): Overload exiles each creature opponents control; exiled
  commander redirected to command zone still counts as "exiled this way" for basic search.
-/

namespace Mtg.Engine.SoaRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def soaMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToUpkeep3 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .upkeep 160
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .upkeep 160

private def commanderSoaMain3 (cmd0 cmd1 : CardDef) : Game :=
  let deck := Array.replicate 40 mountain
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck, commanders := #[cmd0], hasCommander := true },
      { name := "P1", deck, commanders := #[cmd1], hasCommander := true }
    ]
    format := .limited
    seed := 20260906
    startingPlayer := some 0
  }
  let g :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 60
    | .error e => panic! e
  emptyHand (emptyHand g ⟨0⟩) ⟨1⟩

/-! ## 3869 — `Glimpse of Nature` -/

/- Ruling 3869: After resolving `Glimpse of Nature`, casting `Grizzly Bears` stacks the delayed
draw trigger above `Grizzly Bears`. Countering `Grizzly Bears` with `Force of Will` still lets
the draw trigger resolve and draw a card! -/
#guard
  let g0 := addToLibraryTop (emptyLibrary soaMain3 ⟨0⟩) forest ⟨0⟩
  let g0 := withGreenMana (addToHand (addToHand (addToHand (addToHand g0 glimpseOfNature ⟨0⟩)
    grizzlyBears ⟨0⟩) forceOfWill ⟨1⟩) sleightOfHand ⟨1⟩) ⟨0⟩ 4
  let gn := handCardNamed g0 ⟨0⟩ "Glimpse of Nature"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gn.id)) ⟨0⟩ .pay) 20
  let bear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay
  -- Stack has Grizzly Bears at bottom (index 0) and Glimpse draw trigger on top (index 1)
  let triggerAboveBear := g2.stack.size == 2
  let bearStackId := g2.stack[0]!.objectId
  -- P0 passes; P1 counters Grizzly Bears with Force of Will alt-cast
  let g3 := mustApply g2 ⟨0⟩ .pass
  let fow := handCardNamed g3 ⟨1⟩ "Force of Will"
  let soh := handCardNamed g3 ⟨1⟩ "Sleight of Hand"
  let g4 := mustApply (mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast fow.id))
    ⟨1⟩ (.announceAlternativeCast true)) ⟨1⟩ (.target (.card bearStackId))) ⟨1⟩ .pay
  let g4 := match g4.pending with
    | .resolutionChoice p _ => mustApply g4 p (.choosePermanents #[soh.id])
    | _ => g4
  let g5 := Idle.settle g4 30
  triggerAboveBear && !onBattlefield g5 "Grizzly Bears" &&
    inGraveyard g5 ⟨0⟩ "Grizzly Bears" && inHand g5 ⟨0⟩ "Forest"

/-! ## 3870–3872 — `Jeska's Will` -/

/- Rulings 3870, 3871, 3872:
1. Opponent starts with 2 cards in hand, casts an instant in response (leaving 1 card on
   resolution): mode 0 adds `{R}` equal to resolution-time hand size (1, not 2, 3871).
2. With a commander, choosing both modes exiles top 3 (`Mountain`, `Shock`, `Grizzly Bears`).
   Playing the exiled `Mountain` uses the turn's land play (blocking a second land play, 3872);
   unplayed `Grizzly Bears` remains in exile after end of turn (3870). -/
#guard
  -- 1. Resolution-time hand count (3871)
  let g0 := withRedMana (withRedMana
    (addToHand (addToHand (addToHand soaMain3 jeskasWill ⟨0⟩) shock ⟨1⟩) mountain ⟨1⟩)
    ⟨0⟩ 3) ⟨1⟩ 1
  let jw := handCardNamed g0 ⟨0⟩ "Jeska's Will"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast jw.id))
    ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  -- Opponent casts Shock in response, dropping hand from 2 to 1 before Jeska's Will resolves!
  let g2 := mustApply g1 ⟨0⟩ .pass
  let oppSh := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := mustApply (proposeTargeted g2 ⟨1⟩ oppSh.id (.player ⟨0⟩)) ⟨1⟩ .pay
  let g4 := Idle.settle g3 30
  let resCountOk := (g4.player ⟨0⟩).manaPool.total == 1
  -- 2. Commander both modes + land timing (3872) + unplayed remains exiled (3870)
  let redCmd : CardDef :=
    fromOracle ["Red Commander", "{1}{R}", "Legendary Creature — Goblin", "2/2"]
  let gC0 := commanderSoaMain3 redCmd redCmd
  let cmd0 := (gC0.objects.find? fun o => o.zone == .command && o.owner == ⟨0⟩).get!
  let gC1 := Idle.settle (mustApply (mustApply (withRedMana gC0 ⟨0⟩ 6) ⟨0⟩ (.cast cmd0.id)) ⟨0⟩ .pay) 20
  let gC1 := addToLibraryTop (addToLibraryTop (addToLibraryTop (emptyLibrary gC1 ⟨0⟩)
    grizzlyBears ⟨0⟩) shock ⟨0⟩) mountain ⟨0⟩
  let gC1 := addToHand (addToHand (addToHand gC1 jeskasWill ⟨0⟩) mountain ⟨1⟩) mountain ⟨1⟩
  let jwC := handCardNamed gC1 ⟨0⟩ "Jeska's Will"
  let gC2 := mustApply (mustApply (mustApply (mustApply (mustApply gC1 ⟨0⟩ (.cast jwC.id))
    ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gC3 := Idle.settle gC2 30
  -- Play exiled Mountain -> succeeds; second land play is blocked (3872)!
  let exMtn := (gC3.objects.find? fun o => o.zone == .exile && o.name == "Mountain").get!
  let gC4 := mustApply gC3 ⟨0⟩ (.playLand exMtn.id)
  let gC4 := addToHand gC4 forest ⟨0⟩
  let secondLandBlocked := !(gC4.apply ⟨0⟩ (.playLand (handCardNamed gC4 ⟨0⟩ "Forest").id)).isOk
  -- Cast exiled Shock spending 1 of the {R}{R} added by mode 0
  let exSh := (gC4.objects.find? fun o => o.zone == .exile && o.name == "Shock").get!
  let gC5 := Idle.settle (mustApply (proposeTargeted gC4 ⟨0⟩ exSh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  -- Advance to next turn: unplayed Grizzly Bears stays exiled (3870)
  let gNext := advanceToUpkeep3 gC5 ⟨1⟩
  let unplayedStaysExiled := inExile gNext "Grizzly Bears" && !onBattlefield gNext "Grizzly Bears"
  resCountOk && onBattlefield gC4 "Mountain" && secondLandBlocked &&
    (gC5.player ⟨1⟩).life == 18 && unplayedStaysExiled

/-! ## 3873–3874 — `Knockout Maneuver` -/

/- Rulings 3873 & 3874:
1. Missing an opponent's creature prevents casting (3874).
2. Normal resolution: 2/2 `Grizzly Bears` gets +1/+1 counter (3/3) then deals 3 to opponent's 3/3 `Hill Giant` (killing it).
3. Opponent's target leaves in response: your `Grizzly Bears` STILL gets +1/+1 counter (3/3), no damage dealt (3873).
4. Your creature dies in response: no +1/+1 counter and opponent's `Hill Giant` takes 0 damage (3873). -/
#guard
  -- 1. Cannot cast without both targets (3874)
  let gNoOpp := addPermanent (withGreenMana (addToHand soaMain3 knockoutManeuver ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let kmNo := handCardNamed gNoOpp ⟨0⟩ "Knockout Maneuver"
  let cantCastWithoutBoth := !(gNoOpp.apply ⟨0⟩ (.cast kmNo.id)).isOk
  -- 2. Normal resolution
  let gN0 := addPermanent (addPermanent (withGreenMana (addToHand soaMain3 knockoutManeuver ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let kmN := handCardNamed gN0 ⟨0⟩ "Knockout Maneuver"
  let bN := namedPermanent gN0 "Grizzly Bears"
  let hN := namedPermanent gN0 "Hill Giant"
  let gN1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gN0 ⟨0⟩ (.cast kmN.id))
    ⟨0⟩ (.target (.permanent bN.id))) ⟨0⟩ (.target (.permanent hN.id))) ⟨0⟩ .pay) 20
  let normalOk := counters gN1 "Grizzly Bears" == 1 && !onBattlefield gN1 "Hill Giant"
  -- 3. Opponent's creature dies in response: our creature STILL gets +1/+1 counter (3873)
  let gI0 := addPermanent (addPermanent (withGreenMana (withRedMana
    (addToHand (addToHand soaMain3 knockoutManeuver ⟨0⟩) lightningBolt ⟨1⟩) ⟨1⟩ 1) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let kmI := handCardNamed gI0 ⟨0⟩ "Knockout Maneuver"
  let bI := namedPermanent gI0 "Grizzly Bears"
  let hI := namedPermanent gI0 "Hill Giant"
  let gI1 := mustApply (mustApply (mustApply (mustApply gI0 ⟨0⟩ (.cast kmI.id))
    ⟨0⟩ (.target (.permanent bI.id))) ⟨0⟩ (.target (.permanent hI.id))) ⟨0⟩ .pay
  let gI1 := mustApply gI1 ⟨0⟩ .pass
  let boltI := handCardNamed gI1 ⟨1⟩ "Lightning Bolt"
  let gI2 := Idle.settle (mustApply (proposeTargeted gI1 ⟨1⟩ boltI.id (.permanent hI.id)) ⟨1⟩ .pay) 30
  let oppIllegalStillCounter := counters gI2 "Grizzly Bears" == 1 && !onBattlefield gI2 "Hill Giant"
  -- 4. Our creature dies in response: opponent's Hill Giant takes 0 damage and survives (3873)
  let gI3 := Idle.settle (mustApply (proposeTargeted gI1 ⟨1⟩ boltI.id (.permanent bI.id)) ⟨1⟩ .pay) 30
  let ownIllegalNoDamage := !onBattlefield gI3 "Grizzly Bears" && onBattlefield gI3 "Hill Giant" &&
    (namedPermanent gI3 "Hill Giant").status.damage == 0
  cantCastWithoutBoth && normalOk && oppIllegalStillCounter && ownIllegalNoDamage

/-! ## 3875–3877 — `Living End` -/

/- Rulings 3875, 3876, 3877:
1. `Living End` has black color indicator (3876), cannot be cast normally from hand, and can be
   suspended (`Suspend 3—{2}{B}{B}`), ticking down 3 time counters across upkeeps and casting free.
2. Simultaneous exile -> sacrifice -> return (3877): creatures in graveyards return to the
   battlefield while previously-battlefield creatures are sacrificed to graveyards.
3. With an exile-instead-of-graveyard replacement (`Leyline of the Void`-style static) on
   opponent's cards, opponent's sacrificed battlefield creature is exiled instead of going to
   graveyard and is NOT returned to the battlefield (3875)! -/
#guard
  let colorIndOk := livingEnd.manaCost == ManaCost.empty && livingEnd.colors == ColorSet.singleton .black
  let g0 := addPermanent (addPermanent (addToGraveyard (addToGraveyard
    (withBlackMana (addToHand soaMain3 livingEnd ⟨0⟩) ⟨0⟩ 4)
    rumblingBaloth ⟨0⟩) hillGiant ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let le := handCardNamed g0 ⟨0⟩ "Living End"
  let cantNormalCast := !(g0.apply ⟨0⟩ (.cast le.id)).isOk
  -- Suspend Living End (3 time counters)
  let g1 := mustApply g0 ⟨0⟩ (.suspend le.id)
  let suspendedOk := inExile g1 "Living End"
  -- Tick through 3 of P0's upkeeps so last time counter is removed and Living End casts free!
  let gU1 := Idle.settle (advanceToUpkeep3 g1 ⟨0⟩) 40
  let gU2 := Idle.settle (advanceToUpkeep3 gU1 ⟨0⟩) 40
  let gU3 := passBoth (passBoth (advanceToUpkeep3 gU2 ⟨0⟩))
  let leEx := (gU3.objects.find? fun o => o.zone == .exile && o.name == "Living End").get!
  let gRes := Idle.settle (mustApply gU3 ⟨0⟩ (.cast leEx.id)) 60
  let swapOk :=
    onBattlefield gRes "Rumbling Baloth" && onBattlefield gRes "Hill Giant" &&
    !onBattlefield gRes "Grizzly Bears" &&
    inGraveyard gRes ⟨0⟩ "Grizzly Bears" && inGraveyard gRes ⟨1⟩ "Grizzly Bears"
  -- Ruling 3875: With exile-instead-of-graveyard replacement for opponent's creatures,
  -- opponent's sacrificed Grizzly Bears is exiled (NOT returned to battlefield)!
  let exileReplEnch : CardDef :=
    fromOracle [
      "Void Test", "{2}{B}{B}", "Enchantment",
      "If a card would be put into an opponent's graveyard from anywhere, exile it instead."
    ]
  let gV0 := addPermanent (addPermanent (addToGraveyard
    (withBlackMana (addToHand soaMain3 livingEnd ⟨0⟩) ⟨0⟩ 4)
    rumblingBaloth ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) exileReplEnch ⟨0⟩ ⟨0⟩
  let leV := handCardNamed gV0 ⟨0⟩ "Living End"
  let gV1 := mustApply gV0 ⟨0⟩ (.suspend leV.id)
  let gVU1 := Idle.settle (advanceToUpkeep3 gV1 ⟨0⟩) 40
  let gVU2 := Idle.settle (advanceToUpkeep3 gVU1 ⟨0⟩) 40
  let gVU3 := passBoth (passBoth (advanceToUpkeep3 gVU2 ⟨0⟩))
  let leExV := (gVU3.objects.find? fun o => o.zone == .exile && o.name == "Living End").get!
  let gVRes := Idle.settle (mustApply gVU3 ⟨0⟩ (.cast leExV.id)) 60
  let replExiledNotReturned :=
    onBattlefield gVRes "Rumbling Baloth" &&
    !onBattlefield gVRes "Grizzly Bears" && inExile gVRes "Grizzly Bears"
  colorIndOk && cantNormalCast && suspendedOk && swapOk && replExiledNotReturned

/-! ## 3878–3886 — `Return the Favor` -/

/- Rulings 3879, 3881, 3882, 3884, 3885: Return the Favor mode 0 (Copy):
1. Copying kicked `Burst Lightning` (4 damage) preserves kicked status (3882), lets you choose
   new targets (3884), and does NOT trigger `"Whenever you cast a spell"` (3885)!
2. Copying `Crackle with Power` (X = 1, 5 damage) preserves X = 1 (3879)!
3. Copying modal `Brotherhood's End` (mode 1: destroy artifacts MV ≤ 3) keeps mode 1 (3881)! -/
#guard
  let castWatcher : CardDef :=
    fromOracle ["Cast Counter", "{1}{U}", "Creature — Wizard", "1/1",
      "Whenever you cast a spell, you gain 3 life."]
  -- 1. Copy kicked Burst Lightning: kicked preserved (4+4=8 dmg), new target works, copy does NOT trigger cast watcher (only 2 casts: BL + RTF = +6 life, not +9!)
  let g0 := addPermanent (withRedMana
    (addToHand (addToHand soaMain3 burstLightning ⟨0⟩) returnTheFavor ⟨0⟩) ⟨0⟩ 10)
    castWatcher ⟨0⟩ ⟨0⟩
  let bl := handCardNamed g0 ⟨0⟩ "Burst Lightning"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bl.id))
    ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let blStackId := g1.stack[0]!.objectId
  let rtf := handCardNamed g1 ⟨0⟩ "Return the Favor"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast rtf.id)) ⟨0⟩ (.chooseMode 0)
  let g2 := if g2.pending == .chooseMode ⟨0⟩ then mustApply g2 ⟨0⟩ .decline else g2
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.card blStackId))) ⟨0⟩ .pay
  let g4 := Idle.settle g3 40
  -- Kicked BL (4) + Copy of kicked BL (4) = 8 dmg to P1 (20 -> 12); Cast Counter triggered twice (BL + RTF -> 26 life, NOT 29)!
  let kickedAndNoCastTriggerOk := (g4.player ⟨1⟩).life == 12 && (g4.player ⟨0⟩).life == 26
  -- 2. Copy Crackle with Power (X = 1) -> preserves X = 1 (5 + 5 = 10 dmg to P1)!
  let gX0 := withRedMana (addToHand (addToHand soaMain3 crackleWithPower ⟨0⟩) returnTheFavor ⟨0⟩) ⟨0⟩ 10
  let cwp := handCardNamed gX0 ⟨0⟩ "Crackle with Power"
  let gX1 := mustApply (mustApply (mustApply (mustApply gX0 ⟨0⟩ (.cast cwp.id))
    ⟨0⟩ (.chooseX 1)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let cwpStack := gX1.stack[0]!.objectId
  let rtfX := handCardNamed gX1 ⟨0⟩ "Return the Favor"
  let gX2 := mustApply (mustApply gX1 ⟨0⟩ (.cast rtfX.id)) ⟨0⟩ (.chooseMode 0)
  let gX2 := if gX2.pending == .chooseMode ⟨0⟩ then mustApply gX2 ⟨0⟩ .decline else gX2
  let gX3 := Idle.settle (mustApply (mustApply gX2 ⟨0⟩ (.target (.card cwpStack))) ⟨0⟩ .pay) 40
  let xPreservedOk := (gX3.player ⟨1⟩).life == 10
  -- 3. Copy modal Brotherhood's End (mode 1: destroy artifacts MV ≤ 3) keeps mode 1 (creatures untouched!)
  let art1 : CardDef := fromOracle ["Small Relic", "{1}", "Artifact"]
  let gM0 := addPermanent (addPermanent (withRedMana
    (addToHand (addToHand soaMain3 brotherhoodsEnd ⟨0⟩) returnTheFavor ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨1⟩ ⟨1⟩) art1 ⟨1⟩ ⟨1⟩
  let be := handCardNamed gM0 ⟨0⟩ "Brotherhood's End"
  let gM1 := mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast be.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay
  let beStack := gM1.stack[0]!.objectId
  let rtfM := handCardNamed gM1 ⟨0⟩ "Return the Favor"
  let gM2 := mustApply (mustApply gM1 ⟨0⟩ (.cast rtfM.id)) ⟨0⟩ (.chooseMode 0)
  let gM2 := if gM2.pending == .chooseMode ⟨0⟩ then mustApply gM2 ⟨0⟩ .decline else gM2
  let gM3 := Idle.settle (mustApply (mustApply gM2 ⟨0⟩ (.target (.card beStack))) ⟨0⟩ .pay) 40
  let modalPreservedOk := !onBattlefield gM3 "Small Relic" && onBattlefield gM3 "Grizzly Bears"
  kickedAndNoCastTriggerOk && xPreservedOk && modalPreservedOk

/- Rulings 3878, 3880, 3883, 3886:
1. Mode 1 (single-target retarget) REJECTS a 2-target `Knockout Maneuver` even after one target
   becomes illegal (3878).
2. Mode 1 targeting opponent's `Lightning Bolt` aimed at P0 MUST change target to a different
   legal target (`⟨1⟩`), rejecting keeping `⟨0⟩` (3886)!
3. Mode 1 targeting a spell with NO other legal target (e.g. targeting the sole creature on the
   battlefield) leaves the target unchanged (3886).
4. Mode 0 copying an activated ability that sacrificed a creature (`{T}, Sacrifice a creature: ...`)
   or a divided-damage spell preserves the sacrifice choice / damage division (3880, 3883). -/
#guard
  -- 1. Mode 1 rejects 2-target Knockout Maneuver even when 1 target became illegal (3878)
  let g2T := addPermanent (addPermanent (withGreenMana (withRedMana
    (addToHand (addToHand (addToHand soaMain3 knockoutManeuver ⟨0⟩) lightningBolt ⟨0⟩) returnTheFavor ⟨0⟩)
    ⟨0⟩ 6) ⟨0⟩ 4) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let km := handCardNamed g2T ⟨0⟩ "Knockout Maneuver"
  let b2 := namedPermanent g2T "Grizzly Bears"
  let h2 := namedPermanent g2T "Hill Giant"
  let g2T1 := mustApply (mustApply (mustApply (mustApply g2T ⟨0⟩ (.cast km.id))
    ⟨0⟩ (.target (.permanent b2.id))) ⟨0⟩ (.target (.permanent h2.id))) ⟨0⟩ .pay
  let kmStack := g2T1.stack[0]!.objectId
  -- Kill Hill Giant so 1 of Knockout Maneuver's 2 targets is now illegal
  let bolt2 := handCardNamed g2T1 ⟨0⟩ "Lightning Bolt"
  let g2T2 := passBoth (mustApply (proposeTargeted g2T1 ⟨0⟩ bolt2.id (.permanent h2.id)) ⟨0⟩ .pay)
  let rtf2 := handCardNamed g2T2 ⟨0⟩ "Return the Favor"
  let multiTargetRejected :=
    match g2T2.apply ⟨0⟩ (.cast rtf2.id) >>= (·.apply ⟨0⟩ (.chooseMode 1)) with
    | .error _ => true
    | .ok g2T3 =>
      let g2T3 := if g2T3.pending == .chooseMode ⟨0⟩ then mustApply g2T3 ⟨0⟩ .decline else g2T3
      !(g2T3.apply ⟨0⟩ (.target (.card kmStack))).isOk
  -- 2. Mode 1 MUST change target of opponent's Lightning Bolt (rejects decline or keeping ⟨0⟩, accepts ⟨1⟩, 3886)
  let gRT0 := withRedMana (withRedMana
    (addToHand (addToHand soaMain3 returnTheFavor ⟨0⟩) lightningBolt ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 1
  let gRT1 := mustApply gRT0 ⟨0⟩ .pass
  let bOpp := handCardNamed gRT1 ⟨1⟩ "Lightning Bolt"
  let gRT2 := mustApply (proposeTargeted gRT1 ⟨1⟩ bOpp.id (.player ⟨0⟩)) ⟨1⟩ .pay
  let bOppStack := gRT2.stack[0]!.objectId
  let gRT2 := mustApply gRT2 ⟨1⟩ .pass
  let rtfRT := handCardNamed gRT2 ⟨0⟩ "Return the Favor"
  let gRT3 := mustApply (mustApply gRT2 ⟨0⟩ (.cast rtfRT.id)) ⟨0⟩ (.chooseMode 1)
  let gRT3 := if gRT3.pending == .chooseMode ⟨0⟩ then mustApply gRT3 ⟨0⟩ .decline else gRT3
  let gRT4 := passBoth (mustApply (mustApply gRT3 ⟨0⟩ (.target (.card bOppStack))) ⟨0⟩ .pay)
  -- Must change target: declining or keeping P0 (mode 0) is rejected; choosing P1 (mode 1) succeeds and bolts opponent!
  let declineRejected := !(gRT4.apply ⟨0⟩ .decline).isOk
  let sameTargetRejected := !(gRT4.apply ⟨0⟩ (.chooseMode 0)).isOk
  let gRT5 := Idle.settle (mustApply gRT4 ⟨0⟩ (.chooseMode 1)) 30
  let mustChangeOk := declineRejected && sameTargetRejected &&
    (gRT5.player ⟨0⟩).life == 20 && (gRT5.player ⟨1⟩).life == 17
  -- 3. Mode 1 with no other legal target leaves original target unchanged (3886)
  let onlyCrSpell : CardDef :=
    fromOracle ["Ping Only Creature", "{R}", "Instant", "Ping Only Creature deals 2 damage to target creature."]
  let gNoAlt := addPermanent (withRedMana
    (addToHand (addToHand soaMain3 onlyCrSpell ⟨0⟩) returnTheFavor ⟨0⟩) ⟨0⟩ 5)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let poc := handCardNamed gNoAlt ⟨0⟩ "Ping Only Creature"
  let soleBear := namedPermanent gNoAlt "Grizzly Bears"
  let gNoAlt1 := mustApply (proposeTargeted gNoAlt ⟨0⟩ poc.id (.permanent soleBear.id)) ⟨0⟩ .pay
  let pocStack := gNoAlt1.stack[0]!.objectId
  let rtfNA := handCardNamed gNoAlt1 ⟨0⟩ "Return the Favor"
  let gNoAlt2 := mustApply (mustApply gNoAlt1 ⟨0⟩ (.cast rtfNA.id)) ⟨0⟩ (.chooseMode 1)
  let gNoAlt2 := if gNoAlt2.pending == .chooseMode ⟨0⟩ then mustApply gNoAlt2 ⟨0⟩ .decline else gNoAlt2
  let gNoAlt3 := Idle.settle (mustApply (mustApply gNoAlt2 ⟨0⟩ (.target (.card pocStack))) ⟨0⟩ .pay) 30
  let noAltUnchangedOk := !onBattlefield gNoAlt3 "Grizzly Bears"
  -- 4. Mode 0 copies divided damage preserving division (3880) and copies sacrifice-cost activated ability (3883)
  let divSpell : CardDef :=
    fromOracle ["Split Fire", "{1}{R}", "Instant",
      "Split Fire deals 3 damage divided as you choose among one or two targets."]
  let gDiv0 := addPermanent (withRedMana
    (addToHand (addToHand soaMain3 divSpell ⟨0⟩) returnTheFavor ⟨0⟩) ⟨0⟩ 6)
    rumblingBaloth ⟨1⟩ ⟨1⟩
  let sf := handCardNamed gDiv0 ⟨0⟩ "Split Fire"
  let balD := namedPermanent gDiv0 "Rumbling Baloth"
  let gDiv1 := mustApply (mustApply (mustApply gDiv0 ⟨0⟩ (.cast sf.id))
    ⟨0⟩ (.divideDamage #[(.player ⟨1⟩, 2), (.permanent balD.id, 1)])) ⟨0⟩ .pay
  let sfStack := gDiv1.stack[0]!.objectId
  let rtfD := handCardNamed gDiv1 ⟨0⟩ "Return the Favor"
  let gDiv2 := mustApply (mustApply gDiv1 ⟨0⟩ (.cast rtfD.id)) ⟨0⟩ (.chooseMode 0)
  let gDiv2 := if gDiv2.pending == .chooseMode ⟨0⟩ then mustApply gDiv2 ⟨0⟩ .decline else gDiv2
  let gDiv3 := Idle.settle (mustApply (mustApply gDiv2 ⟨0⟩ (.target (.card sfStack))) ⟨0⟩ .pay) 40
  let divPreservedOk := (gDiv3.player ⟨1⟩).life == 16 &&
    (namedPermanent gDiv3 "Rumbling Baloth").status.damage == 2
  let sacThrower : CardDef :=
    fromOracle ["Sac Thrower", "{1}{R}", "Creature — Goblin", "1/1",
      "{1}, Sacrifice a creature: Sac Thrower deals damage equal to the sacrificed creature's power to target player."]
  let gSac0 := addPermanent (addPermanent (withRedMana (addToHand soaMain3 returnTheFavor ⟨0⟩) ⟨0⟩ 5)
    sacThrower ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨0⟩ ⟨0⟩
  let st := namedPermanent gSac0 "Sac Thrower"
  let balS := namedPermanent gSac0 "Rumbling Baloth"
  let gSac1 := mustApply (mustApply gSac0 ⟨0⟩ (.activate st.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let gSac1 := mustApply gSac1 ⟨0⟩ .pay
  let gSac1 := match gSac1.pending with
    | .resolutionChoice p _ =>
      match gSac1.apply p (.sacrifice balS.id) with
      | .ok g' => g'
      | .error _ => mustApply gSac1 p (.choosePermanents #[balS.id])
    | _ => gSac1
  let abStack := gSac1.stack[0]!.objectId
  let rtfS := handCardNamed gSac1 ⟨0⟩ "Return the Favor"
  let gSac2 := mustApply (mustApply gSac1 ⟨0⟩ (.cast rtfS.id)) ⟨0⟩ (.chooseMode 0)
  let gSac2 := if gSac2.pending == .chooseMode ⟨0⟩ then mustApply gSac2 ⟨0⟩ .decline else gSac2
  let gSac3 := Idle.settle (mustApply (mustApply gSac2 ⟨0⟩ (.target (.card abStack))) ⟨0⟩ .pay) 40
  -- Original (4) + Copy (4) = 8 damage to P1 without sacrificing a second creature (Sac Thrower still alive!)
  let sacAbilityCopiedOk := (gSac3.player ⟨1⟩).life == 12 && onBattlefield gSac3 "Sac Thrower"
  multiTargetRejected && mustChangeOk && noAltUnchangedOk && divPreservedOk && sacAbilityCopiedOk

/-! ## 3887 — `Shamanic Revelation` -/

/- Ruling 3887: Controlling a 4/4 `Rumbling Baloth` and a draw-watcher (`Whenever you draw a card,
you lose 1 life`), resolving `Shamanic Revelation` draws 2 cards AND gains 4 Ferocious life
(20 -> 24) BEFORE the 2 draw triggers go on the stack! -/
#guard
  let drawWatcher : CardDef :=
    fromOracle ["Draw Ping", "{1}{B}", "Creature — Wizard", "1/1",
      "Whenever you draw a card, you lose 1 life."]
  let g0 := addPermanent (addPermanent
    (addToLibraryTop (addToLibraryTop (withGreenMana (addToHand soaMain3 shamanicRevelation ⟨0⟩) ⟨0⟩ 5)
      mountain ⟨0⟩) mountain ⟨0⟩)
    rumblingBaloth ⟨0⟩ ⟨0⟩) drawWatcher ⟨0⟩ ⟨0⟩
  let sr := handCardNamed g0 ⟨0⟩ "Shamanic Revelation"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sr.id)) ⟨0⟩ .pay)
  -- Right after Shamanic Revelation finishes resolving, life is already 24 while draw triggers are stacked!
  let lifeGainedBeforeTriggers := (g1.player ⟨0⟩).life == 24 && !g1.stack.isEmpty
  let g2 := Idle.settle g1 30
  lifeGainedBeforeTriggers && (g2.player ⟨0⟩).life == 22 && handSize g2 ⟨0⟩ == 2

/-! ## 3888–3890 — `Smallpox` -/

/- Rulings 3888, 3889, 3890:
1. Simultaneous sequence: 1 life loss -> simultaneous discard -> APNAP creature sac -> APNAP land sac (3890).
2. A land with `"Whenever a creature dies, you gain 2 life"` triggers on Smallpox's creature sacrifice
   before being sacrificed itself in step 4; a creature with `"Whenever a land is put into a graveyard
   from the battlefield, you gain 3 life"` does NOT trigger because it already left in step 3 (3888).
3. All triggers wait until Smallpox finishes resolving before going on the stack (3889). -/
#guard
  let watcherLand : CardDef :=
    fromOracle ["Crypt Meadow", "Land", "Whenever a creature dies, you gain 2 life."]
  let watcherCreature : CardDef :=
    fromOracle ["Land Watcher", "{1}{G}", "Creature — Elf", "2/2",
      "Whenever a land is put into a graveyard from the battlefield, you gain 3 life."]
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withBlackMana (addToHand (addToHand (addToHand (addToHand (addToHand soaMain3 smallpox ⟨0⟩)
      mountain ⟨0⟩) forest ⟨0⟩) mountain ⟨1⟩) forest ⟨1⟩) ⟨0⟩ 2)
    watcherLand ⟨0⟩ ⟨0⟩) watcherCreature ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) forest ⟨1⟩ ⟨1⟩
  let sp := handCardNamed g0 ⟨0⟩ "Smallpox"
  let evStart := g0.events.size
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  -- Step 1 (life loss) already happened simultaneously in ONE batch (CR 608.2e / Ruling 3890)
  let lifeLostFirst := (g1.player ⟨0⟩).life == 19 && (g1.player ⟨1⟩).life == 19
  let lifeLossBatches : Array (Option BatchId) :=
    (g1.events.extract evStart g1.events.size).filterMap fun ev =>
      match ev.change with
      | .rules (.life (.lost _ 1 _ _)) => some ev.batch
      | _ => none
  let simultaneousLifeBatchOk :=
    lifeLossBatches.size == 2 &&
    lifeLossBatches[0]!.isSome &&
    lifeLossBatches[0]! == lifeLossBatches[1]!
  let g2 := mustApply g1 ⟨0⟩ (.discard (handCardNamed g1 ⟨0⟩ "Mountain").id)
  let g3 := mustApply g2 ⟨1⟩ (.discard (handCardNamed g2 ⟨1⟩ "Mountain").id)
  -- Complete APNAP creature and land sacrifices; triggers wait until Smallpox finishes resolving (3889)
  let g3a := mustApply g3 ⟨0⟩ (.sacrifice (namedPermanent g3 "Land Watcher").id)
  let g3b := mustApply g3a ⟨1⟩ (.sacrifice (namedPermanent g3a "Grizzly Bears").id)
  -- Verify land sacrifice prompt and log say "land" (NOT hardcoded "creature")
  let landSacPromptOk :=
    (match g3b.pending with
     | .resolutionChoice p (.chooseObjects spec) => p == ⟨0⟩ && spec.prompt == "sacrifice a land"
     | _ => false) &&
    g3b.log.any (·.contains "must sacrifice a land")
  let g3c := mustApply g3b ⟨0⟩ (.sacrifice (namedPermanent g3b "Crypt Meadow").id)
  let g3d := mustApply g3c ⟨1⟩ (.sacrifice (namedPermanent g3c "Forest").id)
  let triggersWaited := (g3d.player ⟨0⟩).life == 19 &&
    (g3d.stack.size == 2 || g3d.waitingTriggers.size == 2) &&
    !onBattlefield g3d "Land Watcher" && !onBattlefield g3d "Crypt Meadow" &&
    !onBattlefield g3d "Grizzly Bears" && !onBattlefield g3d "Forest"
  -- Resolving the 2 triggers from Crypt Meadow (2 creatures died: +4 life -> 23; NOT +3 from Land Watcher!)
  let g4 := Idle.settle g3d 30
  -- Empty-land branch: when P1 has no lands, Smallpox logs "has no land to sacrifice" (NOT "creature")
  let gNoLand0 := withBlackMana (addToHand soaMain3 smallpox ⟨0⟩) ⟨0⟩ 2
  let spNL := handCardNamed gNoLand0 ⟨0⟩ "Smallpox"
  let gNoLand1 := Idle.settle (mustApply (mustApply gNoLand0 ⟨0⟩ (.cast spNL.id)) ⟨0⟩ .pay) 20
  let noLandMsgOk := gNoLand1.log.any (·.contains "has no land to sacrifice")
  lifeLostFirst && simultaneousLifeBatchOk && landSacPromptOk && triggersWaited &&
    (g4.player ⟨0⟩).life == 23 && (g4.player ⟨1⟩).life == 19 && noLandMsgOk

/-! ## 3891–3892 — `Stargaze` -/

/- Rulings 3891 & 3892:
1. Library has 4 cards, X = 3 (`< 2X = 6`): looks at all 4, puts 3 in hand + 1 in graveyard, loses 3 life (3892).
2. Library has 2 cards, X = 3 (`< X = 3`): puts BOTH in hand (0 in graveyard), still loses 3 life (3891). -/
#guard
  -- 1. 4 cards in library, X = 3 (< 2X = 6)
  let gA0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (emptyLibrary soaMain3 ⟨0⟩)
    forest ⟨0⟩) island ⟨0⟩) plains ⟨0⟩) mountain ⟨0⟩
  let gA0 := withBlackMana (addToHand gA0 stargaze ⟨0⟩) ⟨0⟩ 5
  let sgA := handCardNamed gA0 ⟨0⟩ "Stargaze"
  let gA1 := passBoth (mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast sgA.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay)
  let gA2 :=
    match gA1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      Idle.settle (mustApply gA1 p (.choosePermanents (spec.candidates.extract 0 3))) 20
    | _ => Idle.settle gA1 20
  let lt2xOk := handSize gA2 ⟨0⟩ == 3 && (gA2.player ⟨0⟩).graveyard.size == 2 &&
    (gA2.player ⟨0⟩).life == 17
  -- 2. 2 cards in library, X = 3 (< X = 3)
  let gB0 := addToLibraryTop (addToLibraryTop (emptyLibrary soaMain3 ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩
  let gB0 := withBlackMana (addToHand gB0 stargaze ⟨0⟩) ⟨0⟩ 5
  let sgB := handCardNamed gB0 ⟨0⟩ "Stargaze"
  let gB1 := passBoth (mustApply (mustApply (mustApply gB0 ⟨0⟩ (.cast sgB.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay)
  let gB2 :=
    match gB1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      Idle.settle (mustApply gB1 p (.choosePermanents spec.candidates)) 20
    | _ => Idle.settle gB1 20
  -- Both library cards went to hand, only Stargaze itself is in graveyard, and player lost 3 life!
  let ltXOk := handSize gB2 ⟨0⟩ == 2 && (gB2.player ⟨0⟩).graveyard.size == 1 &&
    (gB2.player ⟨0⟩).life == 17
  lt2xOk && ltXOk

/-! ## 3893 — `Triumph of the Hordes` -/

/- Ruling 3893: Casting TWO `Triumph of the Hordes` on a 2/2 `Grizzly Bears` makes it a 4/4 with
trample and two instances of infect; unblocked combat damage gives opponent 4 poison counters
(not 8) and leaves opponent's life total unchanged at 20. -/
#guard
  let g0 := addPermanent (withGreenMana
    (addToHand (addToHand soaMain3 triumphOfTheHordes ⟨0⟩) triumphOfTheHordes ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let t1 := handCardNamed g0 ⟨0⟩ "Triumph of the Hordes"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast t1.id)) ⟨0⟩ .pay) 20
  let t2 := handCardNamed g1 ⟨0⟩ "Triumph of the Hordes"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast t2.id)) ⟨0⟩ .pay) 20
  let g3 := attackWith g2 #["Grizzly Bears"]
  (g3.player ⟨1⟩).poison == 4 && (g3.player ⟨1⟩).life == 20

/-! ## 3894 — `Vampiric Tutor` -/

/- Ruling 3894: Searching library with `Vampiric Tutor` shuffles and places the chosen card on
top of your library as a single action, and causes you to lose 2 life (20 -> 18). -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (emptyLibrary soaMain3 ⟨0⟩)
    shock ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩
  let g0 := withBlackMana (addToHand g0 vampiricTutor ⟨0⟩) ⟨0⟩ 1
  let vt := handCardNamed g0 ⟨0⟩ "Vampiric Tutor"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast vt.id)) ⟨0⟩ .pay)
  let shId :=
    match g1.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      (spec.candidates.find? (fun id => (g1.object! id).name == "Shock")).get!
    | _ => ⟨0⟩
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[shId])) 20
  let topName := ((g2.player ⟨0⟩).library.back?.map (fun id => (g2.object! id).name)).getD ""
  topName == "Shock" && (g2.player ⟨0⟩).life == 18

/-! ## 3895–3897 — `Veil of Summer` -/

/- Rulings 3895, 3896, 3897:
1. `Veil of Summer` can be countered while on the stack (3897).
2. If opponent has cast two blue/black spells this turn, `Veil of Summer` still draws only 1 card (3896).
3. After `Veil of Summer` resolves, a counterspell with an additional effect (`"Counter target spell. Draw a card."`)
   can still target your creature spell; your creature is NOT countered (enters battlefield!),
   AND opponent still draws a card from the additional effect (3895)!
4. Opponent's blue/black targeted spells cannot target you or your permanents (hexproof from blue & black). -/
#guard
  let counterAndDraw : CardDef :=
    fromOracle ["Dismiss Test", "{2}{U}{U}", "Instant", "Counter target spell. Draw a card."]
  let blackPing : CardDef :=
    fromOracle ["Dark Ping", "{B}", "Instant", "Dark Ping deals 1 damage to any target."]
  -- 1. Countering Veil of Summer before it resolves (3897)
  let gC0 := withGreenMana (withBlueMana
    (addToHand (addToHand soaMain3 veilOfSummer ⟨0⟩) counterAndDraw ⟨1⟩) ⟨1⟩ 4) ⟨0⟩ 1
  let vsC := handCardNamed gC0 ⟨0⟩ "Veil of Summer"
  let gC1 := mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast vsC.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let vsStack := gC1.stack[0]!.objectId
  let disC := handCardNamed gC1 ⟨1⟩ "Dismiss Test"
  let gC2 := Idle.settle (mustApply (proposeTargeted gC1 ⟨1⟩ disC.id (.card vsStack)) ⟨1⟩ .pay) 20
  let veilCounteredOk := inGraveyard gC2 ⟨0⟩ "Veil of Summer"
  -- 2 & 3 & 4: Opponent casts TWO black spells -> Veil draws ONLY 1 card (3896),
  -- then Dismiss Test targets Grizzly Bears -> Bear enters anyway AND opponent draws 1 (3895),
  -- and Dark Ping cannot target P0 or Grizzly Bears!
  let g0 := addPermanent (addToLibraryTop (addToLibraryTop (addToLibraryTop (emptyLibrary soaMain3 ⟨0⟩)
    forest ⟨0⟩) mountain ⟨0⟩) plains ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (emptyLibrary g0 ⟨1⟩) island ⟨1⟩
  let g0 := withGreenMana (withBlackMana (withBlueMana
    (addToHand (addToHand (addToHand (addToHand (addToHand (addToHand g0
      veilOfSummer ⟨0⟩) grizzlyBears ⟨0⟩) blackPing ⟨1⟩) blackPing ⟨1⟩) blackPing ⟨1⟩) counterAndDraw ⟨1⟩)
    ⟨1⟩ 4) ⟨1⟩ 3) ⟨0⟩ 3
  -- Opponent casts two Dark Pings at P0
  let g1 := mustApply g0 ⟨0⟩ .pass
  let dp1 := handCardNamed g1 ⟨1⟩ "Dark Ping"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨1⟩ dp1.id (.player ⟨0⟩)) ⟨1⟩ .pay) 20
  let g2 := mustApply g2 ⟨0⟩ .pass
  let dp2 := handCardNamed g2 ⟨1⟩ "Dark Ping"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ dp2.id (.player ⟨0⟩)) ⟨1⟩ .pay) 20
  -- P0 resolves Veil of Summer -> draws ONLY 1 card (Plains), NOT 2!
  let handBeforeVeil := handSize g3 ⟨0⟩
  let vs := handCardNamed g3 ⟨0⟩ "Veil of Summer"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast vs.id)) ⟨0⟩ .pay) 20
  let drewExactlyOne := handSize g4 ⟨0⟩ == handBeforeVeil -- cast Veil (-1), drew 1 (+1)
  -- P0 casts Grizzly Bears; P1 targets it with Dismiss Test -> Bear NOT countered, P1 STILL draws Island!
  let bear := handCardNamed g4 ⟨0⟩ "Grizzly Bears"
  let g5 := mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let bearStack := g5.stack[0]!.objectId
  let dis := handCardNamed g5 ⟨1⟩ "Dismiss Test"
  let g6 := Idle.settle (mustApply (proposeTargeted g5 ⟨1⟩ dis.id (.card bearStack)) ⟨1⟩ .pay) 30
  let uncounterableWithSideEffect := onBattlefield g6 "Grizzly Bears" && inHand g6 ⟨1⟩ "Island"
  -- Hexproof from black: P1's 3rd Dark Ping cannot target P0 or Hill Giant (already on battlefield
  -- when Veil resolved, CR 611.2c), while Grizzly Bears (entered AFTER Veil resolved) is targetable!
  let g7 := mustApply g6 ⟨0⟩ .pass
  let dp3 := handCardNamed g7 ⟨1⟩ "Dark Ping"
  let giantBf := namedPermanent g7 "Hill Giant"
  let bearBf := namedPermanent g7 "Grizzly Bears"
  let hexproofPlayer := !(g7.apply ⟨1⟩ (.cast dp3.id) >>= (·.apply ⟨1⟩ (.target (.player ⟨0⟩)))).isOk
  let hexproofPerm := !(g7.apply ⟨1⟩ (.cast dp3.id) >>= (·.apply ⟨1⟩ (.target (.permanent giantBf.id)))).isOk
  let laterCreatureTargetable := (g7.apply ⟨1⟩ (.cast dp3.id) >>= (·.apply ⟨1⟩ (.target (.permanent bearBf.id)))).isOk
  veilCounteredOk && drewExactlyOne && uncounterableWithSideEffect &&
    hexproofPlayer && hexproofPerm && laterCreatureTargetable

/- CR 101.2 / 701.6a: `Veil of Summer` also protects spells against counter-and-put-onto-battlefield
effects (`execCounterStackMatchingLoopStep`, e.g. Desertion): the creature spell is NOT countered
and NOT stolen onto the opponent's battlefield, entering under its owner's control instead. -/
#guard
  let desertionLike : CardDef :=
    fromOracle ["Desertion Test", "{3}{U}{U}", "Instant",
      "Counter target spell. If a creature spell is countered this way, put it onto the battlefield under your control instead of into its owner's graveyard."]
  let g0 := withGreenMana (withBlueMana
    (addToHand (addToHand (addToHand soaMain3 veilOfSummer ⟨0⟩) grizzlyBears ⟨0⟩) desertionLike ⟨1⟩)
    ⟨1⟩ 5) ⟨0⟩ 3
  let vs := handCardNamed g0 ⟨0⟩ "Veil of Summer"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast vs.id)) ⟨0⟩ .pay) 20
  let bear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let bearStack := g2.stack[0]!.objectId
  let des := handCardNamed g2 ⟨1⟩ "Desertion Test"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ des.id (.card bearStack)) ⟨1⟩ .pay) 30
  let bearBf := namedPermanent g3 "Grizzly Bears"
  g3.controllerOf bearBf == some ⟨0⟩ &&
    g3.log.any (·.contains "Grizzly Bears can't be countered")

/-! ## 3898 — `Winds of Abandon` -/

/- Ruling 3898 + Overload:
1. Overloading `Winds of Abandon` (`{4}{W}{W}`) exiles EVERY creature opponents control (including
   hexproof creatures) and lets opponent search for a basic land per exiled creature.
2. In a Commander game, exiling opponent's commander (which returns to the command zone via SBA/
   replacement) STILL counts as a creature exiled this way, so opponent STILL searches for a
   basic land onto the battlefield tapped (3898)! -/
#guard
  -- 1. Overload exiles opponent's hexproof creature and opponent searches a basic land tapped
  let hexBear : CardDef :=
    fromOracle ["Hexproof Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let g0 := addPermanent (addToLibraryTop (emptyLibrary soaMain3 ⟨1⟩) forest ⟨1⟩) hexBear ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand g0 windsOfAbandon ⟨0⟩) ⟨0⟩ 6
  let wa := handCardNamed g0 ⟨0⟩ "Winds of Abandon"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast wa.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)
  let g2 :=
    match g1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      Idle.settle (mustApply g1 p (.choosePermanents #[spec.candidates[0]!])) 20
    | _ => Idle.settle g1 20
  let overloadOk := !onBattlefield g2 "Hexproof Bear" && inExile g2 "Hexproof Bear" &&
    onBattlefield g2 "Forest" && (namedPermanent g2 "Forest").status.tapped
  -- 2. Ruling 3898 + CR 701.23i: Exiling 2 creatures controlled by P1 (a stolen creature owned by
  -- P0 and a token that ceases to exist in exile) grants P1 ONE combined search for up to 2 basic
  -- lands (1 `GameEvent.searched`, 1 shuffle), entering tapped simultaneously in one batch!
  let tokDef : CardDef := { grizzlyBears with name := "Bear Token", isToken := true }
  let gS0 := addPermanent (addPermanent
    (addToLibraryTop (addToLibraryTop (emptyLibrary soaMain3 ⟨1⟩) plains ⟨1⟩) island ⟨1⟩)
    grizzlyBears ⟨0⟩ ⟨1⟩) tokDef ⟨1⟩ ⟨1⟩
  let gS0 := withWhiteMana (addToHand gS0 windsOfAbandon ⟨0⟩) ⟨0⟩ 6
  let waS := handCardNamed gS0 ⟨0⟩ "Winds of Abandon"
  let evSStart := gS0.events.size
  let logSStart := gS0.log.size
  let gS1 := passBoth (mustApply (mustApply (mustApply gS0 ⟨0⟩ (.cast waS.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)
  let (singleSearchUpToTwo, gS2) : Bool × Game :=
    match gS1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      let ok := p == ⟨1⟩ && spec.policy == .range 0 2 true && spec.candidates.size == 2
      (ok, Idle.settle (mustApply gS1 p (.choosePermanents spec.candidates)) 30)
    | _ => (false, Idle.settle gS1 30)
  let searchCountP1 :=
    (gS2.events.extract evSStart gS2.events.size).foldl (fun acc ev =>
      match ev.change with
      | .rules (.player (.searched q _ _)) => if q == ⟨1⟩ then acc + 1 else acc
      | _ => acc) 0
  let shuffleCountP1 :=
    (gS2.log.extract logSStart gS2.log.size).foldl (fun acc line =>
      if line.contains "shuffles" then acc + 1 else acc) 0
  let stolenAndTokenSearchOk :=
    singleSearchUpToTwo && searchCountP1 == 1 && shuffleCountP1 == 1 &&
    !onBattlefield gS2 "Grizzly Bears" && !onBattlefield gS2 "Bear Token" &&
    !inExile gS2 "Bear Token" &&
    onBattlefield gS2 "Plains" && (namedPermanent gS2 "Plains").status.tapped &&
    onBattlefield gS2 "Island" && (namedPermanent gS2 "Island").status.tapped
  -- 3. CR 701.23h / 701.23i multiplayer APNAP: 3-player game where P0 overloads Winds of Abandon
  -- exiling 2 creatures controlled by P1 and 1 controlled by P2. P1 searches first for up to 2;
  -- P1's lands do NOT enter and P1 does NOT shuffle while P2 searches for up to 1; then all 3
  -- lands enter tapped simultaneously in ONE batch and P1 & P2 each shuffle once!
  let deck3 := Array.replicate 40 mountain
  let g3p0 : Game :=
    match Start.start {
      seats := #[
        { name := "P0", deck := deck3 },
        { name := "P1", deck := deck3 },
        { name := "P2", deck := deck3 }
      ]
      format := .limited
      seed := 20260906
      startingPlayer := some 0
    } with
    | .ok g => emptyHand (emptyHand (emptyHand (skipTo g .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩
    | .error e => panic! e
  let g3p0 := addToLibraryTop (addToLibraryTop (emptyLibrary g3p0 ⟨1⟩) plains ⟨1⟩) island ⟨1⟩
  let g3p0 := addToLibraryTop (emptyLibrary g3p0 ⟨2⟩) forest ⟨2⟩
  let g3p0 := addPermanent (addPermanent (addPermanent g3p0 grizzlyBears ⟨1⟩ ⟨1⟩)
    hillGiant ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨2⟩ ⟨2⟩
  let g3p0 := withWhiteMana (addToHand g3p0 windsOfAbandon ⟨0⟩) ⟨0⟩ 6
  let wa3 := handCardNamed g3p0 ⟨0⟩ "Winds of Abandon"
  let ev3Start := g3p0.events.size
  let g3pCast := mustApply (mustApply (mustApply g3p0 ⟨0⟩ (.cast wa3.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  -- All 3 players pass priority so Winds of Abandon resolves
  let g3p1 := mustApply (mustApply (mustApply g3pCast ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let (p1PromptOk, g3p2) : Bool × Game :=
    match g3p1.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      (p == ⟨1⟩ && spec.policy == .range 0 2 true && spec.candidates.size == 2,
       mustApply g3p1 p (.choosePermanents spec.candidates))
    | _ => (false, g3p1)
  -- While P2 is choosing, P1's chosen lands have NOT entered yet!
  let p1WaitedForP2 :=
    !onBattlefield g3p2 "Plains" && !onBattlefield g3p2 "Island" &&
    match g3p2.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      p == ⟨2⟩ && spec.policy == .range 0 1 true && spec.candidates.size == 1
    | _ => false
  let g3p3 : Game :=
    match g3p2.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      Idle.settle (mustApply g3p2 p (.choosePermanents spec.candidates)) 40
    | _ => Idle.settle g3p2 40
  let landEnterBatches : Array (Option BatchId) :=
    (g3p3.events.extract ev3Start g3p3.events.size).filterMap fun ev =>
      match ev.change with
      | .rules (.zone (.moved _ after (.library _) .battlefield ..)) =>
        if after.name == "Plains" || after.name == "Island" || after.name == "Forest" then
          some ev.batch
        else none
      | _ => none
  let allEnteredSameBatch :=
    landEnterBatches.size == 3 &&
    landEnterBatches[0]!.isSome &&
    landEnterBatches.all (· == landEnterBatches[0]!)
  let multiPlayerApnapOk :=
    p1PromptOk && p1WaitedForP2 && allEnteredSameBatch &&
    onBattlefield g3p3 "Plains" && onBattlefield g3p3 "Island" && onBattlefield g3p3 "Forest" &&
    (namedPermanent g3p3 "Plains").status.tapped &&
    (namedPermanent g3p3 "Island").status.tapped &&
    (namedPermanent g3p3 "Forest").status.tapped
  overloadOk && stolenAndTokenSearchOk && multiPlayerApnapOk


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (3842, "decide whether to continue by revealing another card"),
  (3843, "X is 0 for the purpose of determining its mana value"),
  (3844, "continue to reveal cards with Ad Nauseam even if your life total has been reduced to 0 or less"),
  (3845, "Colorless is not a color"),
  (3846, "controlling any commander will satisfy its condition"),
  (837, "still get priority while a card with split second is on the stack"),
  (840, "won't affect spells and abilities that are already on the stack"),
  (841, "After a spell with split second resolves"),
  (3847, "doesn't prevent damage"),
  (3848, "doesn't stop loss of life"),
  (3849, "reduces your life total further below 0"),
  (3850, "combat damage you're dealt by a commander is still tracked"),
  (3851, "turn face-down creatures face up while a spell with split second is on the stack"),
  (3852, "doesn't stop triggered abilities from triggering"),
  (3853, "still concede the game on the turn you resolve Angel's Grace"),
  (3854, "can't pay more life than you have"),
  (3855, "stops being a creature before the next end step, it is still destroyed"),
  (3856, "choose 0 as the value of X"),
  (3857, "pay additional costs, such as kicker costs"),
  (3858, "goes to your graveyard as normal"),
  (3860, "remains exiled"),
  (31, "exile this card instead of putting it anywhere else"),
  (753, "mana value of the spell is determined only by its mana cost"),
  (3861, "that creature gets +X/+0, where X is that creature's power when Bulk Up resolves"),
  (3862, "choose 1 for the value of X, Crackle with Power will cost {3}{R}{R}"),
  (3863, "mana value of the spell is determined by only its mana cost"),
  (3864, "doesn't target any permanent or player. You choose a source of damage as Deflecting Palm resolves"),
  (3865, "player who would be dealt damage chooses the order"),
  (3866, "face-down spell has mana value 0 and can't be targeted by Disdainful Stroke"),
  (3867, "use the value chosen for X when determining the spell's mana value"),
  (3868, "Force of Will's mana value is always 5"),
  (3869, "resolves before the spell that caused it to trigger. It resolves even if that spell is countered"),
  (3870, "Any of the exiled cards you don't play will remain exiled"),
  (3871, "number of cards in the target opponent's hand as Jeska's Will resolves"),
  (3872, "follow all timing rules for cards played"),
  (3873, "If either creature is an illegal target as Knockout Maneuver resolves, the creature you control won't deal damage"),
  (3874, "can't cast Knockout Maneuver unless you choose a creature you control and a creature an opponent controls"),
  (3875, "exiles any of the sacrificed creatures instead of putting them into the graveyard, those cards aren't returned"),
  (3876, "now has a color indicator"),
  (3877, "first each player exiles their graveyard at the same time, then each player sacrifices all creatures they control at the same time"),
  (3878, "can't target it with Return the Favor's second mode, even if all but one of those targets have become illegal"),
  (3879, "copy will have the same value of X"),
  (3880, "division and number of targets can't be changed"),
  (3881, "copy will have the same mode or modes"),
  (3882, "effects based on any additional costs that were paid for the original spell are copied"),
  (3883, "activation cost includes a choice"),
  (3884, "same targets as the spell or ability it's copying unless you choose new ones"),
  (3885, "created on the stack, so it's not \"cast\" or \"activated.\""),
  (3886, "must change the target if possible"),
  (3887, "abilities that trigger when you draw cards won't be put onto the stack until after you've gained life"),
  (3888, "abilities of the lands sacrificed may modify or trigger on the creatures being sacrificed"),
  (3889, "wait to be put onto the stack until Smallpox is done resolving"),
  (3890, "first each player loses 1 life at the same time"),
  (3891, "fewer than X cards, you'll put them all into your hand"),
  (3892, "fewer than twice X cards, you'll look at your whole library"),
  (3893, "Multiple instances of infect are redundant"),
  (3894, "shuffle and put the card on top"),
  (3895, "spell won't be countered, but any additional effects of the countering spell or ability will still happen"),
  (3896, "still draw only one card"),
  (3897, "has no effect until it resolves. It can be countered"),
  (3898, "ends up in another zone, it's still a \"creature exiled this way\"")
] == none

end Mtg.Engine.SoaRulingTests.Part3
end

/-! ## Consolidated from `EocOracleTests.lean` -/

section
/-! ## Consolidated from `EocOracleTests.lean` -/

-- Merged from EocOracleTests.lean
/-!
# Edge of Eternities Commander (EOC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Edge of Eternities Commander* (EOC)
is recorded in `uniqueOracleRulings`. Full EOC catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for EOC rulings live in `Mtg.Engine.EocOracleTests2`,
`Mtg.Engine.EocOracleTests3`, and `Mtg.Engine.Tests.EdgeOfEternitiesCommander`.
-/

namespace Mtg.Engine.EocRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueEocOracleRulingCount == 291
#guard uniqueEocOracleRulings.all (fun r => (eocRuling r.id).id == r.id)
#guard uniqueEocOracleRulings.all (fun r => r.sets.any (· == "eoc"))
#guard (uniqueEocOracleRulings.filter (fun r => r.id ≥ 5295)).size == 126

end Mtg.Engine.EocRulingTests.Part1

-- Merged from EocOracleTests2.lean
/-
# Engine behavior for Edge of Eternities Commander (EOC) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for official Gatherer EOC Oracle
rulings `5295–5357` (plus shared EOC rulings).
-/

namespace Mtg.Engine.EocRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eocMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain2 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 5295, 5348 — `Moraug, Fury of Akoum` (enter attacking, precombat extra combat) -/

#guard
  -- 5348: Landfall during precombat main phase inserts an extra combat phase (untapping creatures)
  -- BEFORE the regular combat phase (which does NOT untap creatures)!
  let g0 := addPermanent (addPermanent (addToHand eocMain2 mountain ⟨0⟩) moraugFuryOfAkoum ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.becomeTapped bears0
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand mtn.id)) 40
  -- Advance past precombat main into the extra combat phase: Bears untaps at beginning of combat!
  let g2 := skipToPending g1 .declareAttackers 40
  let bears2 := namedPermanent g2 "Grizzly Bears"
  let untapInExtra := !bears2.status.tapped
  -- Attack with Grizzly Bears in the extra combat: gets +1/+0 (3 power) and deals 3 damage!
  let g3 := mustApply g2 ⟨0⟩ (.declareAttackers #[bears2.id])
  let g4 := skipTo g3 .beginningOfCombat 60
  -- Regular combat follows immediately after extra combat WITHOUT untapping Bears!
  let bears4 := namedPermanent g4 "Grizzly Bears"
  let stillTappedInRegular := bears4.status.tapped && life g4 ⟨1⟩ == 17
  untapInExtra && stillTappedInRegular

/-! ## 5296, 5306 — `Ripples of Potential` (phased-out tokens phase back in; choices remembered) -/

#guard
  -- 5296: Proliferate a token with a +1/+1 counter via Ripples of Potential, phase it out,
  -- and verify it phases back in on the controller's next untap step with 2 +1/+1 counters!
  let tokDef : CardDef := { grizzlyBears with name := "Bear Token", isToken := true }
  let g0 := everyColor (addToHand (addPermanent eocMain2 tokDef ⟨0⟩ ⟨0⟩) ripplesOfPotential ⟨0⟩) ⟨0⟩ 3
  let g0 := plusOnes g0 "Bear Token" 1
  let tok0 := namedPermanent g0 "Bear Token"
  let rip := handCardNamed g0 ⟨0⟩ "Ripples of Potential"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rip.id)) ⟨0⟩ .pay)
  -- Choose Bear Token to proliferate
  let g2 := mustApply g1 ⟨0⟩ (.targets #[.permanent tok0.id])
  -- Choose Bear Token to phase out
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[tok0.id])) 40
  let phasedOutNow := !onBattlefield g3 "Bear Token"
  let gNext := advanceToPlayerMain2 g3 ⟨0⟩
  let phasedBackIn := onBattlefield gNext "Bear Token" &&
    (namedPermanent gNext "Bear Token").status.plusOnePlusOne == 2
  phasedOutNow && phasedBackIn

/-! ## 5297, 5298, 5305, 5310 — `Patrolling Peacemaker` (CR 700.13 Committing a crime) -/

#guard
  -- 5298: Opponent casting Shock targeting Player 0's creature commits a crime → Patrolling Peacemaker triggers!
  -- Targeting opponent's OWN creature does NOT commit a crime!
  let g0 := addPermanent (addPermanent (addPermanent eocMain2 patrollingPeacemaker ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := plusOnes (plusOnes g0 "Patrolling Peacemaker" 2) "Grizzly Bears" 1
  let g0 := everyColor (addToHand (addToHand g0 shock ⟨1⟩) shock ⟨1⟩) ⟨1⟩ 4
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let giant0 := namedPermanent g0 "Hill Giant"
  -- Pass priority to Player 1
  let g1 := mustApply g0 ⟨0⟩ .pass
  -- Player 1 casts Shock targeting their OWN Hill Giant → NOT a crime (Peacemaker does NOT trigger)
  let shOwn := handCardNamed g1 ⟨1⟩ "Shock"
  let gOwn := mustApply (proposeTargeted g1 ⟨1⟩ shOwn.id (.permanent giant0.id)) ⟨1⟩ .pay
  let noTriggerOnOwn := gOwn.stack.size == 1
  let gAfterOwn := Idle.settle gOwn 40
  -- Pass priority to Player 1 again; Player 1 casts Shock targeting Player 0's face → CRIME!
  let g2 := mustApply gAfterOwn ⟨0⟩ .pass
  let shCrime := handCardNamed g2 ⟨1⟩ "Shock"
  let gCrime := mustApply (proposeTargeted g2 ⟨1⟩ shCrime.id (.player ⟨0⟩)) ⟨1⟩ .pay
  -- Stack has BOTH Shock and Patrolling Peacemaker's proliferate trigger!
  let triggeredOnCrime := gCrime.stack.size == 2
  -- Resolve Peacemaker's trigger (choose Bears to proliferate), then Shock resolves
  let g3 := passBoth gCrime
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.targets #[.permanent bears0.id])) 40
  let proliferated := (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 2
  noTriggerOnOwn && triggeredOnCrime && proliferated

/-! ## 5299, 5308, 5320, 5321, 5344, 5345, 5346 — `Phyrexian Metamorph` -/

#guard
  -- 5320 / 5308: Phyrexian Metamorph copying Sol Ring (noncreature artifact) is NOT a creature
  -- and does NOT copy tapped status!
  let g0 := everyColor (addToHand (addPermanent eocMain2 solRing ⟨0⟩ ⟨0⟩) phyrexianMetamorph ⟨0⟩) ⟨0⟩ 6
  let sr0 := namedPermanent g0 "Sol Ring"
  let g0 := g0.becomeTapped sr0
  let pm := handCardNamed g0 ⟨0⟩ "Phyrexian Metamorph"
  let g1 := mustApply g0 ⟨0⟩ (.cast pm.id)
  -- Pay Phyrexian {U/P} with mana (decline life payment) if prompted, then pay
  let g2 := match g1.pending with
    | .resolutionChoice _ (.chooseBool ..) => mustApply g1 ⟨0⟩ .decline
    | _ => g1
  let g3 := passBoth (mustApply g2 ⟨0⟩ .pay)
  -- Choose Sol Ring to copy
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[sr0.id])) 40
  let rings := g4.battlefield.filter (fun o => g4.name o == "Sol Ring")
  rings.size == 2 && rings.all (fun o => g4.isArtifact o && !g4.isCreature o) &&
    rings.any (fun o => !o.status.tapped)

/-! ## 5300, 5333, 5335, 5337, 5339, 5340, 5342, 5353 — `God-Eternal Bontu` -/

#guard
  -- 5300: God-Eternal Bontu can sacrifice 0 permanents on ETB and draws 0 cards.
  let g0 := everyColor (addToHand (addPermanent eocMain2 grizzlyBears ⟨0⟩ ⟨0⟩) godEternalBontu ⟨0⟩) ⟨0⟩ 6
  let bontu := handCardNamed g0 ⟨0⟩ "God-Eternal Bontu"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast bontu.id)) ⟨0⟩ .pay)
  let hBefore := handSize g1 ⟨0⟩
  -- Trigger resolves → decline / choose 0 permanents to sacrifice
  let g2 := Idle.settle (passBoth g1) 40
  let g3 := match g2.pending with
    | .resolutionChoice p _ => Idle.settle (mustApply g2 p .decline) 40
    | _ => g2
  onBattlefield g3 "God-Eternal Bontu" && onBattlefield g3 "Grizzly Bears" &&
    handSize g3 ⟨0⟩ == hBefore

/-! ## 5301 — `Deepglow Skate` (doubles each kind of counter) -/

#guard
  let g0 := everyColor (addToHand (addPermanent eocMain2 grizzlyBears ⟨0⟩ ⟨0⟩) deepglowSkate ⟨0⟩) ⟨0⟩ 6
  let b0 := namedPermanent g0 "Grizzly Bears"
  let g0 := (g0.addCounters b0 .plusOnePlusOne 2).addCounters b0 .charge 3
  let skate := handCardNamed g0 ⟨0⟩ "Deepglow Skate"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast skate.id)) ⟨0⟩ .pay)
  -- Target Bears with Deepglow Skate's ETB trigger
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.targets #[.permanent b0.id])) 40
  let b2 := namedPermanent g2 "Grizzly Bears"
  b2.status.plusOnePlusOne == 4 && b2.status.counterCount .charge == 6

/-! ## 5302, 5303, 5304, 5307, 5309, 5311–5319 — EOC rulings check batch -/

#guard
  -- 5307: Empowered Autogenerator's ability is a mana ability (adds charge counter + mana immediately, stack stays empty!)
  let g0 := addPermanent eocMain2 empoweredAutogenerator ⟨0⟩ ⟨0⟩
  let gen := namedPermanent g0 "Empowered Autogenerator"
  let g1 := mustApply g0 ⟨0⟩ (.activate gen.id 0)
  let g2 := match g1.pending with
    | .resolutionChoice p _ => mustApply g1 p (.chooseMode 0)
    | _ => g1
  g2.stack.isEmpty && (namedPermanent g2 "Empowered Autogenerator").status.counterCount .charge == 1 &&
    (g2.player ⟨0⟩).manaPool.total == 1

#guard
  -- 5314: Centaur Vinecrasher in graveyard triggers when a land card is put into any graveyard!
  let g0 := addToGraveyard (addPermanent eocMain2 forest ⟨0⟩ ⟨0⟩) centaurVinecrasher ⟨0⟩
  let f0 := namedPermanent g0 "Forest"
  let g1 := (g0.sacrificeToGraveyard f0 "sac forest").receivePriority ⟨0⟩
  let g2 := Idle.settle g1 40
  -- Trigger resolves with optional pay {G}{G}; check it triggered and opened prompt (or resolved)
  let g0m := withGreenMana (addToGraveyard (addPermanent eocMain2 forest ⟨0⟩ ⟨0⟩) centaurVinecrasher ⟨0⟩) ⟨0⟩ 2
  let fm := namedPermanent g0m "Forest"
  let g1m := (g0m.sacrificeToGraveyard fm "sac forest").receivePriority ⟨0⟩
  let g2m := passBoth g1m
  let g3m := match g2m.pending with
    | .resolutionChoice p _ => Idle.settle (mustApply g2m p .accept) 40
    | _ => g2m
  let _ := g2
  inHand g3m ⟨0⟩ "Centaur Vinecrasher"

/-! ## 5322–5347 — Scouring Swarm, Solar Array, Lux Artillery, Gitrog, Braids, etc. -/

#guard
  -- 5334 & 5343: Lux Artillery + Solar Array sunburst instances stack on cast artifact creature!
  -- Spend {W} (via Solar Array) + {U} + {B} = 3 colors on a {3} artifact creature with Lux Artillery on board:
  -- 2 instances of sunburst → 3 + 3 = 6 +1/+1 counters!
  let artCrea : CardDef :=
    fromOracle ["Brass Golem", "{3}", "Artifact Creature — Golem", "1/1"]
  let g0 := addPermanent (addPermanent (addToHand eocMain2 artCrea ⟨0⟩) luxArtillery ⟨0⟩ ⟨0⟩) solarArray ⟨0⟩ ⟨0⟩
  let sa := namedPermanent g0 "Solar Array"
  -- Activate Solar Array's mana ability for {W}
  let g2 := mustApply g0 ⟨0⟩ (.activateManaAbility sa.id 0 #[.colored .white])
  -- Add {U} and {B} so 3 distinct colors are spent on Brass Golem
  let g3 := (g2.addMana ⟨0⟩ (.colored .blue) 1).addMana ⟨0⟩ (.colored .black) 1
  let bg := handCardNamed g3 ⟨0⟩ "Brass Golem"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast bg.id)) ⟨0⟩ .pay) 60
  onBattlefield g4 "Brass Golem" && (namedPermanent g4 "Brass Golem").status.plusOnePlusOne == 6

/-! ## 5349–5357 — Chrome Host Seedshark, Braids, Oracle of Mul Daya, Crystalline Crawler, Uurg, Korvold -/

#guard
  -- 5350: Braids, Arisen Nightmare sacrificing an artifact creature allows opponent to sacrifice
  -- either a noncreature artifact (Sol Ring) OR a creature (Grizzly Bears)!
  let artCrea : CardDef :=
    fromOracle ["Tin Man", "{2}", "Artifact Creature — Construct", "1/1"]
  let g0 := addPermanent (addPermanent (addPermanent eocMain2 braidsArisenNightmare ⟨0⟩ ⟨0⟩)
    artCrea ⟨0⟩ ⟨0⟩) solRing ⟨1⟩ ⟨1⟩
  let g1 := skipTo g0 .end 40
  let g2 := passBoth g1
  let tin := namedPermanent g2 "Tin Man"
  -- Player 0 accepts optional sacrifice and chooses Tin Man (artifact creature)
  let g2a := mustApply g2 ⟨0⟩ .accept
  let g3 := mustApply g2a ⟨0⟩ (.choosePermanents #[tin.id])
  -- Player 1 accepts optional sacrifice (Sol Ring is the sole matching permanent, so it is sacrificed immediately!)
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ .accept) 40
  !onBattlefield g4 "Tin Man" && !onBattlefield g4 "Sol Ring" && life g4 ⟨1⟩ == 20

end Mtg.Engine.EocRulingTests.Part2

-- Merged from EocOracleTests3.lean
/-
# Engine behavior for Edge of Eternities Commander (EOC) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for official Gatherer EOC Oracle
rulings `5358–5420`.
-/

namespace Mtg.Engine.EocRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eocMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-! ## 5358–5372 — Mayhem Devil, Korvold, Wastes, God-Eternal Bontu, Scouring Swarm, Juri, Long-Range Sensor, Lux Artillery, Moraug, Multani, Pentad Prism -/

#guard
  -- 5367: Lux Artillery end-step trigger requires ≥ 30 counters among artifacts and creatures you control
  -- (intervening-if: does not trigger at 29, triggers and deals 10 damage to each opponent at 30!)
  let g29 := addPermanent (addPermanent eocMain3 luxArtillery ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let b29 := namedPermanent g29 "Grizzly Bears"
  let g29 := g29.addCounters b29 .plusOnePlusOne 29
  let g29End := Idle.settle (skipTo g29 .end 40) 40
  let noTriggerAt29 := life g29End ⟨1⟩ == 20
  let g30 := addPermanent (addPermanent eocMain3 luxArtillery ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let b30 := namedPermanent g30 "Grizzly Bears"
  let g30 := g30.addCounters b30 .plusOnePlusOne 30
  let g30End := Idle.settle (skipTo g30 .end 40) 40
  let dealtTenAt30 := life g30End ⟨1⟩ == 10
  noTriggerAt29 && dealtTenAt30

#guard
  -- 5370: Moraug grants +1/+0 on the creature's very first attack (deals 3 combat damage for 2/2 Grizzly Bears)!
  let g0 := addPermanent (addPermanent eocMain3 moraugFuryOfAkoum ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let b1 := namedPermanent g1 "Grizzly Bears"
  let g2 := skipTo (mustApply g1 ⟨0⟩ (.declareAttackers #[b1.id])) .postcombatMain 60
  life g2 ⟨1⟩ == 17

/-! ## 5373–5396 — Emry, Oracle of Mul Daya, Scouring Swarm, Steel Overseer, Sunburst, Swan Song, Szarel, Mycosynth Gardens, Uurg, Crystalline Crawler, Hearthhull, Gaze of Granite, Harrow, Patrolling Peacemaker, Formless Genesis, Uthros Research Craft, Moraug postcombat -/

#guard
  -- 5396: Moraug landfall twice during postcombat main phase → TWO consecutive extra combat phases
  -- (untapping creatures at the start of each!), followed directly by the end step (no extra main phase)!
  let g0 := addPermanent (addPermanent (addPermanent eocMain3 moraugFuryOfAkoum ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) oracleOfMulDaya ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 mountain ⟨0⟩) forest ⟨0⟩
  -- Advance to postcombat main phase (skipping regular combat)
  let g1 := skipTo g0 .postcombatMain 60
  let mtn := handCardNamed g1 ⟨0⟩ "Mountain"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.playLand mtn.id)) 40
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.playLand fr.id)) 40
  -- First extra combat: Bears attacks (+1/+0 → 3 damage, opponent at 17)
  let g4 := skipToPending g3 .declareAttackers 40
  let b4 := namedPermanent g4 "Grizzly Bears"
  let g5 := mustApply g4 ⟨0⟩ (.declareAttackers #[b4.id])
  -- Second extra combat immediately follows: Bears untaps and attacks again (+2/+0 → 4 damage, opponent at 13)!
  let g6 := skipToPending g5 .declareAttackers 60
  let b6 := namedPermanent g6 "Grizzly Bears"
  let untappedForSecond := !b6.status.tapped
  let g7 := mustApply g6 ⟨0⟩ (.declareAttackers #[b6.id])
  -- After second extra combat ends, turn goes straight to `.end` (no postcombat main phase)!
  let g8 := skipTo g7 .end 60
  untappedForSecond && g8.step == .end && life g8 ⟨1⟩ == 13

/-! ## 5397–5420 — Etherium Sculptor, Multani, Emry, Deepglow Skate, Wastes, Eumidian Wastewaker, Formless Genesis, Oracle of Mul Daya, Golem Foundry, World Breaker, Myriad Landscape, Soul of Windgrace, Mayhem Devil, Mountain Valley, Loamcrafter Faun, Sprouting Goblin, Exploration Broodship, Evendo Brushrazer -/

#guard
  -- 5402 & 5410: Myriad Landscape can find 1 Wastes (basic land, no land type),
  -- rejects 2 Wastes (do not share a land type!), and accepts 2 Forests!
  let g0 := everyColor (addPermanent eocMain3 myriadLandscape ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 wastes ⟨0⟩) wastes ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let ml := namedPermanent g0 "Myriad Landscape"
  let idx := abIdx g0 ml "search your library"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate ml.id idx)) ⟨0⟩ .pay)
  let lib := (g1.player ⟨0⟩).library
  let wastesIds := lib.filter fun id => (g1.findObject? id).any (fun o => g1.name o == "Wastes")
  let forestIds := lib.filter fun id => (g1.findObject? id).any (fun o => g1.name o == "Forest")
  let rejectTwoWastes := isErr3 (g1.apply ⟨0⟩ (.choosePermanents (wastesIds.extract 0 2)))
  let gOneWaste := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents (wastesIds.extract 0 1))) 40
  let okOneWaste := onBattlefield gOneWaste "Wastes"
  let gTwoForests := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents (forestIds.extract 0 2))) 40
  let okTwoForests := (gTwoForests.battlefield.filter (fun o => gTwoForests.name o == "Forest")).size == 2
  rejectTwoWastes && okOneWaste && okTwoForests

#guard
  -- 5403 & 5420: Eumidian Wastewaker — player 0 discards a Forest card (counts!),
  -- defending player has empty hand so is forced to sacrifice a permanent (land token does NOT count as a land card!)
  let landTok : CardDef := { forest with name := "Forest Token", isToken := true }
  let g0 := addPermanent (addPermanent (addToHand eocMain3 forest ⟨0⟩) eumidianWastewaker ⟨0⟩ ⟨0⟩)
    landTok ⟨1⟩ ⟨1⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let ew := namedPermanent g1 "Eumidian Wastewaker"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[ew.id])
  let g3 := passBoth g2
  -- Player 0 chooses to discard Forest from hand
  let frHand := handCardNamed g3 ⟨0⟩ "Forest"
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[frHand.id])
  -- Player 1 has empty hand → must sacrifice Forest Token
  let tok1 := namedPermanent g4 "Forest Token"
  let g5 := Idle.settle (mustApply g4 ⟨1⟩ (.choosePermanents #[tok1.id])) 40
  -- Player 0 draws ONLY 1 card (for the Forest card, NOT for the Forest Token)!
  handSize g5 ⟨0⟩ == 1 && !onBattlefield g5 "Forest Token"

#guard
  -- 5414: Loamcrafter Faun — discarding 2 land cards queues reflexive trigger targeting up to 2
  -- nonland permanent cards in your graveyard and returns them to hand!
  let g0 := everyColor (addToHand (addToHand (addToHand eocMain3 loamcrafterFaun ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 4
  let g0 := addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) solRing ⟨0⟩
  let lf := handCardNamed g0 ⟨0⟩ "Loamcrafter Faun"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast lf.id)) ⟨0⟩ .pay)
  let g2 := passBoth g1
  -- Discard both Forest and Mountain
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let mt := handCardNamed g2 ⟨0⟩ "Mountain"
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[fr.id, mt.id])
  -- Reflexive trigger asks for up to 2 target nonland permanent cards in graveyard
  let gbGy := namedGraveyardCard g3 ⟨0⟩ "Grizzly Bears"
  let srGy := namedGraveyardCard g3 ⟨0⟩ "Sol Ring"
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.targets #[.card gbGy.id, .card srGy.id])) 40
  inHand g4 ⟨0⟩ "Grizzly Bears" && inHand g4 ⟨0⟩ "Sol Ring"

#guard
  -- 5418: Exploration Broodship (at 8+ charge counters) — once during each of your turns, cast a
  -- permanent spell from your graveyard by sacrificing a land as an additional cost (not active below 8
  -- counters, cannot cast instants/sorceries this way, and cannot cast a second permanent spell same turn).
  let g0 := everyColor (addPermanent (addPermanent (addPermanent eocMain3 explorationBroodship ⟨0⟩ ⟨0⟩)
    forest ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) shock ⟨0⟩
  let eb0 := namedPermanent g0 "Exploration Broodship"
  let g7 := g0.addCounters eb0 .charge 7
  let cantCastAt7 := isErr3 (g7.apply ⟨0⟩ (.cast (namedGraveyardCard g7 ⟨0⟩ "Grizzly Bears").id))
  let g8 := g7.addCounters eb0 .charge 1
  let shGy := namedGraveyardCard g8 ⟨0⟩ "Shock"
  let gbGy := namedGraveyardCard g8 ⟨0⟩ "Grizzly Bears"
  let cantCastInstant := isErr3 (g8.apply ⟨0⟩ (.cast shGy.id))
  -- Cast Grizzly Bears from graveyard, sacrificing Forest
  let g1 := mustApply g8 ⟨0⟩ (.cast gbGy.id)
  let g2 := mustApply g1 ⟨0⟩ .pay
  let fr := namedPermanent g2 "Forest"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[fr.id])) 40
  let castFirst := onBattlefield g3 "Grizzly Bears" && !onBattlefield g3 "Forest"
  -- Second graveyard permanent cast same turn is rejected!
  let hgGy := namedGraveyardCard g3 ⟨0⟩ "Hill Giant"
  let cantCastSecond := isErr3 (g3.apply ⟨0⟩ (.cast hgGy.id))
  cantCastAt7 && cantCastInstant && castFirst && cantCastSecond

#guard
  -- 5419: Evendo Brushrazer — sacrificing a nontoken permanent exiles top card of library,
  -- and lets you play that land card from exile during your main phase!
  let g0 := addToLibraryTop (addPermanent (addPermanent eocMain3 evendoBrushrazer ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) forest ⟨0⟩
  let gb := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle ((g0.sacrificeToGraveyard gb "sac bears").receivePriority ⟨0⟩) 40
  let exiledLand? := g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Forest")
  match exiledLand? with
  | none => false
  | some exLand =>
    let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.playLand exLand.id)) 40
    onBattlefield g2 "Forest"


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (5295, "enters the battlefield attacking hasn't attacked that combat"),
  (5348, "additional combat phase will happen before your regular combat phase"),
  (5296, "phased-out token will phase in at the beginning of its controller's untap step"),
  (5306, "Choices made for permanents as they entered the battlefield are remembered"),
  (5297, "commit only one crime per spell or ability they control"),
  (5298, "targets at least one opponent, at least one permanent, spell, or ability an opponent controls"),
  (5305, "Changing the target or targets of a spell or ability won't affect"),
  (5310, "trigger at the same time as an ability that triggers whenever you commit a crime"),
  (5299, "Any \"enters\" abilities of the copied permanent will trigger"),
  (5308, "Except for also being an artifact, Phyrexian Metamorph copies exactly"),
  (5320, "copies a noncreature artifact, it is no longer a creature"),
  (5321, "You may choose only a permanent that's already on the battlefield"),
  (5344, "enters as whatever the chosen creature copied, except it's also an artifact"),
  (5345, "X is considered to be zero"),
  (5346, "Phyrexian Metamorph is not a token"),
  (5300, "may choose to sacrifice zero other permanents"),
  (5333, "put one into your graveyard before you can sacrifice anything"),
  (5335, "return that card to its owner's library first"),
  (5337, "won't be put onto the stack until after you've drawn cards"),
  (5339, "put it into the command zone before its ability puts it into your library"),
  (5340, "leaves the graveyard or exile while its last ability is on the stack"),
  (5342, "two or fewer cards in their library, the God is put on the bottom"),
  (5353, "you decide whether to put that card into its owner's library"),
  (5301, "must double each kind of counter on the permanents it targets"),
  (5302, "Because Wastes is a basic land"),
  (5303, "Casting the target card causes it to leave your graveyard and become a new object"),
  (5304, "Changeling is a characteristic-defining ability. It functions in all zones"),
  (5307, "Empowered Autogenerator's activated ability is a mana ability"),
  (5309, "use its power from when it was last on the battlefield"),
  (5311, "doesn't allow you to play lands on other players' turns"),
  (5312, "Horizon Explorer's last ability will trigger once for each player you attack"),
  (5313, "Baloth Prime leaves the battlefield at the same time as you sacrifice"),
  (5314, "Centaur Vinecrasher and a land card are put into your graveyard at the same time"),
  (5315, "doesn't count as \"crewing\" that Vehicle"),
  (5316, "base power and toughness will be set to 3/3"),
  (5317, "Effects that allow you to \"cast\" a card don't allow you to play a land card"),
  (5318, "Use the number of charge counters on it as it last existed on the battlefield"),
  (5319, "If Kilo is tapped to station a permanent, its last ability will resolve before"),
  (5322, "using Scouring Swarm's copiable values from when it was last on the battlefield"),
  (5323, "Soul of Windgrace enters the battlefield attacking, its first ability triggers only once"),
  (5324, "Surge Conductor's ability will trigger for each of those nontoken artifacts"),
  (5325, "Szarel leaves the battlefield at the same time as you sacrifice"),
  (5326, "use its power as it last existed on the battlefield to determine how many +1/+1 counters"),
  (5327, "If Tear Asunder is kicked, it can target any nonland permanent"),
  (5328, "Threefold Thunderhulk leaves the battlefield while its triggered ability is on the stack"),
  (5329, "always enters untapped if you control Horizon Explorer"),
  (5330, "value of that X is 0"),
  (5331, "Mayhem Devil's ability will resolve before that spell or ability"),
  (5332, "must get one of each kind of counter they already have"),
  (5334, "If a spell has multiple instances of sunburst, each one applies"),
  (5336, "Splendid Reclamation's effect puts that land onto the battlefield tapped"),
  (5338, "The Gitrog Monster's last ability triggers only once"),
  (5341, "put into its owner's graveyard as a state-based action before"),
  (5343, "each instance of sunburst works separately"),
  (5347, "The Mycosynth Gardens becomes a copy of whatever that artifact copied"),
  (5349, "use the value chosen for X when calculating that spell's mana value"),
  (5350, "each opponent may choose to sacrifice any permanent they control that shares any card type"),
  (5351, "new top card won't be revealed until you finish doing so"),
  (5352, "mana spent to pay those costs will count"),
  (5354, "If you control more than one Oracle of Mul Daya, the effects of their first abilities are cumulative"),
  (5355, "stays on top of your library"),
  (5356, "new top card is another land card, you can play that one too"),
  (5357, "If you sacrifice Korvold, its last ability triggers"),
  (5358, "If you sacrifice Mayhem Devil, its ability triggers"),
  (5359, "Korvold's last ability will resolve before that spell or ability"),
  (5360, "you can attack with Korvold. You won't sacrifice anything"),
  (5361, "Wastes must be in your card pool"),
  (5362, "exiled as you leave the game"),
  (5363, "will enter as a copy of whatever Scouring Swarm is copying"),
  (5364, "Juri's first ability doesn't allow you to sacrifice any permanents"),
  (5365, "Korvold's last ability is a triggered ability, not an activated ability"),
  (5366, "Long-Range Sensor's first ability will trigger once for each player you attack"),
  (5367, "check if there are thirty or more counters among artifacts and creatures you control"),
  (5368, "Mayhem Devil itself doesn't allow any player to sacrifice any permanents"),
  (5369, "counts times that creature attacked before Moraug was on the battlefield"),
  (5370, "The first time a creature attacks in a turn, the +1/+0 bonus will apply"),
  (5371, "In all other zones, it's a 0/0 creature card"),
  (5372, "Once Pentad Prism has run out of charge counters, it remains on the battlefield"),
  (5373, "opponents can't try to change by how much Emry's cost is reduced"),
  (5374, "Oracle of Mul Daya doesn't change the times when you can play a land card"),
  (5375, "counts the number of land cards in your graveyard as it resolves"),
  (5376, "including Steel Overseer"),
  (5377, "Sunburst checks what mana was actually spent to cast the spell"),
  (5378, "Sunburst checks what mana was actually spent to cast the spell"),
  (5379, "Swan Song can target a spell that can't be countered"),
  (5380, "doesn't allow you to activate abilities (such as cycling) of land cards in your graveyard"),
  (5381, "doesn't change the times when you can play those land cards"),
  (5382, "copies exactly what was printed on the original artifact"),
  (5383, "works in all zones, not just on the battlefield"),
  (5384, "Colorless is not a color"),
  (5385, "reduces only the generic mana in Emry's cost"),
  (5386, "cumulative with similar effects"),
  (5387, "mana value of a creature token is 0"),
  (5388, "sacrifice of a land is part of the cost of casting Harrow"),
  (5389, "doesn't have to have resolved yet or at all"),
  (5390, "subtype Shapeshifter that appears on the type line"),
  (5391, "token copy will have Scouring Swarm's abilities"),
  (5392, "doesn't copy whether Scouring Swarm is tapped or untapped"),
  (5393, "resolves before the spell that caused it to trigger"),
  (5394, "do not count toward your normal one land you can play each turn"),
  (5395, "value of X is determined only once, as Formless Genesis resolves"),
  (5396, "There won't be an additional main phase after the additional combat phase"),
  (5397, "reduce only the generic portion of the artifact spell's total cost"),
  (5398, "doesn't change the mana cost or mana value of an artifact spell"),
  (5399, "Land cards in your graveyard can't be returned this way"),
  (5400, "mana value of the spell remains unchanged"),
  (5401, "put another counter on it for each counter it already has"),
  (5402, "Wastes is not a land type"),
  (5403, "If one of those players can't discard a card (such as by having no cards in hand), that player must sacrifice a permanent"),
  (5404, "You may use the retrace ability to cast it again"),
  (5405, "reveal each one before you draw it"),
  (5406, "Golem Foundry's first ability triggers and goes on the stack on top of it"),
  (5407, "activate the last ability only if World Breaker is in your graveyard"),
  (5408, "choose no targets if you don't want to double the counters"),
  (5409, "choose not to copy anything"),
  (5410, "choose to find one basic land card with Myriad Landscape's last ability"),
  (5411, "choose the land card as the triggered ability resolves"),
  (5412, "You control Mayhem Devil's triggered ability and choose the target"),
  (5413, "do not have to find a mountain or forest card"),
  (5414, "a second \"reflexive\" ability triggers when you discard one or more land cards this way"),
  (5415, "activate Soul of Windgrace's last ability even if it's already tapped"),
  (5416, "search for any land card with one of the basic land types, even if that land isn't a basic land"),
  (5417, "must follow the normal timing permissions and restrictions for the target artifact card"),
  (5418, "pay all costs and follow all timing rules for cards cast with the permission granted by Exploration Broodship"),
  (5419, "pay all costs and follow all timing rules for cards played with the permission granted by Evendo Brushrazer"),
  (5420, "Only count the cards that are land cards in the graveyard. If a player sacrifices a land token, you won't draw a card for it")
] == none

end Mtg.Engine.EocRulingTests.Part3

/-! ## Consolidated from `EosOracleTests.lean` -/

-- Merged from EosOracleTests.lean
/-!
# Edge of Eternities Bonus Sheet (EOS) Oracle rulings table invariants

Every official Gatherer judge ruling for *Edge of Eternities Bonus Sheet* (EOS)
is recorded in `uniqueOracleRulings`. Full EOS catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for EOS rulings live in `Mtg.Engine.EosOracleTests2`,
`Mtg.Engine.EosOracleTests3`, and `Mtg.Engine.Tests.EdgeOfEternitiesBonusSheet`.
-/

namespace Mtg.Engine.EosRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueEosOracleRulingCount == 73
#guard uniqueEosOracleRulings.all (fun r => (eosRuling r.id).id == r.id)
#guard uniqueEosOracleRulings.all (fun r => r.sets.any (· == "eos"))
#guard (uniqueEosOracleRulings.filter (fun r => r.id ≥ 5421)).size == 50

end Mtg.Engine.EosRulingTests.Part1

-- Merged from EosOracleTests2.lean
/-
# Engine behavior for Edge of Eternities Bonus Sheet (EOS) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for official Gatherer EOS Oracle
rulings `5421–5445` (plus shared EOS rulings `437`, `1272`, `1571`, `2064`, and
`5121`):
- **`Sunken Citadel`** (`5421`, `5470`): `"Land sources"` includes land
  permanents on the battlefield and land cards in hand/graveyard; two mana may
  be spent on one ability or split across two different abilities.
- **`Thespian's Stage`** (`5422`, `5449`, `5458`, `5466`): copies copiable
  values only (unanimated land, no counters), does not untap, skips ETB triggers
  and enters-with/as-enters replacements, loses `{T}: Add {C}`, and keeps its
  own `{2}, {T}` copy ability indefinitely.
- **`Meteor Crater`** (`5423`, `5460`): lands are colorless; cannot produce
  colorless mana; adds mana of any color among colored permanents you control.
- **`Mystifying Maze`** (`5424`, `5427`, `5464`): exiles an opponent's
  attacking creature (including one attacking a planeswalker or another player)
  and returns it tapped at the beginning of the next end step even if Mystifying
  Maze leaves the battlefield.
- **`Blast Zone`** (`5425`, `1272`, `5121`): `{X}{X}` requires paying `2 * X`;
  LKI charge counters after sacrificing itself destroy matching nonland
  permanents, with `{X}` in mana cost treated as 0 and non-copy tokens having
  mana value 0.
- **`Echoing Deeps`** (`5426`, `5430`, `5443`): declining enters untapped;
  copying a land card in a graveyard enters tapped as a copy of the printed land
  card with subtype `Cave` in addition, triggering copied ETB abilities and
  applying copied `"enters with"` / `"as enters"` replacements.
- **`Wandering Fumarole`** (`5428`, `5431`, `5432`, `5457`): Layer 7d P/T
  switching applies after all other P/T modifiers (such as `+2/+0`), switching
  twice restores original P/T, and nonlethal marked damage becomes lethal after
  switching.
- **`Blinkmoth Nexus`** (`5429`, `5442`, `1571`): summoning sickness prevents
  attacking and `{T}` abilities; can target itself with `+1/+1` once animated;
  activating after blocking does not remove it from combat.
- **`Contested War Zone`** (`5434`, `5446`, `5461`, `5465`): combat-damage
  control change does not tap or untap it, `"you"` follows its current
  controller, and `{1}, {T}` buffs all attacking creatures.
- **`Celestial Colonnade`** (`5435`, `5451`): tapping for mana after attacking
  does not remove it from combat, and tapping to pay an attack tax still lets it
  attack.
- **`Endless Sands`** (`5436`, `5445`, `2064`): linked exile returns exiled
  creature cards (not tokens or animated lands), and leaving and returning
  creates a new object with no access to previously exiled cards.
- **`Power Depot`** (`5437`, `5454`, `5463`, `5468`): enters with a `+1/+1`
  counter as a land, modular triggers on dying regardless of card types (and
  uses LKI `+1/+1` count when killed as a creature by minus-one/minus-one counters), cannot
  be cast as a spell, and its restricted mana cannot pay non-battlefield
  artifact card abilities.
- **`Gemstone Caverns`** (`5438`, `437`): non-starting-player pregame placement
  with a luck counter and hand exile; multiple copies survive pregame until
  Turn 1 upkeep SBA legend rule; produces `{C}` without a luck counter and any
  color with one.
- **`Inventors' Fair`** (`5444`, `5450`, `5467`): upkeep intervening-if checks
  three artifacts on trigger and resolution (allowing different artifacts).
-/

namespace Mtg.Engine.EosRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eosMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrEos2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesEos2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 5421, 5470 — `Sunken Citadel` (land sources in any zone; splitting two mana) -/

#guard
  -- 5421 & 5470: Sunken Citadel chooses red as it enters tapped; tapping its second ability adds
  -- {R}{R} spendable on battlefield land abilities AND land cards in hand (cycling), split across
  -- two different abilities, and NOT spendable on a creature spell or creature ability!
  let cyclingLand : CardDef := fromOracle [
    "Cycle Dune",
    "Land",
    "{T}: Add {R}.",
    "Cycling {R}"
  ]
  let g0 := addToHand eosMain2 sunkenCitadel ⟨0⟩
  let scCard := handCardNamed g0 ⟨0⟩ "Sunken Citadel"
  let g1 := mustApply g0 ⟨0⟩ (.playLand scCard.id)
  -- Choose red as Sunken Citadel enters tapped
  let g2 :=
    match g1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .asEntersChooseColor .red) with
      | some rid => mustApply g1 ⟨0⟩ (.chooseReplacement rid)
      | none => g1
    | _ => g1
  let sc := namedPermanent g2 "Sunken Citadel"
  let enteredTappedRed := sc.status.tapped && sc.status.chosenColor == some .red
  let g3 := setTapped g2 sc.id false
  let g3 := addToHand (addPermanent g3 desertedTemple ⟨0⟩ ⟨0⟩) cyclingLand ⟨0⟩
  let g3 := addPermanent g3 mountain ⟨0⟩ ⟨0⟩
  let g3 := setTapped g3 (namedPermanent g3 "Mountain").id true
  -- Activate Sunken Citadel's second mana ability (index 1) -> {R}{R} for land sources
  let g4 := mustApply g3 ⟨0⟩ (.activateManaAbility sc.id 1 #[.colored .red, .colored .red] #[])
  let pool := (g4.player ⟨0⟩).manaPool
  let cantPaySpell := !pool.canPay (ManaCost.ofColor .red) (ManaSpend.forSpell (types := #[.instant]))
  let cantPayCreatureAb := !pool.canPay (ManaCost.ofColor .red)
    (ManaSpend.forAbility (sourceTypes := #[.creature]) (sourceOnBattlefield := true))
  let canPayHandLand := pool.canPay (ManaCost.ofColor .red)
    (ManaSpend.forAbility (sourceTypes := #[.land]) (sourceOnBattlefield := false))
  -- Split the {R}{R}: spend {R} on Deserted Temple ({1}, {T}: Untap Mountain) and {R} on cycling Cycle Dune from hand!
  let dt := namedPermanent g4 "Deserted Temple"
  let mtn := namedPermanent g4 "Mountain"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.activate dt.id 1)) ⟨0⟩ (.target (.permanent mtn.id))) ⟨0⟩ .pay) 40
  let cyc := handCardNamed g5 ⟨0⟩ "Cycle Dune"
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.activate cyc.id (abIdx g5 cyc "Draw a card"))) ⟨0⟩ .pay) 40
  let splitWorked := !(namedPermanent g6 "Mountain").status.tapped && inGraveyard g6 ⟨0⟩ "Cycle Dune"
  enteredTappedRed && cantPaySpell && cantPayCreatureAb && canPayHandLand && splitWorked

/-! ## 5422, 5449, 5458, 5466 — `Thespian's Stage` (copiable values, no ETB/counters, indefinite, stays tapped) -/

#guard
  -- 5422, 5458, 5466: Animate Celestial Colonnade into a 4/4 Elemental creature, then copy it with
  -- Thespian's Stage: Stage becomes an unanimated Celestial Colonnade (not a creature!), stays tapped,
  -- loses `{T}: Add {C}`, gains `{T}: Add {W} or {U}` & animate, and keeps `{2}, {T}` copy ability!
  let g0 := addPermanent (addPermanent eosMain2 thespiansStage ⟨0⟩ ⟨0⟩) celestialColonnade ⟨0⟩ ⟨0⟩
  let g0 := everyColor g0 ⟨0⟩ 10
  let col0 := namedPermanent g0 "Celestial Colonnade"
  let stg0 := namedPermanent g0 "Thespian's Stage"
  -- Animate Celestial Colonnade (index 1)
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate col0.id 1)) ⟨0⟩ .pay) 40
  let colIsCreature := g1.isCreature (g1.object! col0.id)
  -- Activate Thespian's Stage (index 1) targeting animated Celestial Colonnade
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate stg0.id 1)) ⟨0⟩ (.target (.permanent col0.id))) ⟨0⟩ .pay) 40
  let stg2 := g2.object! stg0.id
  let notCreature := !g2.isCreature stg2
  let stillTapped := stg2.status.tapped
  let namedCol := g2.name stg2 == "Celestial Colonnade"
  let manaTypes := g2.intrinsicLandMana stg2
  let lostColorlessGainedWU := !manaTypes.contains .colorless && manaTypes.contains (.colored .white) && manaTypes.contains (.colored .blue)
  -- Keeps its own copy ability (3 activated abilities total: {T}: Add W/U, {3}{W}{U}: animate, {2}{T}: copy)
  let keptCopyAb := (g2.activatedAbilitiesOf stg2).size == 3
  -- 5449: Copying Blast Zone does NOT give Thespian's Stage a charge counter; copying Lotus Field does NOT trigger sacrifice!
  let gB0 := addPermanent (addPermanent eosMain2 thespiansStage ⟨0⟩ ⟨0⟩) blastZone ⟨0⟩ ⟨0⟩
  let gB0 := addPermanent (everyColor gB0 ⟨0⟩ 6) lotusField ⟨0⟩ ⟨0⟩
  let stgB := namedPermanent gB0 "Thespian's Stage"
  let bzB := namedPermanent gB0 "Blast Zone"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB0 ⟨0⟩ (.activate stgB.id 1)) ⟨0⟩ (.target (.permanent bzB.id))) ⟨0⟩ .pay) 40
  let noChargeCounter := (gB1.object! stgB.id).status.charge == 0
  let gB2 := setTapped gB1 stgB.id false
  let lfB := namedPermanent gB2 "Lotus Field"
  -- Re-copy Lotus Field using the preserved copy ability (last activated ability)
  let copyIdx := (gB2.activatedAbilitiesOf (gB2.object! stgB.id)).size - 1
  let gB3 := Idle.settle (mustApply (mustApply (mustApply gB2 ⟨0⟩ (.activate stgB.id copyIdx)) ⟨0⟩ (.target (.permanent lfB.id))) ⟨0⟩ .pay) 40
  let noEtbSacrifice := gB3.name (gB3.object! stgB.id) == "Lotus Field" && gB3.battlefield.size == 3
  colIsCreature && notCreature && stillTapped && namedCol && lostColorlessGainedWU && keptCopyAb && noChargeCounter && noEtbSacrifice

/-! ## 5423, 5460 — `Meteor Crater` (lands are colorless; can't produce colorless; colored permanent colors) -/

#guard
  -- 5423 & 5460: With only lands (colorless), Meteor Crater produces NO mana and cannot add {C}.
  -- With Grizzly Bears (green), Meteor Crater produces {G} (and still cannot produce {C} or {U}).
  let g0 := addPermanent (addPermanent eosMain2 meteorCrater ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let mc0 := namedPermanent g0 "Meteor Crater"
  let noneWithOnlyLands := (g0.intrinsicLandMana mc0).isEmpty &&
    isErrEos2 (g0.apply ⟨0⟩ (.tapForMana mc0.id .colorless))
  let g1 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let mc1 := namedPermanent g1 "Meteor Crater"
  let onlyGreen := g1.intrinsicLandMana mc1 == #[.colored .green] &&
    isErrEos2 (g1.apply ⟨0⟩ (.tapForMana mc1.id .colorless))
  let g2 := mustApply g1 ⟨0⟩ (.tapForMana mc1.id (.colored .green))
  let addedGreen := (g2.player ⟨0⟩).manaPool.get (.colored .green) == 1
  noneWithOnlyLands && onlyGreen && addedGreen

/-! ## 5424, 5427, 5464 — `Mystifying Maze` (attacking opponent's creature; returns even if Maze leaves) -/

#guard
  -- 5427: Opponent attacks with Grizzly Bears; Player 0 exiles it with Mystifying Maze, then
  -- Strip Mine destroys Mystifying Maze before the end step; Grizzly Bears still returns tapped at end step!
  let g0 := addPermanent (addPermanent (addPermanent eosMain2 mystifyingMaze ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) stripMine ⟨0⟩ ⟨0⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bears1.id])
  -- Pass priority from Player 0 to Player 1 in declare attackers step, then supply mana for Mystifying Maze
  let g3 := everyColor (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ 6
  let maze := namedPermanent g3 "Mystifying Maze"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨1⟩ (.activate maze.id 1)) ⟨1⟩ (.target (.permanent bears1.id))) ⟨1⟩ .pay) 40
  let exiledNow := !onBattlefield g4 "Grizzly Bears" && inExile g4 "Grizzly Bears"
  -- Player 0 sacrifices Strip Mine to destroy Mystifying Maze before the end step!
  let sm := namedPermanent g4 "Strip Mine"
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.activate sm.id 1)) ⟨0⟩ (.target (.permanent maze.id))) 40
  let mazeGone := !onBattlefield g5 "Mystifying Maze"
  -- Advance to end step and settle delayed return trigger!
  let g6 := Idle.settle (skipTo g5 .end 60) 40
  let returnedTapped := onBattlefield g6 "Grizzly Bears" && (namedPermanent g6 "Grizzly Bears").status.tapped
  exiledNow && mazeGone && returnedTapped

/-! ## 5425, 1272, 5121 — `Blast Zone` (`{X}{X}` = `2*X`; LKI charge counters; MV 0 for `{X}` & tokens) -/

#guard
  -- 5425: Blast Zone enters with 1 charge counter. Activating `{X}{X}, {T}` with X = 1 costs {2}
  -- (not {1}!), putting 1 charge counter on Blast Zone (total 2). Sacrificing Blast Zone destroys
  -- Grizzly Bears (MV 2) while leaving Hill Giant (MV 4), a 0-MV token, and Lands untouched!
  let g0 := addToHand eosMain2 blastZone ⟨0⟩
  let bzCard := handCardNamed g0 ⟨0⟩ "Blast Zone"
  let g1 := mustApply g0 ⟨0⟩ (.playLand bzCard.id)
  let bz1 := namedPermanent g1 "Blast Zone"
  let enteredWith1 := bz1.status.charge == 1
  -- With only {1} mana, choosing X = 1 for {X}{X} reverses (cannot pay {2})!
  let gOnly1 := withRedMana g1 ⟨0⟩ 1
  let gProp1 := mustApply (mustApply gOnly1 ⟨0⟩ (.activate bz1.id 1)) ⟨0⟩ (.chooseX 1)
  let cantPaySingle :=
    match gProp1.apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.log.any (fun s => mentions s "reversed") && gRev.stack.isEmpty
  -- With {2} mana, X = 1 pays {2} and puts 1 charge counter (total 2)
  let g2 := withRedMana g1 ⟨0⟩ 2
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate bz1.id 1)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay) 40
  let nowTwo := (namedPermanent g3 "Blast Zone").status.charge == 2
  -- Add targets: Grizzly Bears (MV 2), Hill Giant (MV 4), 1/1 token (MV 0), Mountain (Land)
  let tokDef : CardDef := { grizzlyBears with name := "Zero Token", manaCost := ManaCost.empty, isToken := true }
  let g4 := addPermanent (addPermanent (addPermanent (addPermanent g3 grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) tokDef ⟨1⟩ ⟨1⟩) mountain ⟨1⟩ ⟨1⟩
  let bz4 := namedPermanent g4 "Blast Zone"
  let g4 := withRedMana (setTapped g4 bz4.id false) ⟨0⟩ 3
  -- Activate `{3}, {T}, Sacrifice Blast Zone`: uses LKI charge count = 2!
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.activate bz4.id 2)) ⟨0⟩ .pay) 40
  let destroyedMV2Only := !onBattlefield g5 "Grizzly Bears" &&
    onBattlefield g5 "Hill Giant" && onBattlefield g5 "Zero Token" && onBattlefield g5 "Mountain"
  enteredWith1 && cantPaySingle && nowTwo && destroyedMV2Only

/-! ## 5426, 5430, 5443 — `Echoing Deeps` (decline enters untapped; copy GY land tapped + Cave + ETB/counters) -/

#guard
  -- 5443: Declining to copy a graveyard land lets Echoing Deeps enter UNTAPPED!
  let gDecl0 := addToGraveyard (addToHand eosMain2 echoingDeeps ⟨0⟩) blastZone ⟨1⟩
  let edDecl := handCardNamed gDecl0 ⟨0⟩ "Echoing Deeps"
  let gDecl1 := mustApply gDecl0 ⟨0⟩ (.playLand edDecl.id)
  let gDecl2 :=
    match gDecl1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .declineEntersAsCopy) with
      | some rid => mustApply gDecl1 ⟨0⟩ (.chooseReplacement rid)
      | none => gDecl1
    | _ => gDecl1
  let declinedUntapped := onBattlefield gDecl2 "Echoing Deeps" &&
    !(namedPermanent gDecl2 "Echoing Deeps").status.tapped
  -- 5426 & 5430: Copying Blast Zone in opponent's graveyard enters TAPPED, as a Cave, WITH a charge counter!
  let gCopy0 := addToGraveyard (addToHand eosMain2 echoingDeeps ⟨0⟩) blastZone ⟨1⟩
  let edCopy := handCardNamed gCopy0 ⟨0⟩ "Echoing Deeps"
  let gCopy1 := mustApply gCopy0 ⟨0⟩ (.playLand edCopy.id)
  let gCopy2 :=
    match gCopy1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .entersAsCopy) with
      | some rid => mustApply gCopy1 ⟨0⟩ (.chooseReplacement rid)
      | none => gCopy1
    | _ => gCopy1
  let bzCopy := namedPermanent gCopy2 "Blast Zone"
  let copiedTappedCaveCounter := bzCopy.status.tapped &&
    gCopy2.hasSubtype bzCopy .cave && bzCopy.status.charge == 1
  -- 5426: Copying Lotus Field in graveyard triggers its ETB "sacrifice two lands" ability!
  let gLf0 := addPermanent (addPermanent (addToGraveyard (addToHand eosMain2 echoingDeeps ⟨0⟩) lotusField ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let edLf := handCardNamed gLf0 ⟨0⟩ "Echoing Deeps"
  let gLf1 := mustApply gLf0 ⟨0⟩ (.playLand edLf.id)
  let gLf2 :=
    match gLf1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .entersAsCopy) with
      | some rid => mustApply gLf1 ⟨0⟩ (.chooseReplacement rid)
      | none => gLf1
    | _ => gLf1
  let lfTriggered := gLf2.stack.size == 1 && onBattlefield gLf2 "Lotus Field" &&
    gLf2.hasSubtype (namedPermanent gLf2 "Lotus Field") .cave
  declinedUntapped && copiedTappedCaveCounter && lfTriggered

/-! ## 5428, 5431, 5432, 5457 — `Wandering Fumarole` (Layer 7d P/T switch, double switch, lethal damage) -/

#guard
  -- 5431, 5457, 5428: Animate Wandering Fumarole (1/4), switch P/T -> 4/1, then apply +2/+0 -> 4/3
  -- (Layer 7c before 7d!), switch again -> 3/4, and verify 2 damage dealt while 1/4 becomes lethal after switch to 4/1!
  let g0 := everyColor (addPermanent eosMain2 wanderingFumarole ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let wf0 := namedPermanent g0 "Wandering Fumarole"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate wf0.id 1)) ⟨0⟩ .pay) 40
  let is14 := g1.power (g1.object! wf0.id) == 1 && g1.toughness (g1.object! wf0.id) == 4
  -- Activate granted "{0}: Switch power and toughness" (ability index 2)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activate wf0.id 2)) 40
  let is41 := g2.power (g2.object! wf0.id) == 4 && g2.toughness (g2.object! wf0.id) == 1
  -- Give +2/+0 after switching -> Layer 7c makes it 3/4, then Layer 7d switches to 4/3!
  let g3 := g2.createEffect (.pump wf0.id 2 0)
  let is43 := g3.power (g3.object! wf0.id) == 4 && g3.toughness (g3.object! wf0.id) == 3
  -- Switch a second time -> back to 3/4!
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.activate wf0.id 2)) 40
  let is34 := g4.power (g4.object! wf0.id) == 3 && g4.toughness (g4.object! wf0.id) == 4
  -- 5428: Shock (2 damage) on 1/4 Wandering Fumarole is nonlethal; switching P/T to 4/1 makes it lethal!
  let gD0 := everyColor (addToHand g1 shock ⟨0⟩) ⟨0⟩ 2
  let sh := handCardNamed gD0 ⟨0⟩ "Shock"
  let gD1 := Idle.settle (mustApply (proposeTargeted gD0 ⟨0⟩ sh.id (.permanent wf0.id)) ⟨0⟩ .pay) 40
  let survivedAt14 := onBattlefield gD1 "Wandering Fumarole"
  let gD2 := Idle.settle (mustApply gD1 ⟨0⟩ (.activate wf0.id 2)) 40
  let diedAfterSwitch := !onBattlefield gD2 "Wandering Fumarole" && inGraveyard gD2 ⟨0⟩ "Wandering Fumarole"
  is14 && is41 && is43 && is34 && survivedAt14 && diedAfterSwitch

/-! ## 5429, 5442, 1571 — `Blinkmoth Nexus` & animated creature-land summoning sickness -/

#guard
  -- 5442 & 1571: Playing Blinkmoth Nexus this turn and animating it gives it summoning sickness
  -- (cannot tap for mana or attack this turn).
  let gS0 := everyColor (addToHand eosMain2 blinkmothNexus ⟨0⟩) ⟨0⟩ 4
  let bnCard := handCardNamed gS0 ⟨0⟩ "Blinkmoth Nexus"
  let gS1 := mustApply gS0 ⟨0⟩ (.playLand bnCard.id)
  let bn1 := namedPermanent gS1 "Blinkmoth Nexus"
  let gS2 := Idle.settle (mustApply (mustApply gS1 ⟨0⟩ (.activate bn1.id 1)) ⟨0⟩ .pay) 40
  let cantTapSick := isErrEos2 (gS2.apply ⟨0⟩ (.tapForMana bn1.id .colorless))
  let gSAtk := skipToPending gS2 .declareAttackers 40
  let cantAttackSick := isErrEos2 (gSAtk.apply ⟨0⟩ (.declareAttackers #[bn1.id]))
  -- 5429: On a later turn (not summoning sick), Blinkmoth Nexus can animate, block Grizzly Bears,
  -- then tap itself to give itself +1/+1 (becoming 2/2) and stay in combat to trade with 2/2 Bears!
  let gC0 := readyCreaturesEos2 (addPermanent (addPermanent eosMain2 grizzlyBears ⟨0⟩ ⟨0⟩) blinkmothNexus ⟨1⟩ ⟨1⟩)
  let gC1 := skipToPending gC0 .declareAttackers 40
  let bears := namedPermanent gC1 "Grizzly Bears"
  let gC2 := mustApply gC1 ⟨0⟩ (.declareAttackers #[bears.id])
  let gC3 := everyColor (mustApply gC2 ⟨0⟩ .pass) ⟨1⟩ 4
  let bnC := namedPermanent gC3 "Blinkmoth Nexus"
  -- Player 1 animates Blinkmoth Nexus into a 1/1 Blinkmoth artifact creature with flying
  let gC4 := Idle.settle (mustApply (mustApply gC3 ⟨1⟩ (.activate bnC.id 1)) ⟨1⟩ .pay) 40
  let gC5 := skipToPending gC4 .declareBlockers 40
  -- Player 1 blocks Grizzly Bears with Blinkmoth Nexus
  let gC6 := mustApply gC5 ⟨1⟩ (.declareBlockers #[(bnC.id, bears.id)])
  -- Player 0 passes in declare blockers; Player 1 activates Blinkmoth Nexus's last ability targeting itself!
  let gC7 := everyColor (mustApply gC6 ⟨0⟩ .pass) ⟨1⟩ 4
  let gC8 := Idle.settle (mustApply (mustApply (mustApply gC7 ⟨1⟩ (.activate bnC.id 2)) ⟨1⟩ (.target (.permanent bnC.id))) ⟨1⟩ .pay) 40
  let buffed22 := gC8.power (gC8.object! bnC.id) == 2 && gC8.toughness (gC8.object! bnC.id) == 2
  -- Proceed through combat damage: both 2/2 Bears and 2/2 Blinkmoth Nexus die (Nexus was NOT removed from combat!)
  let gC9 := skipTo gC8 .postcombatMain 60
  let tradedInCombat := !onBattlefield gC9 "Grizzly Bears" && !onBattlefield gC9 "Blinkmoth Nexus" && life gC9 ⟨1⟩ == 20
  cantTapSick && cantAttackSick && buffed22 && tradedInCombat

/-! ## 5434, 5435, 5451 — `Contested War Zone` & `Celestial Colonnade` -/

#guard
  -- 5434: Contested War Zone starts tapped under Player 1; Player 0's Grizzly Bears deals combat
  -- damage to Player 1 -> Player 0 gains control of Contested War Zone and it remains tapped!
  let gW0 := readyCreaturesEos2 (addPermanent (addPermanent eosMain2 grizzlyBears ⟨0⟩ ⟨0⟩) contestedWarZone ⟨1⟩ ⟨1⟩)
  let wz0 := namedPermanent gW0 "Contested War Zone"
  let gW0 := gW0.becomeTapped wz0
  let gW1 := skipToPending gW0 .declareAttackers 40
  let bears := namedPermanent gW1 "Grizzly Bears"
  let gW2 := skipTo (mustApply gW1 ⟨0⟩ (.declareAttackers #[bears.id])) .postcombatMain 60
  let wz2 := namedPermanent gW2 "Contested War Zone"
  let stolenStillTapped := gW2.controllerOf wz2 == some ⟨0⟩ && wz2.status.tapped
  -- 5451: Celestial Colonnade (vigilance) attacks untapped, then taps for {W} during combat and still deals 4 damage!
  let gCol0 := readyCreaturesEos2 (everyColor (addPermanent eosMain2 celestialColonnade ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
  let col := namedPermanent gCol0 "Celestial Colonnade"
  let gCol1 := Idle.settle (mustApply (mustApply gCol0 ⟨0⟩ (.activate col.id 1)) ⟨0⟩ .pay) 40
  let gCol2 := skipToPending gCol1 .declareAttackers 40
  let gCol3 := mustApply gCol2 ⟨0⟩ (.declareAttackers #[col.id])
  let untappedAttacking := !(gCol3.object! col.id).status.tapped
  let gCol4 := mustApply gCol3 ⟨0⟩ (.tapForMana col.id (.colored .white))
  let gCol5 := skipTo gCol4 .postcombatMain 60
  let stillDealt4 := life gCol5 ⟨1⟩ == 16
  stolenStillTapped && untappedAttacking && stillDealt4

/-! ## 5436, 5445, 2064 — `Endless Sands` (linked exile, leaving resets link, non-creature cards don't return) -/

#guard
  -- 5445: Exile both Grizzly Bears (creature card) and an animated Mutavault (land card, not a creature card
  -- in exile) with Endless Sands. Sacrificing Endless Sands returns Grizzly Bears and leaves Mutavault in exile!
  let g0 := readyCreaturesEos2 (everyColor (addPermanent (addPermanent (addPermanent eosMain2 endlessSands ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) mutavault ⟨0⟩ ⟨0⟩) ⟨0⟩ 10)
  let es := namedPermanent g0 "Endless Sands"
  let bears := namedPermanent g0 "Grizzly Bears"
  let mv := namedPermanent g0 "Mutavault"
  -- Exile Grizzly Bears with Endless Sands
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate es.id 1)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  -- Untap Endless Sands, animate Mutavault, exile Mutavault with Endless Sands
  let g2 := setTapped g1 es.id false
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate mv.id 1)) ⟨0⟩ .pay) 40
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate es.id 1)) ⟨0⟩ (.target (.permanent mv.id))) ⟨0⟩ .pay) 40
  -- Untap and activate Endless Sands's last ability ({4}, {T}, Sacrifice)
  let g5 := setTapped g4 es.id false
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.activate es.id 2)) ⟨0⟩ .pay) 40
  let returnedBearsOnly := onBattlefield g6 "Grizzly Bears" && !onBattlefield g6 "Mutavault" && inExile g6 "Mutavault"
  -- 5436: If Endless Sands leaves and returns as a new object, sacrificing the new object does NOT return old exiled cards!
  let gL0 := everyColor (addPermanent (addPermanent eosMain2 endlessSands ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 10
  let esL := namedPermanent gL0 "Endless Sands"
  let bearsL := namedPermanent gL0 "Grizzly Bears"
  let gL1 := Idle.settle (mustApply (mustApply (mustApply gL0 ⟨0⟩ (.activate esL.id 1)) ⟨0⟩ (.target (.permanent bearsL.id))) ⟨0⟩ .pay) 40
  -- Bounce Endless Sands to hand and replay it (new object!)
  let (gL2, esHandId) := gL1.move esL.id (.hand ⟨0⟩)
  let gL3 := mustApply gL2 ⟨0⟩ (.playLand esHandId)
  let esNew := namedPermanent gL3 "Endless Sands"
  let gL4 := Idle.settle (mustApply (mustApply gL3 ⟨0⟩ (.activate esNew.id 2)) ⟨0⟩ .pay) 40
  let lostInDunes := !onBattlefield gL4 "Grizzly Bears" && inExile gL4 "Grizzly Bears"
  returnedBearsOnly && lostInDunes

/-! ## 5437, 5454, 5463, 5468 — `Power Depot` (Artifact Land, Modular 1, LKI minus-one/minus-one, restricted mana) -/

#guard
  -- 5454 & 5468: Power Depot cannot be cast as a spell; played as a land it enters tapped with a +1/+1
  -- counter (Modular 1); when destroyed as a noncreature Artifact Land, Modular triggers and moves its +1/+1
  -- counter onto target artifact creature!
  let artBot : CardDef := fromOracle ["Test Bot", "{2}", "Artifact Creature — Construct", "2/2"]
  let g0 := addPermanent (addToHand eosMain2 powerDepot ⟨0⟩) artBot ⟨0⟩ ⟨0⟩
  let pdCard := handCardNamed g0 ⟨0⟩ "Power Depot"
  let cantCast := isErrEos2 (g0.apply ⟨0⟩ (.cast pdCard.id))
  let g1 := mustApply g0 ⟨0⟩ (.playLand pdCard.id)
  let pd1 := namedPermanent g1 "Power Depot"
  let enteredWithCounter := pd1.status.tapped && pd1.status.plusOnePlusOne == 1
  -- 5463: Power Depot's second mana ability pays for artifact spells and battlefield artifact abilities,
  -- NOT artifact cards in hand/graveyard (e.g. cycling/unearth)!
  let g2 := setTapped g1 pd1.id false
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility pd1.id 1 #[.colored .blue] #[])
  let pool := (g3.player ⟨0⟩).manaPool
  let manaRestrictionOk :=
    pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forSpell (types := #[.artifact])) &&
    pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forAbility (sourceTypes := #[.artifact]) (sourceOnBattlefield := true)) &&
    !pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forAbility (sourceTypes := #[.artifact]) (sourceOnBattlefield := false)) &&
    !pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forSpell (types := #[.creature]))
  -- Destroy Power Depot with Strip Mine -> Modular trigger targets Test Bot and puts 1 +1/+1 counter on it!
  let g4 := addPermanent g3 stripMine ⟨0⟩ ⟨0⟩
  let sm := namedPermanent g4 "Strip Mine"
  let bot := namedPermanent g4 "Test Bot"
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.activate sm.id 1)) ⟨0⟩ (.target (.permanent pd1.id))
  let g6 := passBoth g5
  -- Modular trigger asks for target artifact creature (Test Bot), then optional accept!
  let g7 := passBoth (mustApply g6 ⟨0⟩ (.target (.permanent bot.id)))
  let g8 := Idle.settle (mustApply g7 ⟨0⟩ .accept) 40
  let modularMovedCounter := (namedPermanent g8 "Test Bot").status.plusOnePlusOne == 1
  -- 5437: If animated Power Depot (with a +1/+1 counter) dies to lethal -1/-1 counters simultaneously
  -- via SBA, LKI still sees its +1/+1 counter and Modular moves 1 +1/+1 counter onto Test Bot!
  let animLand : CardDef := fromOracle [
    "Animate Land Test",
    "{G}",
    "Instant",
    "Target land becomes a 1/1 creature until end of turn. It's still a land."
  ]
  let putNegTwo : CardDef := fromOracle [
    "Wither Touch",
    "{B}",
    "Instant",
    "Put two -1/-1 counters on target creature."
  ]
  let gN0 := everyColor (addToHand (addToHand (addPermanent (addToHand eosMain2 powerDepot ⟨0⟩) artBot ⟨0⟩ ⟨0⟩) animLand ⟨0⟩) putNegTwo ⟨0⟩) ⟨0⟩ 4
  let pdNCard := handCardNamed gN0 ⟨0⟩ "Power Depot"
  let gN1 := mustApply gN0 ⟨0⟩ (.playLand pdNCard.id)
  let pdN := namedPermanent gN1 "Power Depot"
  let botN := namedPermanent gN1 "Test Bot"
  let animCard := handCardNamed gN1 ⟨0⟩ "Animate Land Test"
  let gN2 := Idle.settle (mustApply (proposeTargeted gN1 ⟨0⟩ animCard.id (.permanent pdN.id)) ⟨0⟩ .pay) 40
  let negCard := handCardNamed gN2 ⟨0⟩ "Wither Touch"
  -- Put two -1/-1 counters on 2/2 (1/1 + 1 +1/+1 counter) Power Depot -> toughness 0 & counter cancellation simultaneously!
  let gN3 := passBoth (mustApply (proposeTargeted gN2 ⟨0⟩ negCard.id (.permanent pdN.id)) ⟨0⟩ .pay)
  let gN4 := passBoth (mustApply gN3 ⟨0⟩ (.target (.permanent botN.id)))
  let gN5 := Idle.settle (mustApply gN4 ⟨0⟩ .accept) 40
  let lkiModularWorked := !onBattlefield gN5 "Power Depot" && (namedPermanent gN5 "Test Bot").status.plusOnePlusOne == 1
  cantCast && enteredWithCounter && manaRestrictionOk && modularMovedCounter && lkiModularWorked

/-! ## 5438, 437 — `Gemstone Caverns` (non-starting player pregame, luck counter + hand exile, legend rule at Turn 1 upkeep) -/

#guard
  -- 437 & 5438: Player 0 (starting player) with Gemstone Caverns in hand gets NO pregame offer.
  -- Player 1 (non-starting player) with TWO Gemstone Caverns and two Forests in hand puts BOTH
  -- Gemstone Caverns onto the battlefield with luck counters, exiling two cards from hand;
  -- when Turn 1 begins, SBA legend rule puts one Gemstone Caverns into Player 1's graveyard
  -- before Player 0 gets priority in the upkeep step!
  let g0 := emptyHand (emptyHand afterDraw ⟨0⟩) ⟨1⟩
  let g0 := addToHand g0 gemstoneCaverns ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (addToHand g0 gemstoneCaverns ⟨1⟩) gemstoneCaverns ⟨1⟩) forest ⟨1⟩) mountain ⟨1⟩
  let g0 := g0.change (.awaitingOpeningBegin true)
  let g1 := g0.applyOpeningHandActions
  -- Starting player (0) was skipped; prompt is for Player 1!
  let p1PromptedFirst :=
    match g1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.beginOnBattlefield ids) _ _) => ids.size == 2
    | _ => false
  -- Player 1 accepts first Gemstone Caverns, then exiles Forest from hand
  let g2 := mustApply g1 ⟨1⟩ .accept
  let forestId := (handCardNamed g2 ⟨1⟩ "Forest").id
  let g3 := mustApply g2 ⟨1⟩ (.choosePermanents #[forestId])
  -- Player 1 accepts second Gemstone Caverns, then exiles Mountain from hand
  let g4 := mustApply g3 ⟨1⟩ .accept
  let mtnId := (handCardNamed g4 ⟨1⟩ "Mountain").id
  let g5 := mustApply g4 ⟨1⟩ (.choosePermanents #[mtnId])
  -- Both entered during pregame, then Turn 1 began and legend-rule SBA prompted Player 1 to choose which to keep!
  let bothExiled := inExile g5 "Forest" && inExile g5 "Mountain"
  let legendRuleAtUpkeep :=
    match g5.pending with
    | .chooseLegend ⟨1⟩ _ ids => ids.size == 2
    | _ => false
  let g6 :=
    match g5.pending with
    | .chooseLegend ⟨1⟩ _ ids =>
      match ids[0]? with
      | some keepId => mustApply g5 ⟨1⟩ (.keepLegend keepId)
      | none => g5
    | _ => g5
  let oneCavernsWithLuck :=
    (g6.battlefield.filter (fun o => o.name == "Gemstone Caverns")).size == 1 &&
    inGraveyard g6 ⟨1⟩ "Gemstone Caverns" &&
    (namedPermanent g6 "Gemstone Caverns").status.luck == 1
  -- Conditional mana + Reflecting Pool: with luck counter -> any color (not {C}); without -> {C} only!
  let gM0 := addPermanent (addPermanent eosMain2 gemstoneCaverns ⟨0⟩ ⟨0⟩) reflectingPool ⟨0⟩ ⟨0⟩
  let gc0 := namedPermanent gM0 "Gemstone Caverns"
  let rp0 := namedPermanent gM0 "Reflecting Pool"
  let rp0Out := (gM0.manaAbilityDefs rp0)[0]!.output.producibleTypes
  let noLuckOnlyC := gM0.intrinsicLandMana gc0 == #[.colorless] &&
    rp0Out == #[.colorless] &&
    ((mustApply gM0 ⟨0⟩ (.tapForMana rp0.id .colorless)).player ⟨0⟩).manaPool.get .colorless == 1 &&
    ((mustApply gM0 ⟨0⟩ (.tapForMana rp0.id (.colored .blue))).player ⟨0⟩).manaPool.get (.colored .blue) == 0
  let gM1 := gM0.addCounters gc0 .luck 1
  let gc1 := namedPermanent gM1 "Gemstone Caverns"
  let rp1 := namedPermanent gM1 "Reflecting Pool"
  let rp1Out := (gM1.manaAbilityDefs rp1)[0]!.output.producibleTypes
  let withLuckAnyColor := !(gM1.intrinsicLandMana gc1).contains .colorless &&
    (gM1.intrinsicLandMana gc1).size == 5 &&
    rp1Out.size == 5 && !rp1Out.contains .colorless &&
    ((mustApply gM1 ⟨0⟩ (.tapForMana rp1.id (.colored .blue))).player ⟨0⟩).manaPool.get (.colored .blue) == 1 &&
    ((mustApply gM1 ⟨0⟩ (.tapForMana rp1.id .colorless)).player ⟨0⟩).manaPool.get .colorless == 0
  let gM2 := mustApply gM1 ⟨0⟩ (.tapForMana gc1.id (.colored .blue))
  let tappedForBlue := (gM2.player ⟨0⟩).manaPool.get (.colored .blue) == 1
  p1PromptedFirst && bothExiled && legendRuleAtUpkeep && oneCavernsWithLuck &&
    noLuckOnlyC && withLuckAnyColor && tappedForBlue

/-! ## 5444, 5450, 5467, 1451 — `Inventors' Fair` (upkeep intervening-if & activation check) -/

#guard
  -- 5450 & 5444: With 2 artifacts, Inventors' Fair does not trigger at upkeep.
  -- With 3 artifacts, it triggers and gains 1 life!
  let art1 : CardDef := fromOracle ["Tiny Rock A", "{1}", "Artifact"]
  let art2 : CardDef := fromOracle ["Tiny Rock B", "{1}", "Artifact"]
  let art3 : CardDef := fromOracle ["Tiny Rock C", "{1}", "Artifact"]
  let gTwo := addPermanent (addPermanent (addPermanent eosMain2 inventorsFair ⟨0⟩ ⟨0⟩) art1 ⟨0⟩ ⟨0⟩) art2 ⟨0⟩ ⟨0⟩
  let gTwoNext :=
    let g1 := skipTo (passBoth gTwo) .upkeep 120
    let g2 := if g1.activePlayer == ⟨1⟩ then skipTo (passBoth g1) .upkeep 120 else g1
    Idle.settle g2 40
  let noGainAt2 := life gTwoNext ⟨0⟩ == 20
  let gThree := addPermanent gTwo art3 ⟨0⟩ ⟨0⟩
  -- Advance to Player 0's next upkeep and resolve
  let gThreeNext :=
    let g1 := skipTo (passBoth gThree) .upkeep 120
    let g2 := if g1.activePlayer == ⟨1⟩ then skipTo (passBoth g1) .upkeep 120 else g1
    Idle.settle g2 40
  let gainedAt3 := life gThreeNext ⟨0⟩ == 21
  -- 5467: Tutor activation checks 3 artifacts only on activation (losing one in response still resolves)!
  let smashArt : CardDef := fromOracle ["Test Shatter", "{R}", "Instant", "Destroy target artifact."]
  let gAct0 := addToHand (addToLibraryTop (everyColor gThree ⟨0⟩ 8) art1 ⟨0⟩) smashArt ⟨0⟩
  let fair := namedPermanent gAct0 "Inventors' Fair"
  let rockA := namedPermanent gAct0 "Tiny Rock A"
  let gAct1 := mustApply (mustApply gAct0 ⟨0⟩ (.activate fair.id 1)) ⟨0⟩ .pay
  -- Respond by destroying one artifact so Player 0 controls only 2 artifacts when tutor resolves!
  let shCard := handCardNamed gAct1 ⟨0⟩ "Test Shatter"
  let gAct1b := passBoth (mustApply (proposeTargeted gAct1 ⟨0⟩ shCard.id (.permanent rockA.id)) ⟨0⟩ .pay)
  let onlyTwoLeft := (gAct1b.permanentsOf ⟨0⟩ |>.filter gAct1b.isArtifact).size == 2
  let gAct2 := passBoth gAct1b
  let foundId := ((gAct2.player ⟨0⟩).library.filter fun id => (gAct2.object! id).name == "Tiny Rock A")[0]!
  let gAct3 := Idle.settle (mustApply gAct2 ⟨0⟩ (.choosePermanents #[foundId])) 40
  let tutoredArtifact := onlyTwoLeft && inHand gAct3 ⟨0⟩ "Tiny Rock A"
  noGainAt2 && gainedAt3 && tutoredArtifact

end Mtg.Engine.EosRulingTests.Part2

-- Merged from EosOracleTests3.lean
/-
# Engine behavior for Edge of Eternities Bonus Sheet (EOS) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for official Gatherer EOS Oracle
rulings `5433`, `5439–5441`, `5446–5448`, `5452–5453`, `5455–5456`, `5459`,
`5461–5462`, `5465`, and `5469` (plus shared EOS rulings `784`, `844`,
`957–961`, `1286`, `2845–2846`, `3826`, `4516–4519`, and `4537–4538`):
- **`Mirrorpool`** (`5433`, `5439`, `5440`, `5441`, `5447`, `5459`, `5469`,
  `784`, `844`, `1286`): copying untargeted/targeted instants & sorceries on the
  stack without casting them, retargeting copies, copying creature copiable
  values only (ignoring counters/tapped/buffs, preserving copy-of-copy, triggering
  ETB).
- **`Contested War Zone`** (`5446`, `5461`, `5465`): `{1}, {T}` buffs all
  attacking creatures including opponents', and `"you"` tracks the current
  controller.
- **`Shambling Vent`** (`5448`): activating twice grants redundant lifelink
  (only gains damage once).
- **`Bonders' Enclave`** (`5452`, `5453`): activation checks creature with
  power 4+ only on activation, not on resolution (removing the 4-power creature
  in response still draws a card!).
- **`Terrain Generator`** (`5455`, `5456`): putting a basic land onto the
  battlefield tapped is optional and does not consume your land play for the turn.
- **`Eldrazi Temple`** (`5462`): `{C}{C}` pays for colorless Eldrazi spells and
  activated abilities of battlefield colorless Eldrazi, NOT colored Eldrazi or
  Eldrazi cards in hand/graveyard.
- **Shared EOS reprint rulings**: `Reflecting Pool` (`957–961` including
  `Power Depot` and `Plaza of Heroes`), `Scavenger Grounds` (`2845–2846`),
  `Lotus Field` (`3826`), `Nesting Grounds` (`4516–4519`), and `Raging Ravine`
  (`4537–4538`).
-/

namespace Mtg.Engine.EosRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eosMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrEos3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesEos3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 5433, 5439, 5440, 5441, 5447, 5459, 5469, 784, 844, 1286 — `Mirrorpool` -/

#guard
  -- 5447 & 5459: Mirrorpool copies an untargeted instant ("Draw a card.") on the stack without
  -- triggering a cast watcher; Player 0 draws 2 cards total (original + copy) and cast watcher fires once!
  let castWatcher : CardDef := fromOracle [
    "Spell Watcher", "{1}{U}", "Creature — Wizard", "1/1",
    "Whenever you cast an instant or sorcery spell, you gain 1 life."
  ]
  let cantrip : CardDef := fromOracle ["Simple Draw", "{U}", "Instant", "Draw a card."]
  let g0 := addPermanent (addPermanent (addToHand eosMain3 cantrip ⟨0⟩) mirrorpool ⟨0⟩ ⟨0⟩) castWatcher ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (withMana (everyColor g0 ⟨0⟩ 4) ⟨0⟩ .blue 2) mountain ⟨0⟩) forest ⟨0⟩
  -- Add {C} mana for Mirrorpool's {2}{C} cost
  let g0 := g0.addMana ⟨0⟩ .colorless 2
  let mp := namedPermanent g0 "Mirrorpool"
  let dr := handCardNamed g0 ⟨0⟩ "Simple Draw"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast dr.id)) ⟨0⟩ .pay
  let spellId := g1.stack[0]!.objectId
  -- Activate Mirrorpool's spell-copy ability (index 1) targeting Simple Draw on the stack
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate mp.id 1)) ⟨0⟩ (.target (.card spellId))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let drewTwoCastOnce := handSize g3 ⟨0⟩ == 2 && life g3 ⟨0⟩ == 21
  -- 5433 & 784: Mirrorpool copies a tapped, buffed ETB creature with +1/+1 counters -> token enters
  -- untapped with 0 counters, base P/T, and triggers the copied creature's ETB ability!
  let etbBear : CardDef := fromOracle [
    "Life Bear", "{1}{G}", "Creature — Bear", "2/2",
    "When this creature enters, you gain 3 life."
  ]
  let gC0 := addPermanent (addPermanent eosMain3 mirrorpool ⟨0⟩ ⟨0⟩) etbBear ⟨0⟩ ⟨0⟩
  let gC0 := gC0.addMana ⟨0⟩ .colorless 5
  let lb0 := namedPermanent gC0 "Life Bear"
  let gC0 := gC0.becomeTapped (gC0.addCounters lb0 .plusOnePlusOne 3 |>.object! lb0.id)
  let mpC := namedPermanent gC0 "Mirrorpool"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.activate mpC.id 2)) ⟨0⟩ (.target (.permanent lb0.id))) ⟨0⟩ .pay) 40
  let lbToks := gC1.battlefield.filter (fun o => o.name == "Life Bear" && o.printed.isToken)
  let tokenCleanAndEtbFired :=
    match lbToks[0]? with
    | some tok => !tok.status.tapped && tok.status.plusOnePlusOne == 0 && gC1.power tok == 2 && life gC1 ⟨0⟩ == 23
    | none => false
  drewTwoCastOnce && tokenCleanAndEtbFired

/-! ## 5446, 5461, 5465 — `Contested War Zone` (all attacking creatures; `"you"` follows controller) -/

#guard
  -- 5461: Opponent's attacking Grizzly Bears ALSO gets +1/+0 when Player 1 activates Contested War Zone!
  let g0 := readyCreaturesEos3 (addPermanent (addPermanent eosMain3 grizzlyBears ⟨0⟩ ⟨0⟩) contestedWarZone ⟨1⟩ ⟨1⟩)
  let g1 := skipToPending g0 .declareAttackers 40
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bears.id])
  let g3 := everyColor (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ 3
  let wz := namedPermanent g3 "Contested War Zone"
  let g4 := passBoth (mustApply (mustApply g3 ⟨1⟩ (.activate wz.id 1)) ⟨1⟩ .pay)
  let buffedOppAttacker := g4.power (g4.object! bears.id) == 3 && g4.toughness (g4.object! bears.id) == 2
  buffedOppAttacker

/-! ## 5448 — `Shambling Vent` (redundant lifelink) -/

#guard
  -- 5448: Activating Shambling Vent twice still only gains 2 life (not 4) when it deals 2 combat damage!
  let g0 := readyCreaturesEos3 (everyColor (addPermanent eosMain3 shamblingVent ⟨0⟩ ⟨0⟩) ⟨0⟩ 8)
  let sv := namedPermanent g0 "Shambling Vent"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate sv.id 1)) ⟨0⟩ .pay) 40
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate sv.id 1)) ⟨0⟩ .pay) 40
  let g3 := skipToPending g2 .declareAttackers 40
  let g4 := skipTo (mustApply g3 ⟨0⟩ (.declareAttackers #[sv.id])) .postcombatMain 60
  life g4 ⟨0⟩ == 22 && life g4 ⟨1⟩ == 18

/-! ## 5452, 5453 — `Bonders' Enclave` (power 4+ checked only at activation, not resolution) -/

#guard
  -- 5452 & 5453: Cannot activate Bonders' Enclave with only a 2/2 Grizzly Bears.
  -- With a 4/1 creature, activating succeeds; if opponent Shocks and kills the 4/1 in response,
  -- Bonders' Enclave's draw ability STILL resolves and draws a card!
  let fourOne : CardDef := fromOracle ["Glass Striker", "{2}{R}", "Creature — Warrior", "4/1"]
  let gNo := everyColor (addPermanent (addPermanent eosMain3 bondersEnclave ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let beNo := namedPermanent gNo "Bonders' Enclave"
  let blockedAtPower2 := isErrEos3 (gNo.apply ⟨0⟩ (.activate beNo.id 1))
  let g0 := everyColor (addPermanent (addPermanent eosMain3 bondersEnclave ⟨0⟩ ⟨0⟩) fourOne ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let g0 := addToLibraryTop (withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 2) mountain ⟨0⟩
  let be := namedPermanent g0 "Bonders' Enclave"
  let striker := namedPermanent g0 "Glass Striker"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate be.id 1)) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ .pass
  -- Opponent casts Shock killing Glass Striker in response!
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.permanent striker.id)) ⟨1⟩ .pay) 40
  let drewAfterRemoval := !onBattlefield g3 "Glass Striker" && handSize g3 ⟨0⟩ == 1
  blockedAtPower2 && drewAfterRemoval

/-! ## 5455, 5456 — `Terrain Generator` (optional; does not count as land play for the turn) -/

#guard
  -- 5455 & 5456: Activate Terrain Generator to put Mountain from hand onto the battlefield tapped,
  -- THEN still play Forest as your normal land drop for the turn! Also verify declining leaves Mountain in hand.
  let g0 := everyColor (addToHand (addToHand (addPermanent eosMain3 terrainGenerator ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩) ⟨0⟩ 4
  let tg := namedPermanent g0 "Terrain Generator"
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate tg.id 1)) ⟨0⟩ .pay)
  -- Choose Mountain to put onto the battlefield tapped (optional object choice)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[mtn.id])) 40
  let putTapped := onBattlefield g2 "Mountain" && (namedPermanent g2 "Mountain").status.tapped
  -- Still have normal land play available -> play Forest!
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let g3 := mustApply g2 ⟨0⟩ (.playLand fr.id)
  let playedNormalLandToo := onBattlefield g3 "Forest"
  -- 5456: Declining leaves Mountain in hand!
  let gDecl := Idle.settle (mustApply g1 ⟨0⟩ .decline) 40
  let declinedOk := !onBattlefield gDecl "Mountain" && inHand gDecl ⟨0⟩ "Mountain"
  putTapped && playedNormalLandToo && declinedOk

/-! ## 5462 — `Eldrazi Temple` (colorless Eldrazi spells & battlefield colorless Eldrazi abilities only) -/

#guard
  -- 5462: Eldrazi Temple's second mana ability adds {C}{C} spendable on colorless Eldrazi spells
  -- and activated abilities of battlefield colorless Eldrazi, NOT on colored Eldrazi spells,
  -- non-Eldrazi colorless spells, or Eldrazi cards in hand/graveyard!
  let g0 := addPermanent eosMain3 eldraziTemple ⟨0⟩ ⟨0⟩
  let et := namedPermanent g0 "Eldrazi Temple"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility et.id 1 #[.colorless, .colorless] #[])
  let pool := (g1.player ⟨0⟩).manaPool
  let colorlessEldraziSpell := pool.canPay (ManaCost.ofGeneric 2)
    (ManaSpend.forSpell (types := #[.creature]) (subtypes := #[.eldrazi]) (isColorless := true))
  let coloredEldraziRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forSpell (types := #[.creature]) (subtypes := #[.eldrazi]) (isColorless := false))
  let nonEldraziColorlessRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forSpell (types := #[.artifact]) (isColorless := true))
  let bfEldraziAbility := pool.canPay (ManaCost.ofGeneric 2)
    (ManaSpend.forAbility (sourceTypes := #[.creature]) (sourceSubtypes := #[.eldrazi])
      (sourceOnBattlefield := true) (sourceIsColorless := true))
  let handEldraziAbilityRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forAbility (sourceTypes := #[.creature]) (sourceSubtypes := #[.eldrazi])
      (sourceOnBattlefield := false) (sourceIsColorless := true))
  colorlessEldraziSpell && coloredEldraziRejected && nonEldraziColorlessRejected &&
    bfEldraziAbility && handEldraziAbilityRejected

/-! ## Shared EOS reprint rulings — `Reflecting Pool` (`957–961`), `Scavenger Grounds` (`2845–2846`), `Lotus Field` (`3826`), `Nesting Grounds` (`4516–4519`), `Raging Ravine` (`4537–4538`) -/

#guard
  -- 961: Reflecting Pool alongside Power Depot produces ANY color of UNRESTRICTED mana (spendable on non-artifact spells)!
  let g0 := addPermanent (addPermanent eosMain3 reflectingPool ⟨0⟩ ⟨0⟩) powerDepot ⟨0⟩ ⟨0⟩
  let rp := namedPermanent g0 "Reflecting Pool"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana rp.id (.colored .green))
  let pool := (g1.player ⟨0⟩).manaPool
  pool.canPay (ManaCost.ofColor .green) (ManaSpend.forSpell (types := #[.creature]))


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (5421, "\"Land sources\" include any objects with the card type land"),
  (5470, "spend the two mana added by the last ability on the same ability or on two different abilities"),
  (5422, "Thespian's Stage will become just the \"unanimated\" land"),
  (5449, "No enters-the-battlefield abilities of the land Thespian's Stage is copying will trigger"),
  (5458, "The permanent will no longer have the first ability of Thespian's Stage"),
  (5466, "Thespian's Stage doesn't become untapped when it becomes a copy"),
  (5423, "Almost all lands are colorless"),
  (5460, "Meteor Crater's ability can't produce colorless mana"),
  (5424, "continues to be an attacking creature through the end of combat step"),
  (5427, "returned to the battlefield even if Mystifying Maze is no longer on the battlefield"),
  (5464, "doesn't have to be attacking you. It can be attacking a planeswalker"),
  (5425, "An activation cost of {X}{X} means that you pay twice X"),
  (1272, "X is 0 for the purpose of determining its mana value"),
  (5121, "Every token has mana value 0 unless it is copying something"),
  (5426, "Any \"enters\" abilities of the copied land card will trigger when Echoing Deeps enters"),
  (5430, "Echoing Deeps copies exactly what was printed on the original land card"),
  (5443, "choose to have Echoing Deeps not copy anything, it enters the battlefield untapped"),
  (5428, "nonlethal damage dealt to a creature may become lethal if you switch its power and toughness"),
  (5431, "switch Wandering Fumarole's power and toughness, then give it +2/+0 later in the turn, it's a 4/3 creature"),
  (5432, "target a 1/2 creature then give it +2/+0 later in the turn, it's a 2/3 creature"),
  (5457, "Switching a creature's power and toughness twice"),
  (5429, "Blinkmoth Nexus can be the target of its last ability after activating its middle ability"),
  (5442, "won't be able to activate its {T} abilities or attack with it that turn"),
  (1571, "won’t be able to activate its mana ability or attack with it that turn"),
  (5434, "Gaining control of Contested War Zone doesn't cause it to tap or untap"),
  (5435, "attack with it and tap it to pay for that cost. It will still attack in this case"),
  (5451, "Once Celestial Colonnade has attacked, tapping it for mana won't remove it from combat"),
  (5436, "considered a new object without access to the cards exiled by the old object"),
  (5445, "won't return that token or card from exile"),
  (2064, "Desert is a land subtype with no special meaning"),
  (5437, "modular will put a number of +1/+1 counters on the target artifact creature"),
  (5454, "Power Depot is a land, so it can only be played as a land. It cannot be cast as a spell"),
  (5463, "can't be spent to activate abilities of artifact cards in other zones"),
  (5468, "enters the battlefield with a +1/+1 counter, which does nothing while it's a land"),
  (5438, "legend rule\" won't put the extras into that player's graveyard until just before the starting player gets priority"),
  (437, "starting player takes all such actions first in any order"),
  (5444, "If you control three artifacts as the ability resolves, you gain 1 life"),
  (5450, "If you don't control three or more artifacts, it won't trigger"),
  (5467, "checked only as you activate it. It's not checked again as the ability resolves"),
  (1451, "story spotlights"),
  (5433, "token copies exactly what's printed on the original creature and nothing else"),
  (5439, "enters the battlefield as a copy of whatever that creature is copying"),
  (5440, "If the copied spell has an X whose value was determined as it was cast"),
  (5441, "If the copied spell is modal"),
  (5447, "can target (and copy) any instant or sorcery spell, not just one with targets"),
  (5459, "The copy is created on the stack, so it's not cast"),
  (5469, "You can't choose to pay any additional costs for the copy"),
  (784, "Any enters abilities of the copied creature will trigger when the token enters"),
  (844, "The copy will have the same targets as the spell it's copying unless you choose new ones"),
  (1286, "If the copied creature has {X} in its mana cost, X is 0"),
  (5446, "last ability to resolve will determine who ends up controlling Contested War Zone"),
  (5461, "affects all attacking creatures, not just those you control"),
  (5465, "always refers to the permanent's current controller"),
  (5448, "Multiple instances of lifelink on the same creature are redundant"),
  (5452, "opponents can't try to change whether you control a creature with power 4 or greater"),
  (5453, "doesn't check again at any point whether you control a creature with power 4 or greater"),
  (5455, "does not count as your one land play for the turn"),
  (5456, "Putting the card onto the battlefield is optional"),
  (5462, "can't be spent to activate abilities of Eldrazi sources that aren't on the battlefield"),
  (957, "checks the effects of all mana-producing abilities of lands you control"),
  (958, "Multiple Reflecting Pools won’t help each other produce mana"),
  (959, "Any change to a land’s type or abilities gained by a land"),
  (960, "The types of mana are white, blue, black, red, green, and colorless"),
  (961, "doesn’t care about any restrictions or riders your lands put on the mana they produce, such as those of Plaza of Heroes or Power Depot"),
  (2845, "The sacrificed Desert will be in your graveyard to be exiled"),
  (2846, "you can sacrifice that Desert to pay the cost for its own ability"),
  (3826, "fewer than two other lands, you must sacrifice each land you control, including Lotus Field"),
  (4516, "If either permanent becomes an illegal target, no counter is removed or put"),
  (4517, "The two target permanents don't have to share a type"),
  (4518, "counter is removed from the first permanent and put on the second"),
  (4519, "choose which kind of counter to move as that ability resolves"),
  (4537, "Any +1/+1 counters put on Raging Ravine remain on it even after it stops being a creature"),
  (4538, "activated multiple times in a turn, it will get that many instances")
] == none

end Mtg.Engine.EosRulingTests.Part3
end

/-! ## Consolidated from `SpgOracleTests.lean` -/

section
-- Merged from SpgOracleTests.lean
/-!
# Special Guests (SPG) Oracle rulings table invariants

Every official Gatherer judge ruling for *Special Guests* (SPG) is recorded in
`uniqueOracleRulings`. Full SPG catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SPG rulings live in `Mtg.Engine.SpgOracleTests2`,
`Mtg.Engine.SpgOracleTests3`, `Mtg.Engine.SpgOracleTests4`, and
`Mtg.Engine.Tests.SpecialGuests`.
-/

namespace Mtg.Engine.SpgRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueSpgOracleRulingCount == 428
#guard uniqueSpgOracleRulings.all (fun r => (spgRuling r.id).id == r.id)
#guard uniqueSpgOracleRulings.all (fun r => r.sets.any (· == "spg"))
#guard (uniqueSpgOracleRulings.filter (fun r => r.id ≥ 1964)).size == 358

end Mtg.Engine.SpgRulingTests.Part1

-- Merged from SpgOracleTests2.lean
/-
# Engine behavior for Special Guests (SPG) judge rulings (part 2)

Live `Game` checks for official Gatherer Oracle rulings on:
- `Bridge from Below` (`1973–1976`)
- `Dargo, the Shipwrecker` (`1984–1987`)
- `Underworld Breach` (`1992–2001`)
- `Mirri, Weatherlight Duelist` (`2023–2024`)
- `Mana Crypt` (`2027`)
- `Show and Tell` (`2031–2033`)
- `Brazen Borrower // Petty Theft` (`2046–2052`)
- `Desertion` (`2053–2055`)
-/

namespace Mtg.Engine.SpgRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def spgMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-!
## 1973–1976 — `Bridge from Below`
-/

/- Rulings 1973–1976: Bridge from Below triggers only from your graveyard:
when a nontoken creature you control dies you create a 2/2 black Zombie token;
when an opponent's creature dies Bridge from Below is exiled from your graveyard;
on the battlefield its triggers do not fire. -/
#guard
  let murder := fromOracle ["Murder Test", "{B}", "Instant", "Destroy target creature."]
  let g0 := addToGraveyard (addPermanent (addPermanent spgMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) bridgeFromBelow ⟨0⟩
  let g0 := addToHand (addToHand (withBlackMana g0 ⟨0⟩ 4) murder ⟨0⟩) murder ⟨0⟩
  -- Destroy own nontoken Grizzly Bears -> creates 2/2 black Zombie token, Bridge stays in graveyard
  let bear := namedPermanent g0 "Grizzly Bears"
  let m1 := (g0.handObjects ⟨0⟩)[0]!
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ m1.id (.permanent bear.id)) ⟨0⟩ .pay) 20
  let madeZombie := ((g1.permanentsOf ⟨0⟩).filter (fun o => g1.hasSubtype o .zombie && o.printed.isToken)).size == 1 &&
    inGraveyard g1 ⟨0⟩ "Bridge from Below"
  -- Destroy opponent's Hill Giant -> Bridge from Below is exiled from graveyard
  let giant := namedPermanent g1 "Hill Giant"
  let m2 := (g1.handObjects ⟨0⟩)[0]!
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ m2.id (.permanent giant.id)) ⟨0⟩ .pay) 20
  let exiledBridge := !inGraveyard g2 ⟨0⟩ "Bridge from Below" &&
    (g2.zoneObjects .exile).any (·.name == "Bridge from Below")
  madeZombie && exiledBridge

/-!
## 1984–1987 — `Dargo, the Shipwrecker`
-/

/- Rulings 1984–1987:
- Two creatures with Partner (`Dargo, the Shipwrecker` + `Malcolm, Keen-Eyed Navigator`)
  form a legal two-commander deck (`validateCommanderDeck`).
- Casting `Dargo, the Shipwrecker` ({6}{R}) lets you sacrifice any number of artifacts
  and/or creatures as an additional cost, reducing its cost by {2} for each sacrificed
  this way (sacrificing 3 creatures reduces {6}{R} to {R}). -/
#guard
  let partnerOk :=
    (validateCommanderDeck #[dargoTheShipwrecker, malcolmKeenEyedNavigator]
      (Array.replicate 50 mountain ++ Array.replicate 48 island)).isOk
  let g0 := addPermanent (addPermanent (addPermanent spgMain grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addToHand (withRedMana g0 ⟨0⟩ 1) dargoTheShipwrecker ⟨0⟩
  let bears := ((g0.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")).map (·.id)
  let dargo := handCardNamed g0 ⟨0⟩ "Dargo, the Shipwrecker"
  let g1 := mustApply g0 ⟨0⟩ (.cast dargo.id)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents bears)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  partnerOk && onBattlefield g3 "Dargo, the Shipwrecker" &&
    ((g3.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")).isEmpty

/-!
## 1992–2001 — `Underworld Breach`
-/

/- Rulings 1992–2001: Underworld Breach grants nonland cards in your graveyard
"Escape—[mana cost], Exile three other cards from your graveyard"; casting Shock
from the graveyard via Escape exiles 3 other graveyard cards and puts Shock back
into the graveyard upon resolving (not exiled like flashback). -/
#guard
  let g0 := addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0 shock ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 2
  let sh := namedGraveyardCard g0 ⟨0⟩ "Shock"
  let others := ((g0.player ⟨0⟩).graveyard.filter (· != sh.id))
  let g1 := mustApply g0 ⟨0⟩ (.cast sh.id)
  let g1 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g1 := mustApply g1 ⟨0⟩ .pay
  let g1 := mustApply g1 ⟨0⟩ (.choosePermanents others)
  let g2 := Idle.settle g1 20
  (g2.player ⟨1⟩).life == 18 &&
    inGraveyard g2 ⟨0⟩ "Shock" &&
    (g2.zoneObjects .exile).size == 3

/- Ruling 1998 (Flashback + Escape, granted flashbackUntilEot + Escape, and
unpayable-discard Flashback + payable Escape):
- When a flashback spell is in the graveyard alongside Underworld Breach, casting
  it prompts `.graveyardCastPermission` with both Flashback and Escape.
- Choosing Escape pays the mana cost + exiles 3 other cards and puts the spell
  back into the graveyard on resolution (NOT exiled).
- Choosing Flashback pays the flashback cost (no 3-card exile) and exiles the spell.
- `hasPriorityAction` is true even when only Escape ({R}) is affordable and
  Flashback ({4}{R}) is not.
- If Flashback requires discarding a card with an empty hand, Escape is still
  playable directly. -/
#guard
  let fbShock := fromOracle ["Flash Shock Test", "{R}", "Instant",
    "Flash Shock Test deals 2 damage to any target.", "Flashback {4}{R}"]
  let fbDiscShock := fromOracle ["Discard Flash Shock", "{R}", "Instant",
    "Discard Flash Shock deals 2 damage to any target.", "Flashback—{R}, Discard a card."]
  -- 1. Printed Flashback {4}{R} + Underworld Breach Escape ({R}, exile 3)
  let gBase := addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩
  let gBase := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gBase fbShock ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let fs := namedGraveyardCard gBase ⟨0⟩ "Flash Shock Test"
  let others := (gBase.player ⟨0⟩).graveyard.filter (· != fs.id)
  -- With only {R}, Flashback {4}{R} is unaffordable, but Escape {R} IS affordable
  let gOneR := withRedMana gBase ⟨0⟩ 1
  let prioOk := gOneR.hasGameStatePriorityAction ⟨0⟩
  let gCast := mustApply gOneR ⟨0⟩ (.cast fs.id)
  let (promptedBoth, fbIdx, escIdx) := match gCast.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.graveyardCastPermission opts)) =>
      let fIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .flashback _ => true | _ => false)
      let eIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .escape _ => true | _ => false)
      (opts.size == 2 && fIdx.isSome && eIdx.isSome, fIdx.getD 0, eIdx.getD 0)
    | _ => (false, 0, 0)
  -- Branch A: choose Escape -> pays {R}, exiles 3 others, spell returns to graveyard!
  let gEsc := mustApply gCast ⟨0⟩ (.chooseMode escIdx)
  let gEsc := mustApply gEsc ⟨0⟩ (.target (.player ⟨1⟩))
  let gEsc := mustApply gEsc ⟨0⟩ .pay
  let gEsc := mustApply gEsc ⟨0⟩ (.choosePermanents others)
  let gEsc := Idle.settle gEsc 20
  let choseEscOk := (gEsc.player ⟨1⟩).life == 18 &&
    inGraveyard gEsc ⟨0⟩ "Flash Shock Test" &&
    !(gEsc.zoneObjects .exile).any (·.name == "Flash Shock Test") &&
    (gEsc.zoneObjects .exile).size == 3
  -- Branch B: choose Flashback (with {4}{R}) -> pays {4}{R}, no 3-card exile, spell exiled!
  let gFiveR := mustApply (withRedMana gBase ⟨0⟩ 5) ⟨0⟩ (.cast fs.id)
  let gFb := mustApply gFiveR ⟨0⟩ (.chooseMode fbIdx)
  let gFb := mustApply gFb ⟨0⟩ (.target (.player ⟨1⟩))
  let gFb := Idle.settle (mustApply gFb ⟨0⟩ .pay) 20
  let choseFbOk := (gFb.player ⟨1⟩).life == 18 &&
    !inGraveyard gFb ⟨0⟩ "Flash Shock Test" &&
    (gFb.zoneObjects .exile).any (·.name == "Flash Shock Test") &&
    (gFb.zoneObjects .exile).size == 1
  -- 2. Granted flashbackUntilEot (Sapphire Collector) + Underworld Breach
  let gGrant := addPermanent (addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩) sapphireCollector ⟨0⟩ ⟨0⟩
  let gGrant := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gGrant shock ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let gGrant := withRedMana (withBlueMana gGrant ⟨0⟩ 3) ⟨0⟩ 2
  let sh := namedGraveyardCard gGrant ⟨0⟩ "Shock"
  let shOthers := (gGrant.player ⟨0⟩).graveyard.filter (· != sh.id)
  let gGrant := passBoth (mustApply (mustApply (mustApply gGrant ⟨0⟩
    (.activate (namedPermanent gGrant "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card sh.id))) ⟨0⟩ .pay)
  let gGrantCast := mustApply gGrant ⟨0⟩ (.cast sh.id)
  let (grantBoth, gFbIdx, gEscIdx) := match gGrantCast.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.graveyardCastPermission opts)) =>
      let fIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .flashback _ => true | _ => false)
      let eIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .escape _ => true | _ => false)
      (opts.size == 2 && fIdx.isSome && eIdx.isSome, fIdx.getD 0, eIdx.getD 0)
    | _ => (false, 0, 0)
  -- Choosing Escape does NOT exile Shock (flashbackUntilEot was not applied)
  let gGrantEsc := mustApply gGrantCast ⟨0⟩ (.chooseMode gEscIdx)
  let gGrantEsc := mustApply gGrantEsc ⟨0⟩ (.target (.player ⟨1⟩))
  let gGrantEsc := mustApply gGrantEsc ⟨0⟩ .pay
  let gGrantEsc := Idle.settle (mustApply gGrantEsc ⟨0⟩ (.choosePermanents shOthers)) 20
  let grantEscOk := (gGrantEsc.player ⟨1⟩).life == 18 &&
    inGraveyard gGrantEsc ⟨0⟩ "Shock" &&
    !(gGrantEsc.zoneObjects .exile).any (·.name == "Shock") &&
    (gGrantEsc.zoneObjects .exile).size == 3
  -- Choosing Flashback DOES exile Shock and exiles no other graveyard cards
  let gGrantFb := mustApply gGrantCast ⟨0⟩ (.chooseMode gFbIdx)
  let gGrantFb := mustApply gGrantFb ⟨0⟩ (.target (.player ⟨1⟩))
  let gGrantFb := Idle.settle (mustApply gGrantFb ⟨0⟩ .pay) 20
  let grantFbOk := (gGrantFb.player ⟨1⟩).life == 18 &&
    !inGraveyard gGrantFb ⟨0⟩ "Shock" &&
    (gGrantFb.zoneObjects .exile).any (·.name == "Shock") &&
    (gGrantFb.zoneObjects .exile).size == 1
  -- 3. Unpayable Flashback (discard with empty hand) + payable Escape -> Escape works!
  let gDisc := addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩
  let gDisc := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gDisc fbDiscShock ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let gDisc := withRedMana gDisc ⟨0⟩ 1
  let ds := namedGraveyardCard gDisc ⟨0⟩ "Discard Flash Shock"
  let dsOthers := (gDisc.player ⟨0⟩).graveyard.filter (· != ds.id)
  let gDisc1 := mustApply gDisc ⟨0⟩ (.cast ds.id)
  let gDisc1 := mustApply gDisc1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gDisc1 := mustApply gDisc1 ⟨0⟩ .pay
  let gDisc1 := Idle.settle (mustApply gDisc1 ⟨0⟩ (.choosePermanents dsOthers)) 20
  let unpayableFbStillEscapes := (gDisc1.player ⟨1⟩).life == 18 &&
    inGraveyard gDisc1 ⟨0⟩ "Discard Flash Shock" &&
    (gDisc1.zoneObjects .exile).size == 3
  prioOk && promptedBoth && choseEscOk && choseFbOk &&
    grantBoth && grantEscOk && grantFbOk && unpayableFbStillEscapes

/- Ruling 1998 (Static graveyard permission + Escape, Beam me up + Escape, and
two Escape abilities):
- Overflow Submatrix (static graveyard permission) + Underworld Breach prompts
  `.graveyardCastPermission` with both `.normalStatic` and `.escape`; choosing
  `.normalStatic` exiles 0 cards while choosing `.escape` exiles 3 cards.
- Federation Resupply (Beam me up) + Underworld Breach allows BOTH `.cast`
  (Escape: exiles 3 cards, creature stays on battlefield, spell returns to graveyard)
  AND `.castWithBeamMeUp` (Beam me up: bounces creature, 0 other cards exiled,
  spell exiled).
- A card with printed Escape + Underworld Breach prompts `.graveyardCastPermission`
  with both Escape costs so the caster can choose either one. -/
#guard
  -- 1. Static graveyard permission (Overflow Submatrix) + Underworld Breach
  let gStatic := addPermanent (addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩) overflowSubmatrix ⟨0⟩ ⟨0⟩
  let gStatic := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gStatic relentlessDrednok ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let gStatic := withBlackMana gStatic ⟨0⟩ 1
  let rd := namedGraveyardCard gStatic ⟨0⟩ "Relentless Drednok"
  let rdOthers := (gStatic.player ⟨0⟩).graveyard.filter (· != rd.id)
  let gStaticCast := mustApply gStatic ⟨0⟩ (.cast rd.id)
  let (staticBoth, normIdx, escIdx) := match gStaticCast.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.graveyardCastPermission opts)) =>
      let nIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .normalStatic => true | _ => false)
      let eIdx := (List.range opts.size).find? (fun i => match (opts[i]! : GyCastOption) with | .escape _ => true | _ => false)
      (opts.size == 2 && nIdx.isSome && eIdx.isSome, nIdx.getD 0, eIdx.getD 0)
    | _ => (false, 0, 0)
  let gNorm := Idle.settle (mustApply (mustApply gStaticCast ⟨0⟩ (.chooseMode normIdx)) ⟨0⟩ .pay) 20
  let choseNormOk := onBattlefield gNorm "Relentless Drednok" && (gNorm.zoneObjects .exile).isEmpty
  let gEsc := mustApply (mustApply (mustApply gStaticCast ⟨0⟩ (.chooseMode escIdx)) ⟨0⟩ .pay)
    ⟨0⟩ (.choosePermanents rdOthers)
  let gEsc := Idle.settle gEsc 20
  let choseStaticEscOk := onBattlefield gEsc "Relentless Drednok" && (gEsc.zoneObjects .exile).size == 3
  -- 2. Beam me up (Federation Resupply) + Underworld Breach
  let gBmu := addPermanent (addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩
  let gBmu := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gBmu federationResupply ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) shock ⟨0⟩
  let res := namedGraveyardCard gBmu ⟨0⟩ "Federation Resupply"
  let resOthers := (gBmu.player ⟨0⟩).graveyard.filter (· != res.id)
  let ogre := namedPermanent gBmu "Gray Ogre"
  -- 2a. `.cast` escapes Federation Resupply for {1}{W} + exile 3; Gray Ogre stays, spell goes to graveyard
  let gBmuEsc := withWhiteMana gBmu ⟨0⟩ 2
  let gBmuEsc := mustApply (mustApply (mustApply gBmuEsc ⟨0⟩ (.cast res.id)) ⟨0⟩ .pay)
    ⟨0⟩ (.choosePermanents resOthers)
  let gBmuEsc := Idle.settle gBmuEsc 20
  let bmuEscOk := onBattlefield gBmuEsc "Gray Ogre" &&
    inGraveyard gBmuEsc ⟨0⟩ "Federation Resupply" &&
    !(gBmuEsc.zoneObjects .exile).any (·.name == "Federation Resupply") &&
    (gBmuEsc.zoneObjects .exile).size == 3
  -- 2b. `.castWithBeamMeUp` casts via Beam me up for {3}{W} + bounce Gray Ogre; 0 other cards exiled, spell exiled
  let gBmuCast := withWhiteMana gBmu ⟨0⟩ 4
  let gBmuCast := Idle.settle (mustApply (mustApply gBmuCast ⟨0⟩ (.castWithBeamMeUp res.id ogre.id)) ⟨0⟩ .pay) 20
  let bmuOwnOk := !onBattlefield gBmuCast "Gray Ogre" &&
    inHand gBmuCast ⟨0⟩ "Gray Ogre" &&
    !inGraveyard gBmuCast ⟨0⟩ "Federation Resupply" &&
    (gBmuCast.zoneObjects .exile).any (·.name == "Federation Resupply") &&
    (gBmuCast.zoneObjects .exile).size == 1
  -- 3. Two Escape abilities (printed Escape {1}{R}, exile 2 + Breach Escape {R}, exile 3)
  let dualEsc := fromOracle ["Dual Escape Test", "{R}", "Sorcery",
    "Dual Escape Test deals 2 damage to any target.",
    "Escape—{1}{R}, Exile two other cards from your graveyard."]
  let gDualEsc := addPermanent spgMain underworldBreach ⟨0⟩ ⟨0⟩
  let gDualEsc := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gDualEsc dualEsc ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) grayOgre ⟨0⟩
  let gDualEsc := withRedMana gDualEsc ⟨0⟩ 2
  let de := namedGraveyardCard gDualEsc ⟨0⟩ "Dual Escape Test"
  let deOthers := (gDualEsc.player ⟨0⟩).graveyard.filter (· != de.id)
  let gDualCast := mustApply gDualEsc ⟨0⟩ (.cast de.id)
  let (twoEscPrompt, printedIdx, breachIdx) := match gDualCast.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.graveyardCastPermission opts)) =>
      let pIdx := (List.range opts.size).find? (fun i =>
        match (opts[i]! : GyCastOption) with | .escape cs => cs.mana == ManaCost.ofGenericAndColors 1 [.red] | _ => false)
      let bIdx := (List.range opts.size).find? (fun i =>
        match (opts[i]! : GyCastOption) with | .escape cs => cs.mana == ManaCost.ofColors [.red] | _ => false)
      (opts.size == 2 && pIdx.isSome && bIdx.isSome, pIdx.getD 0, bIdx.getD 0)
    | _ => (false, 0, 0)
  let gPrinted := mustApply (mustApply (mustApply (mustApply gDualCast ⟨0⟩ (.chooseMode printedIdx))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents (deOthers.extract 0 2))
  let gPrinted := Idle.settle gPrinted 20
  let printedEscOk := (gPrinted.player ⟨1⟩).life == 18 &&
    inGraveyard gPrinted ⟨0⟩ "Dual Escape Test" && (gPrinted.zoneObjects .exile).size == 2
  let gBreach := mustApply (mustApply (mustApply (mustApply gDualCast ⟨0⟩ (.chooseMode breachIdx))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents deOthers)
  let gBreach := Idle.settle gBreach 20
  let breachEscOk := (gBreach.player ⟨1⟩).life == 18 &&
    inGraveyard gBreach ⟨0⟩ "Dual Escape Test" && (gBreach.zoneObjects .exile).size == 3
  staticBoth && choseNormOk && choseStaticEscOk &&
    bmuEscOk && bmuOwnOk && twoEscPrompt && printedEscOk && breachEscOk

/-!
## 2023–2024 — `Mirri, Weatherlight Duelist`
-/

/- Rulings 2023–2024:
- While Mirri attacks, defending player can block with at most 1 creature (declaring 2 blockers is rejected).
- While Mirri is tapped, each opponent can attack you with at most 1 creature. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent spgMain mirriWeatherlightDuelist ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let mirri := namedPermanent g0 "Mirri, Weatherlight Duelist"
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Attack with Mirri -> opponent cannot block with 2 creatures, CAN block with 1
  let gAtk := skipToPending g0 .declareAttackers 40
  let gAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[mirri.id] (some ⟨1⟩))
  let gBlk := skipToPending gAtk .declareBlockers 40
  let rejectTwoBlockers := !(gBlk.apply ⟨1⟩ (.declareBlockers #[(bear.id, mirri.id), (giant.id, mirri.id)])).isOk
  let allowOneBlocker := (gBlk.apply ⟨1⟩ (.declareBlockers #[(bear.id, mirri.id)])).isOk
  -- On opponent's turn while Mirri is still tapped -> opponent cannot attack with 2 creatures
  let gOpp := skipToPending (mustApply gBlk ⟨1⟩ (.declareBlockers #[])) .declareAttackers 80
  let bear2 := namedPermanent gOpp "Grizzly Bears"
  let giant2 := namedPermanent gOpp "Hill Giant"
  let rejectTwoAttackers := !(gOpp.apply ⟨1⟩ (.declareAttackers #[bear2.id, giant2.id] (some ⟨0⟩))).isOk
  let allowOneAttacker := (gOpp.apply ⟨1⟩ (.declareAttackers #[bear2.id] (some ⟨0⟩))).isOk
  rejectTwoBlockers && allowOneBlocker && rejectTwoAttackers && allowOneAttacker

/-!
## 2027 — `Mana Crypt`
-/

private def runUntilManaCryptFlip (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.pending == Pending.resolveRandom (.chooseIndex 2) then g
    else
      match g.apply g.priority .pass with
      | .ok g' => runUntilManaCryptFlip g' n
      | .error _ => runUntilManaCryptFlip (applyIdle g) n

/- Ruling 2027: Mana Crypt taps for {C}{C}, and at your upkeep flips a coin
(`supplyIndex 0` wins -> 0 damage; `supplyIndex 1` loses -> deals 3 damage to you). -/
#guard
  let g0 := addPermanent spgMain manaCrypt ⟨0⟩ ⟨0⟩
  let mc := namedPermanent g0 "Mana Crypt"
  let gTap := mustApply g0 ⟨0⟩ (.activateManaAbility mc.id 0 #[.colorless, .colorless])
  let manaOk := (gTap.player ⟨0⟩).manaPool.get .colorless == 2
  -- Advance to player 0's next upkeep (skip past turn 1)
  let gUp := skipTo (skipTo g0 .end 40) .upkeep 60
  let gUp := if gUp.activePlayer == ⟨0⟩ then gUp else skipTo (skipTo gUp .end 40) .upkeep 60
  -- Let trigger resolve up to the random coin flip
  let gFlip := runUntilManaCryptFlip gUp 30
  let lifeBefore := (gFlip.player ⟨0⟩).life
  let gWin := Idle.settle (mustApply gFlip ⟨0⟩ (.supplyIndex 0)) 20
  let gLose := Idle.settle (mustApply gFlip ⟨0⟩ (.supplyIndex 1)) 20
  manaOk && (gWin.player ⟨0⟩).life == lifeBefore && (gLose.player ⟨0⟩).life == lifeBefore - 3

/-!
## 2031–2033 — `Show and Tell`
-/

/- Rulings 2031–2033: Show and Tell lets each player in APNAP order choose an
artifact, creature, enchantment, or land card from hand (not instants/sorceries)
and puts them onto the battlefield simultaneously under their owners' control. -/
#guard
  let g0 := addToHand (addToHand (addToHand (withBlueMana spgMain ⟨0⟩ 4) showAndTell ⟨0⟩)
    grizzlyBears ⟨0⟩) shock ⟨0⟩
  let g0 := addToHand (emptyHand g0 ⟨1⟩) hillGiant ⟨1⟩
  let st := handCardNamed g0 ⟨0⟩ "Show and Tell"
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let giant := handCardNamed g0 ⟨1⟩ "Hill Giant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast st.id)) ⟨0⟩ .pay)
  -- Player 0 chooses Grizzly Bears (Shock is not eligible), then Player 1 chooses Hill Giant
  let p0ChooseOk := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      spec.candidates.contains bear.id && !spec.candidates.any (fun id => (g1.findObject? id).any (·.name == "Shock"))
    | _ => false
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bear.id])
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents #[giant.id])) 20
  p0ChooseOk &&
    (g3.permanentsOf ⟨0⟩).any (·.name == "Grizzly Bears") &&
    (g3.permanentsOf ⟨1⟩).any (·.name == "Hill Giant")

/-!
## 2046–2052 — `Brazen Borrower // Petty Theft`
-/

/- Rulings 2046–2052: Casting Petty Theft (Adventure) bounces an opponent's
nonland permanent and exiles the card on an adventure; Brazen Borrower can then
be cast from exile as a 3/1 Flash Flying creature that can block only creatures
with flying. -/
#guard
  let g0 := addPermanent (addToHand (withBlueMana spgMain ⟨0⟩ 6) brazenBorrower ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let bb := handCardNamed g0 ⟨0⟩ "Brazen Borrower"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply g0 ⟨0⟩ (.castAdventure bb.id)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent giant.id))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 20
  let bouncedAndExiled := !onBattlefield g2 "Hill Giant" && inHand g2 ⟨1⟩ "Hill Giant" &&
    (g2.zoneObjects .exile).any (·.name == "Brazen Borrower")
  let exBb := (g2.zoneObjects .exile).find? (·.name == "Brazen Borrower") |>.get!
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast exBb.id)) ⟨0⟩ .pay) 20
  bouncedAndExiled && onBattlefield g3 "Brazen Borrower"

/-!
## 2053–2055 — `Desertion`
-/

/- Rulings 2053–2055: Countering a creature spell with Desertion puts it onto
the battlefield under Desertion's controller's control instead of into its owner's
graveyard; countering an instant/sorcery puts it into its owner's graveyard. -/
#guard
  let g0 := addToHand (withGreenMana (withBlueMana spgMain ⟨1⟩ 6) ⟨0⟩ 4) grizzlyBears ⟨0⟩
  let g0 := addToHand g0 desertion ⟨1⟩
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let des := handCardNamed g0 ⟨1⟩ "Desertion"
  -- Player 0 casts Grizzly Bears and passes priority to Player 1
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let bearStack := g1.stack.back!.objectId
  -- Player 1 casts Desertion targeting Grizzly Bears
  let g2 := mustApply (mustApply g1 ⟨1⟩ (.cast des.id)) ⟨1⟩ (.target (.card bearStack))
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .pay) 20
  let stoleCreature := (g3.permanentsOf ⟨1⟩).any (·.name == "Grizzly Bears") &&
    !inGraveyard g3 ⟨0⟩ "Grizzly Bears"
  -- Countering a sorcery (Shock/instant) puts it into owner's graveyard instead
  let gS0 := addToHand (withRedMana (withBlueMana spgMain ⟨1⟩ 6) ⟨0⟩ 2) shock ⟨0⟩
  let gS0 := addToHand gS0 desertion ⟨1⟩
  let sh := handCardNamed gS0 ⟨0⟩ "Shock"
  let des2 := handCardNamed gS0 ⟨1⟩ "Desertion"
  let gS1 := mustApply (mustApply (proposeTargeted gS0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let shStack := gS1.stack.back!.objectId
  let gS2 := mustApply (mustApply gS1 ⟨1⟩ (.cast des2.id)) ⟨1⟩ (.target (.card shStack))
  let gS3 := Idle.settle (mustApply gS2 ⟨1⟩ .pay) 20
  let counteredInstantToGy := inGraveyard gS3 ⟨0⟩ "Shock" && !onBattlefield gS3 "Shock"
  stoleCreature && counteredInstantToGy

end Mtg.Engine.SpgRulingTests.Part2

-- Merged from SpgOracleTests3.lean
/-
# Engine behavior for Special Guests (SPG) judge rulings (part 3)

Live `Game` checks for official Gatherer Oracle rulings on:
- `Port Razer` (`2057–2058`)
- `Notion Thief` (`2060–2062`)
- `Expressive Iteration` (`2070–2072`)
- `Solitude`, `Subtlety`, `Fury` — Evoke (`2073–2079`)
- `Secluded Courtyard` (`2094`)
- `Expropriate` (`2096–2105`)
- `Maddening Hex` (`2116–2126`)
- `Sphinx's Tutelage` (`2136–2137`)
-/

namespace Mtg.Engine.SpgRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def spgMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-!
## 2057–2058 — `Port Razer`
-/

/- Rulings 2057–2058: Port Razer dealing combat damage to Player 1 untaps each
creature you control and creates an extra combat phase; in that extra combat
phase, Port Razer can't attack Player 1 again (already attacked Player 1 this turn). -/
#guard
  let g0 := addPermanent spgMain portRazer ⟨0⟩ ⟨0⟩
  let pr := namedPermanent g0 "Port Razer"
  let gAtk1 := skipToPending g0 .declareAttackers 40
  let gAtk1 := mustApply gAtk1 ⟨0⟩ (.declareAttackers #[pr.id] (some ⟨1⟩))
  let gBlk1 := skipToPending gAtk1 .declareBlockers 40
  let gBlk1 := mustApply gBlk1 ⟨1⟩ (.declareBlockers #[])
  -- Advance into the additional combat phase's declare attackers step
  let gAtk2 := skipToPending gBlk1 .declareAttackers 60
  let sameTurnExtraCombat := gAtk2.turnNumber == g0.turnNumber && gAtk2.activePlayer == ⟨0⟩
  let pr2 := namedPermanent gAtk2 "Port Razer"
  let untappedOk := !pr2.status.tapped
  let cantReattackP1 := !(gAtk2.apply ⟨0⟩ (.declareAttackers #[pr2.id] (some ⟨1⟩))).isOk
  sameTurnExtraCombat && untappedOk && cantReattackP1

/-!
## 2060–2062 — `Notion Thief`
-/

/- Rulings 2060–2062: While Player 0 controls Notion Thief, an opponent's draw
outside the first draw of their draw step is redirected to Player 0 (Player 1
skips that draw and Player 0 draws instead); Player 1's first draw of their own
draw step is NOT redirected. -/
#guard
  let divination := fromOracle ["Divination Test", "{2}{U}", "Sorcery", "Draw two cards."]
  let g0 := addPermanent spgMain notionThief ⟨0⟩ ⟨0⟩
  let p0H0 := handSize g0 ⟨0⟩
  let p1H0 := handSize g0 ⟨1⟩
  -- Effect causes opponent (Player 1) to draw 2 cards during Player 0's turn -> Player 0 draws 2 instead!
  let g1 := g0.draw ⟨1⟩ 2
  let stolenDraws := handSize g1 ⟨0⟩ == p0H0 + 2 && handSize g1 ⟨1⟩ == p1H0
  -- Advance to Player 1's precombat main (through Player 1's draw step): Player 1 gets their 1 normal draw
  let gP1Main := skipTo (skipTo g0 .end 40) .precombatMain 60
  let normalDrawNotStolen := handSize gP1Main ⟨1⟩ == p1H0 + 1 && handSize gP1Main ⟨0⟩ == p0H0
  -- Now on Player 1's turn, Player 1 casts Divination (2 extra draws) -> both redirected to Player 0!
  let gP1Cast := addToHand (withBlueMana gP1Main ⟨1⟩ 4) divination ⟨1⟩
  let p0H1 := handSize gP1Cast ⟨0⟩
  let p1H1 := handSize gP1Cast ⟨1⟩
  let divCard := handCardNamed gP1Cast ⟨1⟩ "Divination Test"
  let g2 := Idle.settle (mustApply (mustApply gP1Cast ⟨1⟩ (.cast divCard.id)) ⟨1⟩ .pay) 20
  let extraDrawsStolen := handSize g2 ⟨0⟩ == p0H1 + 2 && handSize g2 ⟨1⟩ == p1H1 - 1
  stolenDraws && normalDrawNotStolen && extraDrawsStolen

/-!
## 2070–2072 — `Expressive Iteration`
-/

/- Rulings 2070–2072:
- With ≥3 cards in library: puts 1 into hand, 1 on bottom, and exiles 1 that you may play this turn.
- With only 2 cards in library: puts 1 into hand and 1 on bottom; none exiled.
- With only 1 card in library: puts 1 into hand; none bottomed or exiled. -/
#guard
  let g0 := addToHand (withBlueMana (withRedMana spgMain ⟨0⟩ 2) ⟨0⟩ 2) expressiveIteration ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 shock ⟨0⟩) mountain ⟨0⟩) grizzlyBears ⟨0⟩
  let ei := handCardNamed g0 ⟨0⟩ "Expressive Iteration"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ei.id)) ⟨0⟩ .pay)
  -- Pick Grizzly Bears for hand
  let bearId := (g1.player ⟨0⟩).library.back!
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bearId])
  -- Pick Mountain for bottom (Shock auto-exiles with play permission!)
  let mtnId := (g2.player ⟨0⟩).library.back!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[mtnId])) 20
  let exShock? := (g3.zoneObjects .exile).find? (·.name == "Shock")
  let threeCardOk := inHand g3 ⟨0⟩ "Grizzly Bears" &&
    (g3.player ⟨0⟩).library[0]?.any (fun id => (g3.findObject? id).any (·.name == "Mountain")) &&
    exShock?.any (fun o => !(g3.activePlayPermissions o).isEmpty)
  -- Test 2-card library: clear library to 2 cards -> 1 hand, 1 bottom, 0 exiled!
  let libClear (g : Game) (p : PlayerId) : Game :=
    (g.player p).library.foldl (fun acc id => (acc.move id .exile none).1) g
  let gTwo0 := libClear spgMain ⟨0⟩
  let exBefore := (gTwo0.zoneObjects .exile).size
  let gTwo0 := addToLibraryTop (addToLibraryTop gTwo0 shock ⟨0⟩) grizzlyBears ⟨0⟩
  let gTwo0 := addToHand (withBlueMana (withRedMana gTwo0 ⟨0⟩ 2) ⟨0⟩ 2) expressiveIteration ⟨0⟩
  let ei2 := handCardNamed gTwo0 ⟨0⟩ "Expressive Iteration"
  let gTwo1 := passBoth (mustApply (mustApply gTwo0 ⟨0⟩ (.cast ei2.id)) ⟨0⟩ .pay)
  let topId := (gTwo1.player ⟨0⟩).library.back!
  let gTwo2 := Idle.settle (mustApply gTwo1 ⟨0⟩ (.choosePermanents #[topId])) 20
  let twoCardOk := inHand gTwo2 ⟨0⟩ "Grizzly Bears" &&
    (gTwo2.player ⟨0⟩).library.size == 1 &&
    (gTwo2.zoneObjects .exile).size == exBefore
  threeCardOk && twoCardOk

/-!
## 2073–2079 — Evoke (`Solitude`, `Subtlety`, `Fury`)
-/

/- Rulings 2073–2079: Evoking Solitude by exiling a white card from hand pays
zero mana, exiles the white card, exiles an opponent's creature (giving them life
equal to its power), and sacrifices Solitude via its evoke ETB trigger; casting
Solitude normally for {3}{W}{W} keeps Solitude on the battlefield. -/
#guard
  let whiteCard := fromOracle ["White Filler", "{W}", "Creature — Human", "1/1"]
  let g0 := addPermanent (addToHand (addToHand spgMain solitude ⟨0⟩) whiteCard ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let sol := handCardNamed g0 ⟨0⟩ "Solitude"
  let wf := handCardNamed g0 ⟨0⟩ "White Filler"
  let g1 := mustApply g0 ⟨0⟩ (.cast sol.id)
  let g1 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g1 := mustApply g1 ⟨0⟩ (.choosePermanents #[wf.id])
  let g2 := passBoth g1
  -- Both ETB triggers wait; settle (targeting Hill Giant or idle) -> Solitude is sacrificed
  let g3 := Idle.settle g2 30
  let evokeSacrificed := !onBattlefield g3 "Solitude" && inGraveyard g3 ⟨0⟩ "Solitude" &&
    (g3.zoneObjects .exile).any (·.name == "White Filler")
  -- Normal cast for {3}{W}{W} keeps Solitude on battlefield
  let gN0 := addToHand (withWhiteMana spgMain ⟨0⟩ 5) solitude ⟨0⟩
  let solN := handCardNamed gN0 ⟨0⟩ "Solitude"
  let gN1 := mustApply gN0 ⟨0⟩ (.cast solN.id)
  let gN2 := Idle.settle (mustApply gN1 ⟨0⟩ .pay) 30
  let normalStays := onBattlefield gN2 "Solitude"
  evokeSacrificed && normalStays

/-!
## 2094 — `Secluded Courtyard`
-/

/- Ruling 2094: Secluded Courtyard chooses a creature type as it enters and taps
for mana of any color that can only be spent to cast a creature spell of the
chosen type or activate an ability of a creature or creature card of the chosen type. -/
#guard
  let g0 := addToHand spgMain secludedCourtyard ⟨0⟩
  let sc := handCardNamed g0 ⟨0⟩ "Secluded Courtyard"
  let g1 := mustApply g0 ⟨0⟩ (.playLand sc.id)
  let g2 := mustApply g1 ⟨0⟩ (.chooseName "Elf")
  let land := namedPermanent g2 "Secluded Courtyard"
  let choseElf := land.status.chosenCreatureType == some .elf
  -- Tap for {G} restricted to Elf -> can cast Llanowar Elves, CANNOT cast Giant Growth
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility land.id 1 #[.colored .green])
  let gElf := addToHand g3 llanowarElves ⟨0⟩
  let elf := handCardNamed gElf ⟨0⟩ "Llanowar Elves"
  let canCastElf := (gElf.apply ⟨0⟩ (.cast elf.id)).isOk
  let gNonElf := addToHand g3 giantGrowth ⟨0⟩
  let gg := handCardNamed gNonElf ⟨0⟩ "Giant Growth"
  let gNonElf := addPermanent gNonElf grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent gNonElf "Grizzly Bears"
  let gTry := mustApply (proposeTargeted gNonElf ⟨0⟩ gg.id (.permanent bear.id)) ⟨0⟩ .pay
  -- Restricted Elf mana cannot pay Giant Growth, so proposal reverses!
  let cantCastNonElf := !gTry.stack.any (fun e => (gTry.findObject? e.objectId).any (·.name == "Giant Growth"))
  choseElf && canCastElf && cantCastNonElf

/-!
## 2096–2105 — `Expropriate`
-/

/- Rulings 2096–2105: Expropriate resolves Council's dilemma starting with
you: voting "time" (mode 0) grants an extra turn; voting "money" (mode 1) lets
you choose a permanent owned by that voter and gain control of it; Expropriate
exiles itself as it resolves. -/
#guard
  let g0 := addPermanent (addToHand (withBlueMana spgMain ⟨0⟩ 9) expropriate ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let exp := handCardNamed g0 ⟨0⟩ "Expropriate"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast exp.id)) ⟨0⟩ .pay)
  -- Player 0 votes time (mode 0), Player 1 votes money (mode 1)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.chooseMode 1)) 20
  let extraTurnQueued := g3.extraTurns.any (·.player == ⟨0⟩)
  let stoleGiant := (g3.permanentsOf ⟨0⟩).any (·.name == "Hill Giant")
  let exiledSelf := (g3.zoneObjects .exile).any (·.name == "Expropriate") && !inGraveyard g3 ⟨0⟩ "Expropriate"
  extraTurnQueued && stoleGiant && exiledSelf

/-!
## 2116–2126 — `Maddening Hex`
-/

private def runUntilHexD6Roll (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.pending == Pending.resolveRandom (.chooseIndex 6) then g
    else
      match g.apply g.priority .pass with
      | .ok g' => runUntilHexD6Roll g' n
      | .error _ => runUntilHexD6Roll (applyIdle g) n

/- Rulings 2116–2126: When enchanted player casts a noncreature spell, Maddening
Hex rolls a d6 (0-based index 4 -> result 5), deals 5 damage to that player, and
in a 2-player game (no other opponent) stays attached to them. -/
#guard
  let g0 := addPermanent spgMain maddeningHex ⟨0⟩ ⟨0⟩
  let hex := namedPermanent g0 "Maddening Hex"
  let g0 := g0.attachAuraToPlayer hex ⟨1⟩
  let g1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  let g1 := addToHand (withRedMana g1 ⟨1⟩ 2) shock ⟨1⟩
  let sh := handCardNamed g1 ⟨1⟩ "Shock"
  let p1Life0 := (g1.player ⟨1⟩).life
  let g2 := mustApply (proposeTargeted g1 ⟨1⟩ sh.id (.player ⟨0⟩)) ⟨1⟩ .pay
  -- Maddening Hex triggers on stack above Shock; resolve trigger up to d6 roll
  let gRoll := runUntilHexD6Roll g2 20
  -- Roll 5 (0-based index 4) -> 5 damage to Player 1, Maddening Hex stays attached to Player 1
  let g3 := Idle.settle (mustApply gRoll ⟨0⟩ (.supplyIndex 4)) 20
  let hexAfter := namedPermanent g3 "Maddening Hex"
  (g3.player ⟨1⟩).life == p1Life0 - 5 && hexAfter.attachedToPlayer == some ⟨1⟩

/-!
## 2136–2137 — `Sphinx's Tutelage`
-/

/- Rulings 2136–2137: Whenever you draw a card, Sphinx's Tutelage makes target
opponent mill 2 cards; if both are nonland cards that share a color (two red
instants), it repeats until the milled pair does not meet that condition (e.g.
includes a land). -/
#guard
  let g0 := addPermanent spgMain sphinxsTutelage ⟨0⟩ ⟨0⟩
  -- Stack Player 1's library top (last pushed = top):
  -- Mill 1 (top 2): Shock (R) + Lightning Bolt (R) -> nonland + share red -> REPEAT!
  -- Mill 2 (next 2): Mountain (land) + Shock (R) -> includes land -> STOP!
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0
    mountain ⟨1⟩) shock ⟨1⟩) lightningBolt ⟨1⟩) shock ⟨1⟩
  let gyBefore := (g0.player ⟨1⟩).graveyard.size
  let g1 := g0.draw ⟨0⟩ 1
  let g1 := g1.receivePriority ⟨0⟩
  -- Trigger waits for target opponent (Player 1)
  let g2 := Idle.settle g1 30
  (g2.player ⟨1⟩).graveyard.size == gyBefore + 4

end Mtg.Engine.SpgRulingTests.Part3

-- Merged from SpgOracleTests4.lean
/-
# Engine behavior for Special Guests (SPG) judge rulings (part 4)

Live `Game` checks for official Gatherer Oracle rulings on:
- `Eerie Ultimatum` (`2177–2180`)
- `Deafening Silence` (`2192–2194`)
- `Nexus of Fate` (`2199`)
- `Paradox Haze` (`2200–2203`)
- `Magus of the Moon` (`2204–2208`)
- `Burgeoning` (`2209`)
- `Mistbind Clique` (`2210`)
- `Painter's Servant` (`2228–2233`)
- `Sylvan Library` (`2256–2262`)
- `Codie, Vociferous Codex` (`2265–2274`)
- `Library of Leng` (`2275–2283`)
- `Flesh Duplicate` (`2287–2288`)
- `Consign to Memory` (`2289`)
- `Necrodominance` (`2305–2309`)
-/

namespace Mtg.Engine.SpgRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def spgMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-!
## 2177–2180 — `Eerie Ultimatum`
-/

/- Rulings 2177–2180: Eerie Ultimatum returns any number of permanent cards with
different names from your graveyard to the battlefield (rejecting two copies of
the same card name, accepting distinct names). -/
#guard
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard spgMain grizzlyBears ⟨0⟩)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let g0 := addToHand (withWhiteMana (withBlackMana (withGreenMana g0 ⟨0⟩ 2) ⟨0⟩ 3) ⟨0⟩ 2) eerieUltimatum ⟨0⟩
  let eu := handCardNamed g0 ⟨0⟩ "Eerie Ultimatum"
  let bears := ((g0.player ⟨0⟩).graveyard.filter fun id => (g0.findObject? id).any (·.name == "Grizzly Bears"))
  let giant := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast eu.id)) ⟨0⟩ .pay)
  -- Choosing two Grizzly Bears is rejected (must have different names)
  let rejectDupName := !(g1.apply ⟨0⟩ (.choosePermanents bears)).isOk
  -- Choosing one Grizzly Bears and one Hill Giant succeeds!
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[bears[0]!, giant.id])) 20
  rejectDupName && onBattlefield g2 "Grizzly Bears" && onBattlefield g2 "Hill Giant"

/-!
## 2192–2194 — `Deafening Silence`
-/

/- Rulings 2192–2194: While Deafening Silence is on the battlefield, a player
can cast at most one noncreature spell each turn, while creature spells are not
restricted. -/
#guard
  let g0 := addPermanent spgMain deafeningSilence ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (withGreenMana (withRedMana g0 ⟨0⟩ 4) ⟨0⟩ 4)
    shock ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨0⟩
  let sh1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh1.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  -- Second noncreature spell (Shock) is forbidden this turn
  let sh2 := handCardNamed g1 ⟨0⟩ "Shock"
  let blocksSecondNoncreature := !(g1.apply ⟨0⟩ (.cast sh2.id)).isOk
  -- Creature spell (Grizzly Bears) is still legal!
  let bear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let allowsCreature := (g1.apply ⟨0⟩ (.cast bear.id)).isOk
  blocksSecondNoncreature && allowsCreature

/-!
## 2199 — `Nexus of Fate`
-/

/- Ruling 2199: Casting Nexus of Fate grants an extra turn AND shuffles Nexus
of Fate into its owner's library instead of putting it into the graveyard;
discarding Nexus of Fate from hand also shuffles it into library instead of graveyard. -/
#guard
  let g0 := addToHand (withBlueMana spgMain ⟨0⟩ 7) nexusOfFate ⟨0⟩
  let nf := handCardNamed g0 ⟨0⟩ "Nexus of Fate"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast nf.id)) ⟨0⟩ .pay) 20
  let castShuffled := g1.extraTurns.any (·.player == ⟨0⟩) &&
    !inGraveyard g1 ⟨0⟩ "Nexus of Fate" &&
    (g1.player ⟨0⟩).library.any fun id => (g1.findObject? id).any (·.name == "Nexus of Fate")
  -- Discarding Nexus of Fate also shuffles it into library instead of graveyard
  let gD0 := addToHand spgMain nexusOfFate ⟨0⟩
  let nfD := handCardNamed gD0 ⟨0⟩ "Nexus of Fate"
  let gD1 := Idle.settle (gD0.discardFromHand ⟨0⟩ nfD.id) 20
  let discardShuffled := !inGraveyard gD1 ⟨0⟩ "Nexus of Fate" &&
    (gD1.player ⟨0⟩).library.any fun id => (gD1.findObject? id).any (·.name == "Nexus of Fate")
  castShuffled && discardShuffled

/-!
## 2200–2203 — `Paradox Haze`
-/

/- Rulings 2200–2203: Paradox Haze enchanting Player 0 triggers only at the
beginning of Player 0's first upkeep each turn, creating one additional upkeep
step after it — so an upkeep trigger ("At the beginning of your upkeep, you gain 1 life")
fires TWICE per turn, not infinitely. -/
#guard
  let upkeepGain := fromOracle ["Upkeep Well", "{1}", "Artifact", "At the beginning of your upkeep, you gain 1 life."]
  let g0 := addPermanent (addPermanent spgMain paradoxHaze ⟨0⟩ ⟨0⟩) upkeepGain ⟨0⟩ ⟨0⟩
  let ph := namedPermanent g0 "Paradox Haze"
  let g0 := g0.attachAuraToPlayer ph ⟨0⟩
  let life0 := (g0.player ⟨0⟩).life
  -- Advance past this turn and Player 1's turn to Player 0's next precombatMain
  let gNextP1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  let gNextP0 := skipTo (skipTo gNextP1 .end 40) .precombatMain 80
  (gNextP0.player ⟨0⟩).life == life0 + 2

/-!
## 2204–2208 — `Magus of the Moon`
-/

/- Rulings 2204–2208: Magus of the Moon turns nonbasic lands (e.g. Secluded
Courtyard) into Mountains with intrinsic `{T}: Add {R}` and removes their
printed abilities, while basic lands (e.g. Plains) remain unaffected. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent spgMain magusOfTheMoon ⟨0⟩ ⟨0⟩)
    secludedCourtyard ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩
  let sc := namedPermanent g0 "Secluded Courtyard"
  let pl := namedPermanent g0 "Plains"
  let scIsMountain := g0.hasSubtype sc .mountain && !(g0.apply ⟨0⟩ (.tapForMana sc.id .colorless)).isOk
  let gTapR := mustApply g0 ⟨0⟩ (.tapForMana sc.id (.colored .red))
  let tapsForRed := (gTapR.player ⟨0⟩).manaPool.get (.colored .red) == 1
  let plainsUnchanged := g0.hasSubtype pl .plains && !g0.hasSubtype pl .mountain
  scIsMountain && tapsForRed && plainsUnchanged

/-!
## 2209 — `Burgeoning`
-/

/- Ruling 2209: Whenever an opponent plays a land, Burgeoning triggers and lets
you put a land card from your hand onto the battlefield. -/
#guard
  let g0 := addPermanent (addToHand spgMain forest ⟨0⟩) burgeoning ⟨0⟩ ⟨0⟩
  let gP1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  let gP1 := addToHand gP1 mountain ⟨1⟩
  let mtn := handCardNamed gP1 ⟨1⟩ "Mountain"
  let g1 := mustApply gP1 ⟨1⟩ (.playLand mtn.id)
  -- Burgeoning triggers for Player 0; resolve trigger and choose Forest from hand
  let g2 := passBoth g1
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[fr.id])) 20
  (g3.permanentsOf ⟨0⟩).any (·.name == "Forest")

/-!
## 2210 — `Mistbind Clique`
-/

/- Ruling 2210: Mistbind Clique entering champions another Faerie you control,
exiling it and triggering to tap all lands target player controls; when Mistbind
Clique leaves the battlefield, the championed Faerie returns via its leaves trigger. -/
#guard
  let faerie := fromOracle ["Test Faerie", "{U}", "Creature — Faerie", "1/1"]
  let murder := fromOracle ["Murder Clique", "{B}", "Instant", "Destroy target creature."]
  let g0 := addPermanent (addPermanent (addPermanent spgMain faerie ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand (withBlueMana (withBlackMana g0 ⟨0⟩ 2) ⟨0⟩ 4) mistbindClique ⟨0⟩) murder ⟨0⟩
  let mc := handCardNamed g0 ⟨0⟩ "Mistbind Clique"
  -- Cast Mistbind Clique -> resolve spell -> resolve Champion ETB trigger -> accept and exile Test Faerie
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast mc.id)) ⟨0⟩ .pay))
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g2 := match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => mustApply g2 ⟨0⟩ (.choosePermanents (spec.candidates.extract 0 1))
    | _ => g2
  -- "When a Faerie is championed with this creature, tap all lands target player controls" triggers!
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g4 := Idle.settle g3 20
  let tappedOppLands :=
    (g4.permanentsOf ⟨1⟩).all (fun o => !g4.isLand o || o.status.tapped) &&
    !onBattlefield g4 "Test Faerie" &&
    (g4.zoneObjects .exile).any (·.name == "Test Faerie")
  -- Destroy Mistbind Clique -> LTB champion trigger returns Test Faerie to the battlefield!
  let clique := namedPermanent g4 "Mistbind Clique"
  let murd := handCardNamed g4 ⟨0⟩ "Murder Clique"
  let g5 := Idle.settle (mustApply (proposeTargeted g4 ⟨0⟩ murd.id (.permanent clique.id)) ⟨0⟩ .pay) 20
  let returnedFaerie := onBattlefield g5 "Test Faerie" && !onBattlefield g5 "Mistbind Clique"
  tappedOppLands && returnedFaerie

/-!
## 2228–2233 — `Painter's Servant`
-/

/- Rulings 2228–2233: Painter's Servant chooses a color (blue) on entry; all
cards/permanents/spells everywhere (including colorless artifacts and green
creatures in hand/battlefield/graveyard) become blue in addition to their other colors. -/
#guard
  let g0 := addPermanent (addToHand (addToHand (withBlueMana spgMain ⟨0⟩ 4) paintersServant ⟨0⟩)
    grizzlyBears ⟨0⟩) manaCrypt ⟨0⟩ ⟨0⟩
  let ps := handCardNamed g0 ⟨0⟩ "Painter's Servant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ps.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1) -- blue
  let crypt := namedPermanent g2 "Mana Crypt"
  let bearHand := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let psObj := namedPermanent g2 "Painter's Servant"
  (g2.colors crypt).contains .blue &&
    (g2.colors bearHand).contains .blue && (g2.colors bearHand).contains .green &&
    (g2.colors psObj).contains .blue

/-!
## 2256–2262 — `Sylvan Library`
-/

private def runUntilSylvanChoice (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => g
    | _ => runUntilSylvanChoice (applyIdle g) n

/- Rulings 2256–2262: At the beginning of your draw step (after your normal draw),
Sylvan Library lets you draw 2 additional cards, choose 2 cards drawn this turn,
and for each either pay 4 life or put it back on top of your library. -/
#guard
  let g0 := addPermanent spgMain sylvanLibrary ⟨0⟩ ⟨0⟩
  let gP1 := skipTo (skipTo g0 .end 40) .precombatMain 60
  -- Advance to Player 0's next draw step where Sylvan Library's trigger resolves
  let gDraw := runUntilSylvanChoice (skipTo gP1 .end 40) 80
  let life0 := (gDraw.player ⟨0⟩).life
  let hand0 := handSize gDraw ⟨0⟩
  -- Accept drawing 2 additional cards
  let g1 := mustApply gDraw ⟨0⟩ .accept
  let handAfterDraw := handSize g1 ⟨0⟩
  -- Choose 2 of the cards drawn this turn; pay 4 life for card 1, decline (put on top) for card 2
  let cands := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents (cands.extract 0 2))
  let g3 := mustApply g2 ⟨0⟩ .accept   -- pay 4 life for first card
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .decline) 20 -- put second card on top of library
  handAfterDraw == hand0 + 2 &&
    (g4.player ⟨0⟩).life == life0 - 4 &&
    handSize g4 ⟨0⟩ == handAfterDraw - 1

/-!
## 2265–2274 — `Codie, Vociferous Codex`
-/

/- Rulings 2266–2270:
- While you control Codie, you can't cast permanent spells (e.g. Grizzly Bears),
  but you CAN cast instants/sorceries (e.g. Divination).
- Codie's `{4}, {T}` is a mana ability that adds `{W}{U}{B}{R}{G}` and sets up
  the delayed trigger for the next spell you cast this turn: when you cast a 3-MV
  sorcery, Codie exiles from library until an instant/sorcery with MV < 3 (Shock),
  granting permission to cast it until end of turn without paying its mana cost. -/
#guard
  let div3 := fromOracle ["Three MV Sorcery", "{2}{U}", "Sorcery", "Draw a card."]
  let g0 := addPermanent (addToHand (addToHand (addToHand (withBlueMana spgMain ⟨0⟩ 4)
    grizzlyBears ⟨0⟩) div3 ⟨0⟩) plains ⟨0⟩) codieVociferousCodex ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 shock ⟨0⟩) grizzlyBears ⟨0⟩
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let cantCastPerm := !(g0.apply ⟨0⟩ (.cast bear.id)).isOk
  -- Activate Codie's {4}, {T} mana ability -> resolves immediately without using stack!
  let codie := namedPermanent g0 "Codie, Vociferous Codex"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility codie.id 0
    #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green])
  let manaAddedImmediate := g1.stack.isEmpty && (g1.player ⟨0⟩).manaPool.total == 5
  -- Cast 3-MV sorcery -> Codie's delayed trigger resolves BEFORE it, exiling Bear + Shock,
  -- bottoming Bear and leaving Shock in exile playable for free until end of turn!
  let d3 := handCardNamed g1 ⟨0⟩ "Three MV Sorcery"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast d3.id)) ⟨0⟩ .pay) 30
  let exShock? := (g2.zoneObjects .exile).find? (·.name == "Shock")
  let shockFreeInExile := exShock?.any fun o =>
    (g2.activePlayPermissions o).any (·.withoutManaCost)
  cantCastPerm && manaAddedImmediate && shockFreeInExile

/-!
## 2275–2283 — `Library of Leng`
-/

/- Rulings 2276 & 2282: While you control Library of Leng, discarding a card to
a spell/ability effect offers a CR 616.1 choice to put it on top of your library
instead of into your graveyard, whereas discarding as a cost goes straight to graveyard. -/
#guard
  let discEff := fromOracle ["Discard One Test", "{B}", "Sorcery", "Discard a card."]
  let looter := fromOracle ["Looter Test", "{1}", "Artifact", "{T}, Discard a card: Draw a card."]
  let g0 := addPermanent (addToHand (addToHand (withBlackMana spgMain ⟨0⟩ 4) discEff ⟨0⟩)
    grizzlyBears ⟨0⟩) libraryOfLeng ⟨0⟩ ⟨0⟩
  let de := handCardNamed g0 ⟨0⟩ "Discard One Test"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast de.id)) ⟨0⟩ .pay)
  let bear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g1b := mustApply g1 ⟨0⟩ (.discard bear.id)
  -- Effect discard triggers Library of Leng replacement choice!
  let lengRid? := match g1b.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      choices.find? fun r => r.kind == .discardToLibraryTop
    | _ => none
  let lengOffered := lengRid?.isSome
  let g2 := match lengRid? with
    | some rid => Idle.settle (mustApply g1b ⟨0⟩ (.chooseReplacement rid)) 20
    | none => g1b
  let onLibraryTop := !inGraveyard g2 ⟨0⟩ "Grizzly Bears" &&
    (g2.player ⟨0⟩).library.back?.any fun id => (g2.findObject? id).any (·.name == "Grizzly Bears")
  -- Cost discard does NOT trigger Library of Leng (goes straight to graveyard)
  let gC0 := addPermanent (addPermanent (addToHand spgMain hillGiant ⟨0⟩)
    looter ⟨0⟩ ⟨0⟩) libraryOfLeng ⟨0⟩ ⟨0⟩
  let lt := namedPermanent gC0 "Looter Test"
  let hg := handCardNamed gC0 ⟨0⟩ "Hill Giant"
  let gC1 := mustApply (mustApply gC0 ⟨0⟩ (.activate lt.id 0)) ⟨0⟩ (.choosePermanents #[hg.id])
  let noLengPrompt := match gC1.pending with | .chooseReplacement .. => false | _ => true
  let gC2 := Idle.settle gC1 20
  let costWentToGy := inGraveyard gC2 ⟨0⟩ "Hill Giant"
  lengOffered && onLibraryTop && noLengPrompt && costWentToGy

/-!
## 2287–2288 — `Flesh Duplicate`
-/

/- Rulings 2287–2288: Flesh Duplicate enters as a copy of Hill Giant with
vanishing 3 (3 time counters), removes 1 time counter on each of your upkeeps,
and sacrifices itself when the last time counter is removed. -/
#guard
  let g0 := addPermanent (addToHand (withBlueMana spgMain ⟨0⟩ 4) fleshDuplicate ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let fd := handCardNamed g0 ⟨0⟩ "Flesh Duplicate"
  let hg := namedPermanent g0 "Hill Giant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast fd.id)) ⟨0⟩ .pay)
  let copyRid? := match g1.pending with
    | .chooseReplacement ⟨0⟩ choices =>
      choices.find? fun r => r.kind == .entersAsCopy && r.grantor == some hg.id
    | _ => none
  let g3 := match copyRid? with
    | some rid => Idle.settle (mustApply g1 ⟨0⟩ (.chooseReplacement rid)) 20
    | none => g1
  let dup? := (g3.permanentsOf ⟨0⟩).find? (·.name == "Hill Giant")
  let copiedWith3Time := dup?.any fun o =>
    o.status.counterCount .time == 3 && g3.power o == 3 && g3.toughness o == 3
  -- Advance 3 of Player 0's upkeeps -> 3 -> 2 -> 1 -> 0 -> sacrificed!
  let nextP0Main (g : Game) : Game :=
    let g1 := skipTo (skipTo g .end 40) .precombatMain 60
    skipTo (skipTo g1 .end 40) .precombatMain 60
  let gU1 := nextP0Main g3
  let t2 := (gU1.permanentsOf ⟨0⟩).any fun o => o.name == "Hill Giant" && o.status.counterCount .time == 2
  let gU2 := nextP0Main gU1
  let t1 := (gU2.permanentsOf ⟨0⟩).any fun o => o.name == "Hill Giant" && o.status.counterCount .time == 1
  let gU3 := nextP0Main gU2
  let sacAfter3 := !(gU3.permanentsOf ⟨0⟩).any (·.name == "Hill Giant") &&
    !(gU3.player ⟨0⟩).graveyard.isEmpty
  copiedWith3Time && t2 && t1 && sacAfter3

/-!
## 2289 — `Consign to Memory`
-/

/- Ruling 2289: Consign to Memory can counter a colorless spell (e.g. Mana Crypt)
or a triggered ability, and supports Replicate {1}. -/
#guard
  let g0 := addToHand (addToHand (withBlueMana spgMain ⟨1⟩ 3) manaCrypt ⟨0⟩) consignToMemory ⟨1⟩
  let mc := handCardNamed g0 ⟨0⟩ "Mana Crypt"
  let ctm := handCardNamed g0 ⟨1⟩ "Consign to Memory"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast mc.id)) ⟨0⟩ .pass
  let mcStack := g1.stack.back!.objectId
  let g2 := mustApply g1 ⟨1⟩ (.cast ctm.id)
  let g2 := mustApply g2 ⟨1⟩ .decline -- decline Replicate
  let g2 := mustApply g2 ⟨1⟩ (.target (.card mcStack))
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .pay) 20
  !onBattlefield g3 "Mana Crypt" && inGraveyard g3 ⟨0⟩ "Mana Crypt"

/-!
## 2305–2309 — `Necrodominance`
-/

private def runUntilNecroPayLife (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.payLifeAmount ..)) => g
    | _ => runUntilNecroPayLife (applyIdle g) n

/- Rulings 2305–2309:
- Necrodominance sets your maximum hand size to 5 and skips your draw step.
- At the beginning of your end step, you may pay any amount of life (3) to draw 3 cards.
- If a card or token would be put into your graveyard from anywhere (including
  Necrodominance itself when destroyed by your own spell), Necrodominance is exiled
  and then your spell goes to your graveyard normally (ruling 2308). -/
#guard
  let disench := fromOracle ["Disenchant Test", "{1}{W}", "Instant", "Destroy target artifact or enchantment."]
  let g0 := addPermanent spgMain necrodominance ⟨0⟩ ⟨0⟩
  let maxFive := g0.effectiveMaxHandSize ⟨0⟩ == some 5
  -- Advance to Player 0's end step -> Necrodominance prompts payLifeAmount
  let gEnd := runUntilNecroPayLife g0 60
  let life0 := (gEnd.player ⟨0⟩).life
  let hand0 := handSize gEnd ⟨0⟩
  let gPaid := Idle.settle (mustApply gEnd ⟨0⟩ (.chooseMode 3)) 20
  let drewThree := (gPaid.player ⟨0⟩).life == life0 - 3 && handSize gPaid ⟨0⟩ == hand0 + 3
  -- Advance to Player 0's next precombat main: draw step was skipped (no normal draw!)
  let gP1Main := skipTo (skipTo gPaid .end 40) .precombatMain 60
  let handBeforeSkip := handSize gP1Main ⟨0⟩
  let gP0Next := skipTo (skipTo gP1Main .end 40) .precombatMain 60
  let skippedDraw := handSize gP0Next ⟨0⟩ == handBeforeSkip
  -- Destroy Necrodominance with own Disenchant (ruling 2308): Necrodominance is exiled,
  -- then Disenchant goes to graveyard normally!
  let gD0 := addToHand (withWhiteMana gP0Next ⟨0⟩ 3) disench ⟨0⟩
  let nec := namedPermanent gD0 "Necrodominance"
  let dis := handCardNamed gD0 ⟨0⟩ "Disenchant Test"
  let gD1 := Idle.settle (mustApply (proposeTargeted gD0 ⟨0⟩ dis.id (.permanent nec.id)) ⟨0⟩ .pay) 20
  let ruling2308Ok := !onBattlefield gD1 "Necrodominance" &&
    (gD1.zoneObjects .exile).any (·.name == "Necrodominance") &&
    inGraveyard gD1 ⟨0⟩ "Disenchant Test"
  maxFive && drewThree && skippedDraw && ruling2308Ok


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (1973, "only if it's in a graveyard"),
  (1974, "which graveyard it was put into"),
  (1976, "nontoken creature you control"),
  (1984, "sacrifice"),
  (1986, "cost reduction is {2}"),
  (1992, "escape"),
  (1995, "graveyard"),
  (1998, "you choose which one to apply"),
  (2023, "attack"),
  (2024, "While Mirri is tapped"),
  (2027, "result of the flip"),
  (2031, "after all players choose their card"),
  (2046, "Adventure"),
  (2053, "put onto the battlefield"),
  (2057, "combat"),
  (2058, "attack"),
  (2060, "draw"),
  (2070, "play"),
  (2072, "two cards"),
  (2073, "evoke cost"),
  (2094, "without a chosen type"),
  (2096, "votes"),
  (2116, "stays attached"),
  (2124, "roll again"),
  (2136, "Colorless is not a color"),
  (2177, "permanent cards to return"),
  (2192, "noncreature"),
  (2199, "Nexus of Fate"),
  (2200, "upkeep"),
  (2204, "nonbasic land"),
  (2209, "land"),
  (2210, "Champion"),
  (2228, "every card in every game zone"),
  (2256, "normal draw"),
  (2266, "permanent spell"),
  (2268, "mana ability"),
  (2270, "not cast immediately"),
  (2276, "as a cost"),
  (2282, "on the library instead"),
  (2287, "Vanishing N"),
  (2289, "Replicate"),
  (2305, "maximum hand size"),
  (2307, "never put into your graveyard"),
  (2308, "destroyed by a spell you own")
] == none

end Mtg.Engine.SpgRulingTests.Part4
end
