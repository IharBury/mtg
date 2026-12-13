import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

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

#guard uniqueOracleRulingCount == 6357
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

#guard (soaRuling 3842).comment.contains "decide whether to continue by revealing another card"
#guard (soaRuling 3843).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (soaRuling 3844).comment.contains "continue to reveal cards with Ad Nauseam even if your life total has been reduced to 0 or less"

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

#guard (soaRuling 3845).comment.contains "Colorless is not a color"
#guard (soaRuling 3846).comment.contains "controlling any commander will satisfy its condition"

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

#guard (soaRuling 837).comment.contains "still get priority while a card with split second is on the stack"
#guard (soaRuling 840).comment.contains "won't affect spells and abilities that are already on the stack"
#guard (soaRuling 841).comment.contains "After a spell with split second resolves"
#guard (soaRuling 3847).comment.contains "doesn't prevent damage"
#guard (soaRuling 3848).comment.contains "doesn't stop loss of life"
#guard (soaRuling 3849).comment.contains "reduces your life total further below 0"
#guard (soaRuling 3850).comment.contains "combat damage you're dealt by a commander is still tracked"
#guard (soaRuling 3851).comment.contains "turn face-down creatures face up while a spell with split second is on the stack"
#guard (soaRuling 3852).comment.contains "doesn't stop triggered abilities from triggering"
#guard (soaRuling 3853).comment.contains "still concede the game on the turn you resolve Angel's Grace"
#guard (soaRuling 3854).comment.contains "can't pay more life than you have"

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

#guard (soaRuling 3855).comment.contains "stops being a creature before the next end step, it is still destroyed"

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

#guard (soaRuling 3856).comment.contains "choose 0 as the value of X"
#guard (soaRuling 3857).comment.contains "pay additional costs, such as kicker costs"
#guard (soaRuling 3858).comment.contains "goes to your graveyard as normal"
#guard (soaRuling 3859).comment.contains "ignoring" || (soaRuling 3859).comment.contains "Timing restrictions based on the card's type are ignored"
#guard (soaRuling 3860).comment.contains "remains exiled"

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

#guard (soaRuling 31).comment.contains "exile this card instead of putting it anywhere else"
#guard (soaRuling 753).comment.contains "mana value of the spell is determined only by its mana cost"
#guard (soaRuling 3861).comment.contains "that creature gets +X/+0, where X is that creature's power when Bulk Up resolves"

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

#guard (soaRuling 3862).comment.contains "choose 1 for the value of X, Crackle with Power will cost {3}{R}{R}"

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

#guard (soaRuling 3863).comment.contains "mana value of the spell is determined by only its mana cost"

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

#guard (soaRuling 3864).comment.contains "doesn't target any permanent or player. You choose a source of damage as Deflecting Palm resolves"
#guard (soaRuling 3865).comment.contains "player who would be dealt damage chooses the order"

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

#guard (soaRuling 3866).comment.contains "face-down spell has mana value 0 and can't be targeted by Disdainful Stroke"
#guard (soaRuling 3867).comment.contains "use the value chosen for X when determining the spell's mana value"
#guard (soaRuling 3868).comment.contains "Force of Will's mana value is always 5"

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

#guard (soaRuling 3869).comment.contains "resolves before the spell that caused it to trigger. It resolves even if that spell is countered"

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

#guard (soaRuling 3870).comment.contains "Any of the exiled cards you don't play will remain exiled"
#guard (soaRuling 3871).comment.contains "number of cards in the target opponent's hand as Jeska's Will resolves"
#guard (soaRuling 3872).comment.contains "follow all timing rules for cards played"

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

#guard (soaRuling 3873).comment.contains "If either creature is an illegal target as Knockout Maneuver resolves, the creature you control won't deal damage"
#guard (soaRuling 3874).comment.contains "can't cast Knockout Maneuver unless you choose a creature you control and a creature an opponent controls"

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

#guard (soaRuling 3875).comment.contains "exiles any of the sacrificed creatures instead of putting them into the graveyard, those cards aren't returned"
#guard (soaRuling 3876).comment.contains "now has a color indicator"
#guard (soaRuling 3877).comment.contains "first each player exiles their graveyard at the same time, then each player sacrifices all creatures they control at the same time"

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

#guard (soaRuling 3878).comment.contains "can't target it with Return the Favor's second mode, even if all but one of those targets have become illegal"
#guard (soaRuling 3879).comment.contains "copy will have the same value of X"
#guard (soaRuling 3880).comment.contains "division and number of targets can't be changed"
#guard (soaRuling 3881).comment.contains "copy will have the same mode or modes"
#guard (soaRuling 3882).comment.contains "effects based on any additional costs that were paid for the original spell are copied"
#guard (soaRuling 3883).comment.contains "activation cost includes a choice"
#guard (soaRuling 3884).comment.contains "same targets as the spell or ability it's copying unless you choose new ones"
#guard (soaRuling 3885).comment.contains "created on the stack, so it's not \"cast\" or \"activated.\""
#guard (soaRuling 3886).comment.contains "must change the target if possible"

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

#guard (soaRuling 3887).comment.contains "abilities that trigger when you draw cards won't be put onto the stack until after you've gained life"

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

#guard (soaRuling 3888).comment.contains "abilities of the lands sacrificed may modify or trigger on the creatures being sacrificed"
#guard (soaRuling 3889).comment.contains "wait to be put onto the stack until Smallpox is done resolving"
#guard (soaRuling 3890).comment.contains "first each player loses 1 life at the same time"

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

#guard (soaRuling 3891).comment.contains "fewer than X cards, you'll put them all into your hand"
#guard (soaRuling 3892).comment.contains "fewer than twice X cards, you'll look at your whole library"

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

#guard (soaRuling 3893).comment.contains "Multiple instances of infect are redundant"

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

#guard (soaRuling 3894).comment.contains "shuffle and put the card on top"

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

#guard (soaRuling 3895).comment.contains "spell won't be countered, but any additional effects of the countering spell or ability will still happen"
#guard (soaRuling 3896).comment.contains "still draw only one card"
#guard (soaRuling 3897).comment.contains "has no effect until it resolves. It can be countered"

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

#guard (soaRuling 3898).comment.contains "ends up in another zone, it's still a \"creature exiled this way\""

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

end Mtg.Engine.SoaRulingTests.Part3
