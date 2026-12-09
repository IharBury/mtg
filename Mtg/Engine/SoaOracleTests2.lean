import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.SoaRulingTests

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

end Mtg.Engine.SoaRulingTests
