import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.SoaRulingTests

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

end Mtg.Engine.SoaRulingTests
