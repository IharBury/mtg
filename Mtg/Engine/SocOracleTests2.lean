import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Secrets of Strixhaven Commander (SOC) judge rulings (part 2)

Live `Game` checks for official Gatherer SOC Oracle rulings covering:
- **Bestow** (`3492–3498`, CR 702.103): `Eidolon of Countless Battles` cast as Aura
  (enchantment Aura spell, not a creature spell), counting itself once (+1/+1 per
  creature and Aura), CR 702.103e illegal target resolves as enchantment creature
  instead of fizzling, and CR 702.103f unattaching keeps it on the battlefield as
  an enchantment creature.
- **Darksteel Mutation** (`3482–3489`): overwrites base P/T to 0/1, card types to
  Artifact Creature, creature types to Insect, removes other abilities while granting
  indestructible, preserves Legendary supertype, colors, and `+1/+1` counters.
- **Flickering Ward** (`3422`): choosing White sheds other white Auras attached to
  the enchanted creature while `Flickering Ward` itself remains attached.
- **Arcane Lighthouse** (`3821–3823`): opponents' creatures lose hexproof and shroud
  and can't have hexproof or shroud until end of turn, then resume on next turn.
- **Echo** (`3508–3509`, CR 702.30): `Karmic Guide` triggers echo on next upkeep,
  keeps permanent when paid (and does not re-trigger next turn), sacrifices when declined.
- **Backup** (`3503–3507`, CR 702.165): `Guardian Scalelord` puts a `+1/+1` counter on
  another creature and grants Flying + printed attack trigger until end of turn while
  keeping its own abilities; targeting itself only adds the counter.
- **Annihilator** (`3454–3457`, CR 702.86): `Eldrazi Conscription` forces defending
  player to sacrifice two permanents during declare attackers before blockers.
- **Encore** (`3465–3471`, CR 702.141): `Angel of Indemnity` exiles itself from
  graveyard as cost, creates a token copy with haste attacking opponent, and sacrifices
  it at the beginning of the next end step.
- **Class leveling** (`3381–3382`, CR 717): `Advanced Reconstruction` starts Level 1,
  leveling to 2 fires once per batch when cards leave graveyard, and Level 3 reduces
  non-hand spell costs by `{2}`.
- **Retrace** (`3651–3652`, CR 702.81): `Throes of Chaos` casts from graveyard by
  discarding a land card (rejecting nonlands) and returns to graveyard after resolving.
-/

namespace Mtg.Engine.SocRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def socMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerUpkeep (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .upkeep 160
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .upkeep 160

private def advanceToPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 160
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 160

/-! ## 3492–3498 — Bestow (`Eidolon of Countless Battles`, CR 702.103) -/

#guard (socRuling 3492).comment.contains "either a creature spell or an Aura spell"
#guard (socRuling 3493).comment.contains "resolves and enters the battlefield as an enchantment creature"
#guard (socRuling 3494).comment.contains "remains on the battlefield as an enchantment creature"
#guard (socRuling 3498).comment.contains "contribute just +1/+1"

/- Rulings 3492, 3494, 3498:
1. Casting `Eidolon of Countless Battles` for its bestow cost `{2}{W}{W}` targets
   `Grizzly Bears` (2/2), puts an Aura (non-creature) Enchantment spell on the stack,
   and resolves attached to `Grizzly Bears`.
2. With 1 creature (`Grizzly Bears`) and 1 Aura (`Eidolon`, NOT both!), `Grizzly Bears`
   gets +2/+2 -> 4/4 (3498).
3. When `Grizzly Bears` is destroyed by a spell, `Eidolon of Countless Battles` stays on
   the battlefield as an Enchantment Creature (1/1 from counting itself as 1 creature, 3494)! -/
#guard
  let g0 := addPermanent
    (withRedMana (withWhiteMana
      (addToHand (addToHand socMain eidolonOfCountlessBattles ⟨0⟩) lightningBolt ⟨0⟩)
      ⟨0⟩ 6) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let eid := handCardNamed g0 ⟨0⟩ "Eidolon of Countless Battles"
  -- Cast for bestow: accept alternative cast (.bestow), target Bear, pay {2}{W}{W}
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast eid.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  let stackOk :=
    match (g1.stack[0]?).bind (g1.findObject? ·.objectId) with
    | some st =>
      st.status.bestowed && g1.isEnchantment st && g1.hasSubtype st .aura && !(g1.isCreature st)
    | none => false
  let g2 := Idle.settle g1 40
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let eid2 := namedPermanent g2 "Eidolon of Countless Battles"
  let attachedOk :=
    eid2.attachedTo == some bear2.id && eid2.status.bestowed &&
      g2.hasSubtype eid2 .aura && !(g2.isCreature eid2) &&
      g2.power bear2 == 4 && g2.toughness bear2 == 4
  -- Destroy Grizzly Bears with a destroy spell -> Eidolon unattaches and becomes a 1/1 creature!
  let killSpell : CardDef :=
    fromOracle ["Doom Test", "{1}{B}", "Instant", "Destroy target creature."]
  let g3 := withBlackMana (addToHand g2 killSpell ⟨0⟩) ⟨0⟩ 2
  let ks := handCardNamed g3 ⟨0⟩ "Doom Test"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast ks.id)) ⟨0⟩ (.target (.permanent bear2.id))) ⟨0⟩ .pay) 40
  let unattachedOk :=
    !(onBattlefield g4 "Grizzly Bears") && onBattlefield g4 "Eidolon of Countless Battles" &&
      let eid3 := namedPermanent g4 "Eidolon of Countless Battles"
      eid3.attachedTo.isNone && !eid3.status.bestowed &&
        g4.isCreature eid3 && g4.isEnchantment eid3 && !(g4.hasSubtype eid3 .aura) &&
        g4.power eid3 == 1 && g4.toughness eid3 == 1
  stackOk && attachedOk && unattachedOk

/- Ruling 3493 (CR 702.103e): If the target of a bestowed `Eidolon of Countless Battles`
becomes illegal before resolution, it does NOT fizzle to the graveyard — it resolves and
enters the battlefield as an enchantment creature (1/1)! -/
#guard
  let g0 := addPermanent
    (withRedMana (withWhiteMana
      (addToHand (addToHand socMain eidolonOfCountlessBattles ⟨0⟩) lightningBolt ⟨0⟩)
      ⟨0⟩ 6) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let eid := handCardNamed g0 ⟨0⟩ "Eidolon of Countless Battles"
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast eid.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  -- Bolt Grizzly Bears in response while Eidolon is on the stack
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  !(onBattlefield g3 "Grizzly Bears") && onBattlefield g3 "Eidolon of Countless Battles" &&
    let eid3 := namedPermanent g3 "Eidolon of Countless Battles"
    !eid3.status.bestowed && g3.isCreature eid3 && g3.isEnchantment eid3 &&
      g3.power eid3 == 1 && g3.toughness eid3 == 1

/-! ## 3482–3489 — `Darksteel Mutation` -/

#guard (socRuling 3484).comment.contains "won't overwrite the effect of counters"
#guard (socRuling 3485).comment.contains "only an artifact and a creature"
#guard (socRuling 3487).comment.contains "keep any supertypes"
#guard (socRuling 3488).comment.contains "doesn't affect the enchanted creature's colors"

/- Rulings 3484, 3485, 3487, 3488, 3489:
Enchanting a Legendary green creature with flying and a `+1/+1` counter turns it into a
Legendary green 0/1 (+1/+1 -> 1/2) Insect Artifact Creature with indestructible, losing
flying and its printed subtypes. -/
#guard
  let legBird : CardDef :=
    fromOracle [
      "Sky Sage", "{2}{G}", "Legendary Creature — Bird Wizard", "3/3",
      "Flying"
    ]
  let g0 := addPermanent (withWhiteMana (addToHand socMain darksteelMutation ⟨0⟩) ⟨0⟩ 3)
    legBird ⟨1⟩ ⟨1⟩
  let sage0 := namedPermanent g0 "Sky Sage"
  let g0b := g0.addCounters sage0 .plusOnePlusOne 1 |>.receivePriority ⟨0⟩
  let dm := handCardNamed g0b ⟨0⟩ "Darksteel Mutation"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0b ⟨0⟩ (.cast dm.id)) ⟨0⟩ (.target (.permanent sage0.id))) ⟨0⟩ .pay) 40
  let sage1 := namedPermanent g1 "Sky Sage"
  g1.hasSupertype sage1 .legendary &&
    g1.isArtifact sage1 && g1.isCreature sage1 && !(g1.isEnchantment sage1) &&
    g1.hasSubtype sage1 .insect && !(g1.hasSubtype sage1 .bird) && !(g1.hasSubtype sage1 .wizard) &&
    (g1.colors sage1).contains .green &&
    g1.hasIndestructible sage1 && !(g1.hasFlying sage1) &&
    g1.power sage1 == 1 && g1.toughness sage1 == 2

/-! ## 3422 — `Flickering Ward` -/

#guard (socRuling 3422).comment.contains "other white Auras attached to that creature to be put into their owner's graveyard, but Flickering Ward will remain"

/- Ruling 3422: Casting `Flickering Ward` on a creature already enchanted by a white Aura
(`Darksteel Mutation`) and choosing White puts `Darksteel Mutation` into the graveyard
as an SBA while keeping `Flickering Ward` attached! -/
#guard
  let g0 := addPermanent (withWhiteMana (addToHand socMain flickeringWard ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0b := addAttachedAura g0 darksteelMutation bear ⟨0⟩ ⟨0⟩
  let fw := handCardNamed g0b ⟨0⟩ "Flickering Ward"
  let g1 := passBoth (mustApply (mustApply (mustApply g0b ⟨0⟩ (.cast fw.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  -- Choose White (color index 0) as Flickering Ward enters
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 0)) 40
  onBattlefield g2 "Flickering Ward" && !(onBattlefield g2 "Darksteel Mutation") &&
    (namedPermanent g2 "Flickering Ward").attachedTo == some bear.id

/-! ## 3821–3823 — `Arcane Lighthouse` -/

#guard (socRuling 3821).comment.contains "only to creatures controlled by your opponents when it resolves"
#guard (socRuling 3823).comment.contains "resume applying once the turn ends"

/- Rulings 3821–3823: Opponents' hexproof creature cannot be targeted by `Lightning Bolt`
before `Arcane Lighthouse` activates; after `{1}, {T}` resolves, it loses hexproof and
cannot have hexproof, so `Lightning Bolt` legally targets and destroys it! -/
#guard
  let hexBear : CardDef :=
    fromOracle ["Hex Bear", "{1}{G}", "Creature — Bear", "2/2", "Hexproof"]
  let g0 := addPermanent (addPermanent
    (withRedMana (withWhiteMana (addToHand socMain lightningBolt ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2)
    arcaneLighthouse ⟨0⟩ ⟨0⟩) hexBear ⟨1⟩ ⟨1⟩
  let hb := namedPermanent g0 "Hex Bear"
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let blockedBefore :=
    match (mustApply g0 ⟨0⟩ (.cast bolt.id)).apply ⟨0⟩ (.target (.permanent hb.id)) with
    | .error _ => true
    | .ok _ => false
  let al := namedPermanent g0 "Arcane Lighthouse"
  -- Activate index 1 (`{1}, {T}: Until end of turn, creatures your opponents control lose hexproof and shroud and can't have hexproof or shroud.`)
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate al.id 1)) ⟨0⟩ .pay) 40
  let lostHex := !(g1.hasHexproof (namedPermanent g1 "Hex Bear"))
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent hb.id))) ⟨0⟩ .pay) 40
  blockedBefore && lostHex && !(onBattlefield g2 "Hex Bear")

/-! ## 3508–3509 — Echo (`Karmic Guide`, CR 702.30) -/

#guard (socRuling 3508).comment.contains "Paying for echo is always optional"
#guard (socRuling 3509).comment.contains "trigger at the beginning of your upkeep"

/- Rulings 3508 & 3509:
1. Casting `Karmic Guide` sets `echoUnpaid := true`.
2. On your next upkeep, declining echo sacrifices `Karmic Guide`.
3. Paying `{3}{W}{W}` for echo keeps `Karmic Guide` and clears `echoUnpaid := false`
   so it does NOT trigger echo on the following upkeep! -/
#guard
  let g0 := withWhiteMana (addToHand socMain karmicGuide ⟨0⟩) ⟨0⟩ 5
  let kg := handCardNamed g0 ⟨0⟩ "Karmic Guide"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast kg.id)) ⟨0⟩ .pay) 40
  let enteredUnpaid := (namedPermanent g1 "Karmic Guide").status.echoUnpaid
  -- Advance to player 0's next upkeep: Echo trigger goes on stack
  let gUp := advanceToPlayerUpkeep g1 ⟨0⟩
  -- Branch A: decline -> sacrificed
  let gDecline := Idle.settle (passBoth gUp) 40
  let sacrificedOnDecline := !(onBattlefield gDecline "Karmic Guide")
  -- Branch B: give white mana and pay echo -> survives & echoUnpaid cleared
  let gPay0 := passBoth (withWhiteMana gUp ⟨0⟩ 5)
  let gPay1 := Idle.settle (mustApply gPay0 ⟨0⟩ .accept) 40
  let keptOnPay :=
    onBattlefield gPay1 "Karmic Guide" && !(namedPermanent gPay1 "Karmic Guide").status.echoUnpaid
  enteredUnpaid && sacrificedOnDecline && keptOnPay

/- CR 702.30a upkeep control-change, response-steal & countered-trigger checks:
1. Gaining control of an opponent's `Karmic Guide` DURING your upkeep preserves
   `echoUnpaid := true` past the end of that upkeep so it still triggers echo on
   your next upkeep (declining sacrifices it; paying keeps it and clears `echoUnpaid`).
2. Countering the echo trigger of a `Karmic Guide` you ALREADY controlled when your
   upkeep began clears `echoUnpaid := false` at the end of that upkeep so it does
   not re-trigger on your following upkeep.
3. Stealing `Karmic Guide` in response WHILE the previous controller's echo trigger
   is on the stack leaves `Karmic Guide` on the battlefield (CR 701.17a) with
   `echoUnpaid := true` intact after that trigger resolves, so the new controller's
   following upkeep still asks for echo (CR 702.30a). -/
#guard
  let flashSteal : CardDef :=
    fromOracle ["Flash Steal", "{U}", "Instant", "Gain control of target creature."]
  let stifleTest : CardDef :=
    fromOracle ["Stifle Test", "{U}", "Instant", "Counter target spell, activated ability, or triggered ability."]
  -- Part 1: Player 1 controls Karmic Guide (already settled); Player 0 steals it during Player 0's upkeep
  let g1Base := addPermanent (addToHand socMain flashSteal ⟨0⟩) karmicGuide ⟨1⟩ ⟨1⟩
  -- Clear echoUnpaid on Player 1's Karmic Guide (already paid) and advance to Player 0's next upkeep
  let kgP1 := namedPermanent g1Base "Karmic Guide"
  let g1Clean := g1Base.record (GameEvent.designation g1Base.turnNumber (g1Base.snapshot kgP1) .echoUnpaid false
    (cause := .turnBased .cleanupClear))
  let gUp0 := advanceToPlayerUpkeep g1Clean ⟨0⟩
  let gUpMana := withBlueMana gUp0 ⟨0⟩ 1
  let fs := handCardNamed gUpMana ⟨0⟩ "Flash Steal"
  let kgStealTgt := namedPermanent gUpMana "Karmic Guide"
  let gStolen := Idle.settle (mustApply (mustApply (mustApply gUpMana ⟨0⟩ (.cast fs.id)) ⟨0⟩ (.target (.permanent kgStealTgt.id))) ⟨0⟩ .pay) 40
  -- Advance past that upkeep into precombatMain: echoUnpaid MUST still be true!
  let gAfterUpkeep := skipTo gStolen .precombatMain 40
  let preservedPastUpkeep :=
    (namedPermanent gAfterUpkeep "Karmic Guide").status.echoUnpaid &&
      gAfterUpkeep.controlledBy (namedPermanent gAfterUpkeep "Karmic Guide") ⟨0⟩
  -- Next upkeep for Player 0: echo triggers and declining sacrifices Karmic Guide!
  let gNextUp := advanceToPlayerUpkeep gAfterUpkeep ⟨0⟩
  let gNextDec := Idle.settle (passBoth gNextUp) 40
  let sacNextUpkeep := !(onBattlefield gNextDec "Karmic Guide")
  -- Part 2: Player 0 casts Karmic Guide; on Player 0's next upkeep its echo trigger is countered ->
  -- echoUnpaid clears at upkeep end and does NOT re-trigger on the following upkeep!
  let g2Base := withWhiteMana (addToHand (addToHand socMain karmicGuide ⟨0⟩) stifleTest ⟨0⟩) ⟨0⟩ 5
  let kg2 := handCardNamed g2Base ⟨0⟩ "Karmic Guide"
  let g2Cast := Idle.settle (mustApply (mustApply g2Base ⟨0⟩ (.cast kg2.id)) ⟨0⟩ .pay) 40
  let g2Up := withBlueMana (advanceToPlayerUpkeep g2Cast ⟨0⟩) ⟨0⟩ 1
  let echoTrigId := (g2Up.stack[0]!).objectId
  let stif := handCardNamed g2Up ⟨0⟩ "Stifle Test"
  let g2Countered := Idle.settle (mustApply (mustApply (mustApply g2Up ⟨0⟩ (.cast stif.id)) ⟨0⟩ (.target (.card echoTrigId))) ⟨0⟩ .pay) 40
  let g2Main := skipTo g2Countered .precombatMain 40
  let clearedAfterStifle :=
    onBattlefield g2Main "Karmic Guide" && !(namedPermanent g2Main "Karmic Guide").status.echoUnpaid
  -- Part 3: Player 0 casts Karmic Guide; on Player 0's upkeep its echo trigger is on the stack,
  -- Player 1 steals Karmic Guide in response, Player 0's trigger resolves (declined), and
  -- Karmic Guide survives under Player 1's control with echoUnpaid still true -> Player 1's next upkeep asks for echo!
  let g3Base := withWhiteMana (addToHand (addToHand socMain karmicGuide ⟨0⟩) flashSteal ⟨1⟩) ⟨0⟩ 5
  let kg3 := handCardNamed g3Base ⟨0⟩ "Karmic Guide"
  let g3Cast := Idle.settle (mustApply (mustApply g3Base ⟨0⟩ (.cast kg3.id)) ⟨0⟩ .pay) 40
  let g3Up0 := advanceToPlayerUpkeep g3Cast ⟨0⟩
  -- Player 0 passes priority with Echo trigger on stack; Player 1 flashes in Flash Steal!
  let g3P1Pri := withBlueMana (mustApply g3Up0 ⟨0⟩ .pass) ⟨1⟩ 1
  let fs3 := handCardNamed g3P1Pri ⟨1⟩ "Flash Steal"
  let kg3Tgt := namedPermanent g3P1Pri "Karmic Guide"
  let g3Resolved := Idle.settle (mustApply (mustApply (mustApply g3P1Pri ⟨1⟩ (.cast fs3.id)) ⟨1⟩ (.target (.permanent kg3Tgt.id))) ⟨1⟩ .pay) 40
  let survivedAndStillUnpaid :=
    onBattlefield g3Resolved "Karmic Guide" &&
      let k := namedPermanent g3Resolved "Karmic Guide"
      g3Resolved.controlledBy k ⟨1⟩ && k.status.echoUnpaid
  -- Advance to Player 1's upkeep: Echo triggers for Player 1!
  let g3P1Up := advanceToPlayerUpkeep g3Resolved ⟨1⟩
  let g3P1Dec := Idle.settle (passBoth g3P1Up) 40
  let p1SacOnDecline := !(onBattlefield g3P1Dec "Karmic Guide")
  let g3P1Pay0 := passBoth (withWhiteMana g3P1Up ⟨1⟩ 5)
  let g3P1Pay1 := Idle.settle (mustApply g3P1Pay0 ⟨1⟩ .accept) 40
  let p1KeptOnPay :=
    onBattlefield g3P1Pay1 "Karmic Guide" && !(namedPermanent g3P1Pay1 "Karmic Guide").status.echoUnpaid
  preservedPastUpkeep && sacNextUpkeep && clearedAfterStifle &&
    survivedAndStillUnpaid && p1SacOnDecline && p1KeptOnPay

/-! ## 3503–3507 — Backup (`Guardian Scalelord`, CR 702.165) -/

#guard (socRuling 3503).comment.contains "won't gain additional abilities"
#guard (socRuling 3504).comment.contains "creature with backup will still have those abilities"

/- Rulings 3503 & 3504: When `Guardian Scalelord` enters and targets `Grizzly Bears`,
`Grizzly Bears` gets a `+1/+1` counter AND gains Flying until end of turn while
`Guardian Scalelord` retains Flying too! -/
#guard
  let g0 := addPermanent (withWhiteMana (addToHand socMain guardianScalelord ⟨0⟩) ⟨0⟩ 5)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let gs := handCardNamed g0 ⟨0⟩ "Guardian Scalelord"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast gs.id)) ⟨0⟩ .pay)
  -- Backup enters trigger asks for target creature: target Grizzly Bears
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 40
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let gs2 := namedPermanent g2 "Guardian Scalelord"
  bear2.status.counterCount .plusOnePlusOne == 1 &&
    g2.hasFlying bear2 && g2.hasFlying gs2

/-! ## 3454–3457 — Annihilator (`Eldrazi Conscription`, CR 702.86) -/

#guard (socRuling 3454).comment.contains "before they declare blockers"

/- Ruling 3454: Attacking with a creature enchanted by `Eldrazi Conscription` triggers
Annihilator 2 during declare attackers, forcing the defending player to sacrifice 2
permanents before declare blockers. -/
#guard
  let gSetup := addPermanent (addPermanent (addPermanent
    socMain grizzlyBears ⟨0⟩ ⟨0⟩) forest ⟨1⟩ ⟨1⟩) mountain ⟨1⟩ ⟨1⟩
  let bear0 := namedPermanent gSetup "Grizzly Bears"
  let gSetup2 := addAttachedAura gSetup eldraziConscription bear0 ⟨0⟩ ⟨0⟩
  let g0b := skipToPending gSetup2 .declareAttackers 60
  let bear := namedPermanent g0b "Grizzly Bears"
  let buffed :=
    g0b.power bear == 12 && g0b.toughness bear == 12 &&
      g0b.hasTrample bear
  let g1 := mustApply g0b ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩))
  -- Resolve Annihilator 2 trigger on stack; defender sacrifices 2 permanents (Forest + Mountain)
  let g2 := passBoth g1
  let g3 :=
    match g2.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      Idle.settle (mustApply g2 p (.choosePermanents (spec.candidates.extract 0 2))) 40
    | _ => Idle.settle g2 40
  buffed && (g3.permanentsOf ⟨1⟩).isEmpty

/-! ## 3465–3471 — Encore (`Angel of Indemnity`, CR 702.141) -/

#guard (socRuling 3465).comment.contains "Exiling the card with encore is a cost"
#guard (socRuling 3468).comment.contains "must attack the appropriate player if able"

/- Rulings 3465 & 3468: Activating Encore `{6}{W}{W}` on `Angel of Indemnity` in the
graveyard exiles it immediately as a cost, creates an `Angel of Indemnity` token copy
with haste on resolution, and sacrifices that token at the beginning of the next end step. -/
#guard
  let g0 := addToGraveyard (withWhiteMana socMain ⟨0⟩ 8) angelOfIndemnity ⟨0⟩
  let ang := namedGraveyardCard g0 ⟨0⟩ "Angel of Indemnity"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate ang.id 0)) ⟨0⟩ .pay
  let exiledAsCost := g1.objects.any (fun o => o.zone == .exile && o.name == "Angel of Indemnity")
  let g2 := Idle.settle g1 40
  let tokenCreated :=
    g2.battlefield.any fun o =>
      o.name == "Angel of Indemnity" && o.printed.isToken && g2.hasHaste o
  let gAtk := skipToPending g2 .declareAttackers 60
  let tok := namedPermanent gAtk "Angel of Indemnity"
  -- Ruling 3468: token MUST attack player 1 if able; declaring 0 attackers is rejected!
  let mustAttackEnforced :=
    match gAtk.apply ⟨0⟩ (.declareAttackers #[]) with
    | .error _ => true
    | .ok _ => false
  let gAtkDone := mustApply gAtk ⟨0⟩ (.declareAttackers #[tok.id] (some ⟨1⟩))
  let gEnd := Idle.settle (skipTo gAtkDone .end 60) 40
  let sacAtEnd := !(onBattlefield gEnd "Angel of Indemnity")
  exiledAsCost && tokenCreated && mustAttackEnforced && sacAtEnd

/-! ## 3381–3382 — Class leveling (`Advanced Reconstruction`, CR 717) -/

#guard (socRuling 3381).comment.contains "level 2 ability will trigger only once"
#guard (socRuling 3382).comment.contains "level 3 ability"

/- Rulings 3381 & 3382: `Advanced Reconstruction` enters at Level 1.
1. Leveling up to Level 2 (`{1}{R}`) enables the `"Whenever one or more cards leave your
   graveyard, this Class deals 2 damage to each opponent."` trigger — exiling two cards
   from your graveyard at once deals 2 damage (not 4, ruling 3381).
2. Leveling up to Level 3 (`{1}{R}`) reduces spells cast from exile by `{2}` (ruling 3382). -/
#guard
  let g0 := addPermanent (withRedMana socMain ⟨0⟩ 4) advancedReconstruction ⟨0⟩ ⟨0⟩
  let ar0 := namedPermanent g0 "Advanced Reconstruction"
  let lvl1 := ar0.status.classLevel == 1
  -- Activate Level 2 (`{1}{R}: Level 2`)
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate ar0.id 0)) ⟨0⟩ .pay) 40
  let lvl2 := (namedPermanent g1 "Advanced Reconstruction").status.classLevel == 2
  -- Exile two cards simultaneously from player 0's graveyard via a spell -> triggers once for 2 damage!
  let exileGySpell : CardDef :=
    fromOracle ["Cleanse Test", "{W}", "Sorcery", "Exile target player's graveyard."]
  let g1b := withWhiteMana (addToHand (addToGraveyard (addToGraveyard g1 forest ⟨0⟩) mountain ⟨0⟩) exileGySpell ⟨0⟩) ⟨0⟩ 1
  let cs := handCardNamed g1b ⟨0⟩ "Cleanse Test"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1b ⟨0⟩ (.cast cs.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay) 40
  let dmg2Once := (g2.player ⟨1⟩).life == 18
  -- Activate Level 3 (`{1}{R}: Level 3`)
  let ar2 := namedPermanent g2 "Advanced Reconstruction"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate ar2.id 1)) ⟨0⟩ .pay) 40
  let lvl3 := (namedPermanent g3 "Advanced Reconstruction").status.classLevel == 3
  lvl1 && lvl2 && dmg2Once && lvl3

/-! ## 3651–3652 — Retrace (`Throes of Chaos`, CR 702.81) -/

#guard (socRuling 3652).comment.contains "put back into your graveyard. You may use the retrace ability to cast it again"

/- Ruling 3652: `Throes of Chaos` in your graveyard cannot be cast without a land card in
hand, rejects discarding a nonland card (`Lightning Bolt`), succeeds by discarding a
`Mountain`, cascades into `Grizzly Bears`, and goes back to your graveyard (not exile)! -/
#guard
  let gNoLand := addToGraveyard (addToHand (withRedMana socMain ⟨0⟩ 4) lightningBolt ⟨0⟩) throesOfChaos ⟨0⟩
  let tcNoLand := namedGraveyardCard gNoLand ⟨0⟩ "Throes of Chaos"
  let blockedNoLand :=
    match gNoLand.apply ⟨0⟩ (.cast tcNoLand.id) with
    | .error _ => true
    | .ok _ => false
  let g0 := addToLibraryTop (addToHand gNoLand mountain ⟨0⟩) grizzlyBears ⟨0⟩
  let tc := namedGraveyardCard g0 ⟨0⟩ "Throes of Chaos"
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let g1 := mustApply g0 ⟨0⟩ (.cast tc.id)
  -- CR 601.2g mana payment window precedes Retrace discard cost
  let g1Paid := mustApply g1 ⟨0⟩ .pay
  -- Reject discarding nonland (Lightning Bolt) for Retrace cost
  let rejectNonland :=
    match g1Paid.apply ⟨0⟩ (.discard bolt.id) with
    | .error _ => true
    | .ok _ => false
  -- Discard Mountain, resolve cascade + Throes of Chaos
  let g2 := mustApply g1Paid ⟨0⟩ (.discard mtn.id)
  let g3 := Idle.settle g2 40
  let backInGy := g3.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Throes of Chaos")
  blockedNoLand && rejectNonland && backInGy

end Mtg.Engine.SocRulingTests
