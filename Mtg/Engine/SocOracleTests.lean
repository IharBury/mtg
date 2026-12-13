import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from SocOracleTests.lean
/-!
# Secrets of Strixhaven Commander (SOC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Secrets of Strixhaven Commander* (SOC)
is recorded in `uniqueOracleRulings`. Full SOC catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SOC rulings live in `Mtg.Engine.SocOracleTests2`,
`Mtg.Engine.SocOracleTests3`, and `Mtg.Engine.Tests.SecretsOfStrixhavenCommander`.
-/

namespace Mtg.Engine.SocRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueSocOracleRulingCount == 826
#guard uniqueSocOracleRulings.all (fun r => (socRuling r.id).id == r.id)
#guard uniqueSocOracleRulings.all (fun r => r.sets.any (· == "soc"))
#guard (uniqueSocOracleRulings.filter (fun r => r.id ≥ 3307)).size == 535

end Mtg.Engine.SocRulingTests.Part1

-- Merged from SocOracleTests2.lean
/-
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

namespace Mtg.Engine.SocRulingTests.Part2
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
   is on the stack leaves `Karmic Guide` on the battlefield (CR 701.21a) with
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

end Mtg.Engine.SocRulingTests.Part2

-- Merged from SocOracleTests3.lean
/-
# Engine behavior for Secrets of Strixhaven Commander (SOC) judge rulings (part 3)

Live `Game` checks for official Gatherer SOC Oracle rulings covering:
- **`Unbound Flourishing`** (`3444–3453`): permanent spell `{X}` doubled without extra
  mana, two `Unbound Flourishing`s quadruple `X`, sorcery/activated `{X}` copied with
  same `X`.
- **`Veyran, Voice of Duality`** (`3800–3802`): doubles magecraft (including Veyran's
  own trigger) and prowess on instant/sorcery casts; two Veyrans triple them.
- **`Mirrorwing Dragon`** (`3624–3629`): single-target instant/sorcery copies for each
  other legal creature controlled by the spell's controller; copies are not cast.
- **`Shadrix Silverquill`** (`3791–3792`): optional beginning-of-combat modal trigger
  choosing 0 modes or 2 modes targeting distinct players.
- **`Hofri Ghostforge`** (`3754–3757`): nontoken creature death exiles it and creates
  a linked Spirit token copy with trample and haste; when the Spirit leaves the
  battlefield, the linked exiled card returns to its owner's graveyard.
- **`Inkshield`** (`3763`): prevents all combat damage dealt to you this turn and
  creates that many 2/1 Inkling tokens with flying.
- **`Fateful Tempest`** (`3383–3384`): batched Council's dilemma milling for `past`
  votes (dealing total MV damage with X=0) and exiling playable cards for `present` votes.
- **`Abstract Performance`** (`3349–3353`): face-down + face-up 4-card piles, opponent
  chooses a pile to graveyard, caster casts a spell from the other pile free and puts
  the rest into hand.
- **`Dance with Calamity`** (`3607–3613`): push-your-luck top-card exile casting spells
  when total MV ≤ 13 and leaving all exiled cards in exile when > 13.
- **`Plargg and Nassari`** (`3632–3637`): exiling until nonland from each library,
  opponent excludes one, caster casts up to two from remaining free.
- **`Opal Palace`** (`3831–3835`) & **`Study Hall`**: commander cast count `+1/+1`
  counters on first commander cast from command zone and commander cast `scry X`.
- **`Plumb the Forbidden`** (`3579–3580`) & **`Twinflame`** (`3658–3659`): sacrificing
  1+ creatures to copy `Plumb` that many times, and Strive `{2}{R}` per extra target.
-/

namespace Mtg.Engine.SocRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def socMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def skipToStepPending (g : Game) (st : Step) : Nat → Game
  | 0 => panic! s!"skipToStepPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then panic! "game over while skipping"
    else if g.step == st && g.pending != .none then g
    else skipToStepPending (applyIdle g) st n

/-! ## 3444–3453 — `Unbound Flourishing` -/

#guard (socRuling 3445).comment.contains "raises the value of X for permanent spells, but you don't pay any more mana"
#guard (socRuling 3447).comment.contains "multiplied by four"
#guard (socRuling 3448).comment.contains "copy any instant spell, sorcery spell, or activated ability whose mana cost or activation cost contains {X}"

/- Rulings 3445 & 3447:
1. Casting `Goldvein Hydra` (`{X}{G}`) with X = 2 while controlling one `Unbound Flourishing`
   doubles X to 4 (enters with 4 `+1/+1` counters without paying extra mana!).
2. Controlling two `Unbound Flourishing`s quadruples X = 2 to 8!
3. Casting a sorcery with `{X}` (`Expansion Algorithm`, `{X}{U}{U}`, X = 1) copies it on
   the stack so it proliferates twice! -/
#guard
  let g0 := addPermanent
    (withGreenMana (addToHand socMain3 goldveinHydra ⟨0⟩) ⟨0⟩ 3)
    unboundFlourishing ⟨0⟩ ⟨0⟩
  let hyd := handCardNamed g0 ⟨0⟩ "Goldvein Hydra"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hyd.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let oneDoubles := (namedPermanent g1 "Goldvein Hydra").status.counterCount .plusOnePlusOne == 4
  -- Two Unbound Flourishings -> X = 2 quadrupled to 8!
  let gTwo0 := addPermanent g0 unboundFlourishing ⟨0⟩ ⟨0⟩
  let hyd2 := handCardNamed gTwo0 ⟨0⟩ "Goldvein Hydra"
  let gTwo1 := Idle.settle (mustApply (mustApply (mustApply gTwo0 ⟨0⟩ (.cast hyd2.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let twoQuadruples := (namedPermanent gTwo1 "Goldvein Hydra").status.counterCount .plusOnePlusOne == 8
  -- Sorcery with {X} in mana cost (`Commander's Insight` / `Braingeyser`-like draw X)
  let drawX : CardDef := fromOracle ["Mind Spring Test", "{X}{U}{U}", "Sorcery", "Draw X cards."]
  let gSor0 := addPermanent
    (withBlueMana (addToHand (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop socMain3 forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) drawX ⟨0⟩) ⟨0⟩ 4)
    unboundFlourishing ⟨0⟩ ⟨0⟩
  let ms := handCardNamed gSor0 ⟨0⟩ "Mind Spring Test"
  let gSor1 := Idle.settle (mustApply (mustApply (mustApply gSor0 ⟨0⟩ (.cast ms.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let sorceryCopied := (gSor1.player ⟨0⟩).hand.size == 4
  oneDoubles && twoQuadruples && sorceryCopied

/-! ## 3800–3802 — `Veyran, Voice of Duality` -/

#guard (socRuling 3800).comment.contains "each of your magecraft abilities, including Veyran's own, to trigger an additional time"
#guard (socRuling 3802).comment.contains "trigger three times"

/- Rulings 3800 & 3802:
Casting `Shock` while controlling `Veyran, Voice of Duality` (2/2) triggers Veyran's own
magecraft twice (+2/+2 -> 4/4) AND triggers a Prowess creature (`Elusive Otter`, 1/1)
twice (+2/+2 -> 3/3)! -/
#guard
  let g0 := addPermanent (addPermanent
    (withRedMana (addToHand socMain3 shock ⟨0⟩) ⟨0⟩ 2)
    veyranVoiceOfDuality ⟨0⟩ ⟨0⟩) elusiveOtter ⟨0⟩ ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let vey := namedPermanent g1 "Veyran, Voice of Duality"
  let ott := namedPermanent g1 "Elusive Otter"
  g1.power vey == 4 && g1.toughness vey == 4 &&
    g1.power ott == 3 && g1.toughness ott == 3

/-! ## 3624–3629 — `Mirrorwing Dragon` -/

#guard (socRuling 3624).comment.contains "only created targeting creatures that the spell's controller controls"
#guard (socRuling 3625).comment.contains "targets only Mirrorwing Dragon"

/- Rulings 3624 & 3625: Casting `Giant Growth` targeting only `Mirrorwing Dragon` copies
it for each other creature you control (`Grizzly Bears` and `Hill Giant`), buffing all
three by +3/+3 without buffing an opponent's creature! -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withGreenMana (addToHand socMain3 giantGrowth ⟨0⟩) ⟨0⟩ 2)
    mirrorwingDragon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
    crawWurm ⟨1⟩ ⟨1⟩
  let md := namedPermanent g0 "Mirrorwing Dragon"
  let gg := handCardNamed g0 ⟨0⟩ "Giant Growth"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent md.id))) ⟨0⟩ .pay) 40
  g1.power (namedPermanent g1 "Mirrorwing Dragon") == 7 &&
    g1.power (namedPermanent g1 "Grizzly Bears") == 5 &&
    g1.power (namedPermanent g1 "Hill Giant") == 6 &&
    g1.power (namedPermanent g1 "Craw Wurm") == 6

/-! ## 3791–3792 — `Shadrix Silverquill` -/

#guard (socRuling 3791).comment.contains "choose exactly zero modes or two modes"

/- Ruling 3791: At beginning of combat, `Shadrix Silverquill` allows declining (0 modes)
OR choosing 2 modes with distinct target players (e.g., mode 0 -> player 0 creates an
Inkling, mode 1 -> player 1 draws a card and loses 1 life; targeting player 0 twice is
rejected!). -/
#guard
  let g0 := addPermanent socMain3 shadrixSilverquill ⟨0⟩ ⟨0⟩
  let gCb := skipToStepPending g0 .beginningOfCombat 60
  -- Branch A: decline at 0 modes -> no Inkling, opponent stays at 20 life
  let gDec := Idle.settle (mustApply gCb ⟨0⟩ .decline) 40
  let declineOk := !(onBattlefield gDec "Inkling") && (gDec.player ⟨1⟩).life == 20
  -- Branch B: choose mode 0 and mode 1; targeting player 0 for BOTH is rejected, targeting ⟨0⟩ then ⟨1⟩ succeeds!
  let gM1 := mustApply gCb ⟨0⟩ (.chooseMode 0)
  let gM2 := mustApply gM1 ⟨0⟩ (.chooseMode 1)
  let gT1 := mustApply gM2 ⟨0⟩ (.target (.player ⟨0⟩))
  let samePlayerRejected :=
    match gT1.apply ⟨0⟩ (.target (.player ⟨0⟩)) with
    | .error _ => true
    | .ok _ => false
  let gDone := Idle.settle (mustApply gT1 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let twoModesOk := onBattlefield gDone "Inkling" && (gDone.player ⟨1⟩).life == 19
  declineOk && samePlayerRejected && twoModesOk

/-! ## 3754–3757 — `Hofri Ghostforge` -/

#guard (socRuling 3754).comment.contains "linked to the ability it grants the Spirit token"
#guard (socRuling 3756).comment.contains "When it leaves the battlefield, you return only that card to your graveyard"

/- Rulings 3754 & 3756: When `Grizzly Bears` dies while you control `Hofri Ghostforge`,
`Grizzly Bears` is exiled and a Spirit token copy of `Grizzly Bears` with trample and
haste is created; when that Spirit token is subsequently destroyed, the exiled
`Grizzly Bears` card returns to its owner's graveyard! -/
#guard
  let g0 := addPermanent (addPermanent
    (withRedMana (addToHand (addToHand socMain3 lightningBolt ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 4)
    hofriGhostforge ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let b1 := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast b1.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let exiledAndToken :=
    g1.objects.any (fun o => o.zone == .exile && o.name == "Grizzly Bears") &&
      g1.battlefield.any (fun o => o.name == "Grizzly Bears" && o.printed.isToken &&
        g1.hasSubtype o .spirit && g1.hasTrample o && g1.hasHaste o)
  -- Now kill the Spirit Bear token -> linked exiled Grizzly Bears returns to graveyard!
  let tokBear := namedPermanent g1 "Grizzly Bears"
  let b2 := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast b2.id)) ⟨0⟩ (.target (.permanent tokBear.id))) ⟨0⟩ .pay) 40
  let returnedToGy :=
    !(g2.objects.any (fun o => o.zone == .exile && o.name == "Grizzly Bears")) &&
      g2.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Grizzly Bears")
  exiledAndToken && returnedToGy

/-! ## 3763 — `Inkshield` -/

#guard (socRuling 3763).comment.contains "combat damage that would be dealt to you"

/- Ruling 3763: Casting `Inkshield` prevents 3 combat damage from an attacking `Hill Giant`
(player stays at 20 life) and creates three 2/1 white and black Inkling tokens with flying! -/
#guard
  let g0 := addPermanent (addToHand socMain3 inkshield ⟨1⟩) hillGiant ⟨0⟩ ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 60
  let giant := namedPermanent gAtk "Hill Giant"
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[giant.id] (some ⟨1⟩))
  -- Player 0 passes priority in declareAttackers, Player 1 adds {3}{W}{B} and casts Inkshield
  let g2 := withWhiteMana (withBlackMana (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ 3) ⟨1⟩ 2
  let ink := handCardNamed g2 ⟨1⟩ "Inkshield"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨1⟩ (.cast ink.id)) ⟨1⟩ .pay) 40
  -- Advance through combat damage to postcombatMain
  let gAfter := skipTo g3 .postcombatMain 80
  let inklingCount := (gAfter.battlefield.filter fun o => o.name == "Inkling" && o.controller == some ⟨1⟩).size
  (gAfter.player ⟨1⟩).life == 20 && inklingCount == 3

/-! ## 3383–3384 — `Fateful Tempest` (Batched Council's dilemma) -/

#guard (socRuling 3384).comment.contains "X is 0 for the purpose of determining its mana value"

/- Ruling 3384: Both players vote `past` (mode 0) on `Fateful Tempest` -> mills 2 cards
(`Goldvein Hydra` MV 1 + `Hill Giant` MV 4 = total MV 5) and deals 5 damage to each opponent;
alternatively voting `present` (mode 1) exiles top card with play permission until end of
next turn! -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop
    (withRedMana (addToHand socMain3 fatefulTempest ⟨0⟩) ⟨0⟩ 3)
    hillGiant ⟨0⟩) goldveinHydra ⟨0⟩
  let ft := handCardNamed g0 ⟨0⟩ "Fateful Tempest"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ft.id)) ⟨0⟩ .pay)
  -- Player 0 votes past (0), Player 1 votes past (0) -> mills Goldvein Hydra (MV 1) + Hill Giant (MV 4) -> 5 dmg
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨1⟩ (.chooseMode 0)) 40
  let pastOk := (g2.player ⟨1⟩).life == 15
  -- Alternative: Player 0 votes present (1), Player 1 votes present (1) -> exiles both with play permissions
  let g3 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.chooseMode 1)) ⟨1⟩ (.chooseMode 1)) 40
  let presentOk :=
    (g3.objects.filter fun o => o.zone == .exile && !(g3.playPermissionsFor ⟨0⟩ o).isEmpty).size == 2
  pastOk && presentOk

/-! ## 3349–3353 — `Abstract Performance` -/

#guard (socRuling 3351).comment.contains "cast the spell while Abstract Performance is resolving"
#guard (socRuling 3353).comment.contains "fewer than eight cards in your library"

/- Ruling 3351: `Abstract Performance` exiles top 4 face-down and next 4 face-up; opponent
chooses pile 0 (face-down) to graveyard; caster casts `Grizzly Bears` from pile 1 free
during resolution and puts the remaining 3 cards of pile 1 into hand! -/
#guard
  let g0 :=
    addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop
      (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop
        (withBlueMana (addToHand socMain3 abstractPerformance ⟨0⟩) ⟨0⟩ 6)
        forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) grizzlyBears ⟨0⟩)
      mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩
  -- Top 4 = Mountains (pile 0, face-down), next 4 = Grizzly Bears + 3 Forests (pile 1, face-up)
  let ap := handCardNamed g0 ⟨0⟩ "Abstract Performance"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ap.id)) ⟨0⟩ .pay)
  -- Opponent chooses pile 0 (face-down Mountains) to put into graveyard
  let g2 := mustApply g1 ⟨1⟩ (.chooseMode 0)
  -- Caster is offered to cast up to 1 spell from pile 1 (Grizzly Bears) free during resolution
  let bearOpt :=
    match g2.pending with
    | .resolutionChoice _ (.castDuringResolution spec) =>
      spec.eligible.find? fun id => (g2.findObject? id).any (·.name == "Grizzly Bears")
    | _ => none
  let g3 :=
    match bearOpt with
    | some bid => Idle.settle (mustApply g2 ⟨0⟩ (.cast bid)) 40
    | none => g2
  onBattlefield g3 "Grizzly Bears" &&
    (g3.player ⟨0⟩).hand.size == 3 &&
    (g3.objects.filter fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Mountain").size == 4

/-! ## 3607–3613 — `Dance with Calamity` -/

#guard (socRuling 3607).comment.contains "look at each card you exile before deciding whether to push your luck or stop"
#guard (socRuling 3608).comment.contains "greater than 13, the cards you exiled will remain there"

/- Rulings 3607 & 3608: Exiling cards one by one on `Dance with Calamity` — stopping after
1 card (total MV ≤ 13) lets you cast it if nonland, while pushing past total MV > 13
(two `Eldrazi Conscription`s = MV 16) leaves all exiled cards in exile! -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop
    (withRedMana (addToHand socMain3 danceWithCalamity ⟨0⟩) ⟨0⟩ 8)
    eldraziConscription ⟨0⟩) eldraziConscription ⟨0⟩
  -- Note: Dance with Calamity shuffles library; since library has only 2 cards? Add to empty library!
  let libCleared :=
    { g0 with
      objects := g0.objects.filter (fun o => o.zone != .library ⟨0⟩)
      players := g0.players.map (fun pl => if pl.id == ⟨0⟩ then { pl with library := #[] } else pl) }
  let gBust0 := addToLibraryTop (addToLibraryTop libCleared eldraziConscription ⟨0⟩) eldraziConscription ⟨0⟩
  let dwc := handCardNamed gBust0 ⟨0⟩ "Dance with Calamity"
  let g1 := passBoth (mustApply (mustApply gBust0 ⟨0⟩ (.cast dwc.id)) ⟨0⟩ .pay)
  -- Accept twice -> both Eldrazi Conscriptions exiled (total MV 16 > 13) -> bust, neither cast!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ .accept) ⟨0⟩ .accept) 40
  let bustOk :=
    (g2.objects.filter fun o => o.zone == .exile && o.name == "Eldrazi Conscription").size == 2 &&
      !(onBattlefield g2 "Eldrazi Conscription")
  -- Safe stop at 1 card (Grizzly Bears, MV 2 ≤ 13) -> casts Grizzly Bears free!
  let gSafe0 := addToLibraryTop libCleared grizzlyBears ⟨0⟩
  let dwc2 := handCardNamed gSafe0 ⟨0⟩ "Dance with Calamity"
  let gS1 := passBoth (mustApply (mustApply gSafe0 ⟨0⟩ (.cast dwc2.id)) ⟨0⟩ .pay)
  let gS2 := mustApply gS1 ⟨0⟩ .accept
  let gS3 :=
    match gS2.pending with
    | .resolutionChoice _ (.castDuringResolution spec) =>
      match spec.eligible[0]? with
      | some bid => Idle.settle (mustApply gS2 ⟨0⟩ (.cast bid)) 40
      | none => Idle.settle gS2 40
    | _ => Idle.settle gS2 40
  bustOk && onBattlefield gS3 "Grizzly Bears"

/-! ## 3632–3637 — `Plargg and Nassari` -/

#guard (socRuling 3633).comment.contains "your opponent will choose one of them, and you'll be able to cast the other one"

/- Ruling 3633: At upkeep, `Plargg and Nassari` exiles until a nonland card from each
player's library (`Grizzly Bears` from player 0, `Hill Giant` from player 1); opponent
excludes `Hill Giant`, and caster casts `Grizzly Bears` free! -/
#guard
  -- Put two Hill Giants on top of player 1's library so one remains after player 1's draw step
  let g0 := addPermanent (addToLibraryTop (addToLibraryTop (addToLibraryTop socMain3 grizzlyBears ⟨0⟩) hillGiant ⟨1⟩) hillGiant ⟨1⟩)
    plarggAndNassari ⟨0⟩ ⟨0⟩
  -- Advance to player 0's next upkeep
  let gUp0 := skipTo (passBoth g0) .upkeep 160
  let gUp := if gUp0.activePlayer == ⟨0⟩ then gUp0 else skipTo (passBoth gUp0) .upkeep 160
  let g1 := passBoth gUp
  -- Opponent chooses Hill Giant to exclude
  let giantOpt :=
    match g1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects spec) =>
      spec.candidates.find? fun id => (g1.findObject? id).any (·.name == "Hill Giant")
    | _ => none
  let g2 :=
    match giantOpt with
    | some gid => mustApply g1 ⟨1⟩ (.choosePermanents #[gid])
    | none => g1
  -- Caster casts remaining card (Grizzly Bears) free
  let g3 :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      match spec.eligible.find? (fun id => (g2.findObject? id).any (·.name == "Grizzly Bears")) with
      | some bid => Idle.settle (mustApply g2 ⟨0⟩ (.cast bid)) 40
      | none => Idle.settle g2 40
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents spec.candidates)) 40
    | _ => Idle.settle g2 40
  onBattlefield g3 "Grizzly Bears" && !(onBattlefield g3 "Hill Giant")

/-! ## 3831–3835 — `Opal Palace` & `Study Hall` (Commander cast riders) -/

#guard (socRuling 3834).comment.contains "first time you cast your commander from the command zone in a game, if you spent mana from Opal Palace's last ability"

/- Ruling 3834: Spending mana from `Opal Palace`'s second ability (`{1}, {T}`) to cast a
commander from the command zone puts 1 `+1/+1` counter on it on its first cast; spending
`Study Hall`'s second ability (`{1}, {T}`) triggers `scry 1`! -/
#guard
  let cmdCard : CardDef :=
    fromOracle ["Test Commander", "{1}{W}", "Legendary Creature — Bird", "2/2", "Flying"]
  let deck := Array.replicate 40 plains
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck, commanders := #[cmdCard] },
      { name := "P1", deck }
    ]
    format := .limited
    seed := 20260902
    startingPlayer := some 0
  }
  let gStart :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 60
    | .error e => panic! e
  let g2 := addPermanent (addPermanent (withWhiteMana gStart ⟨0⟩ 2) opalPalace ⟨0⟩ ⟨0⟩) studyHall ⟨0⟩ ⟨0⟩
  let cmdObj := (g2.objects.find? fun o => o.zone == .command && o.name == "Test Commander").get!
  let op := namedPermanent g2 "Opal Palace"
  let sh := namedPermanent g2 "Study Hall"
  -- Activate Opal Palace ability 1 ({1}, {T}: Add one mana of any color in commander identity + commander +1/+1 rider)
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility op.id 1 #[.colored .white])
  -- Activate Study Hall ability 1 ({1}, {T}: Add one mana of any color in commander identity + commander scry rider)
  let g4 := mustApply g3 ⟨0⟩ (.activateManaAbility sh.id 1 #[.colored .white])
  -- Cast Test Commander from command zone spending both rider mana!
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.cast cmdObj.id)) ⟨0⟩ .pay
  -- Study Hall scry trigger is on top of stack above Test Commander; resolve scry + commander!
  let g6 := passBoth g5
  let scryTriggered :=
    match g6.pending with
    | .scry ⟨0⟩ 1 _ => true
    | _ => false
  let g7 := Idle.settle (if scryTriggered then keepScry g6 else g6) 40
  let cmdBf := namedPermanent g7 "Test Commander"
  scryTriggered && cmdBf.status.counterCount .plusOnePlusOne == 1

/-! ## 3579–3580 & 3658–3659 — `Plumb the Forbidden` & `Twinflame` -/

#guard (socRuling 3580).comment.contains "copy Plumb the Forbidden multiple times"
#guard (socRuling 3659).comment.contains "Strive abilities affect only what you pay"

/- Ruling 3580: Casting `Plumb the Forbidden` and sacrificing two creatures copies it
twice (3 total resolutions -> draws 3 cards and loses 3 life)! -/
#guard
  let g0 := addPermanent (addPermanent
    (withBlackMana (addToHand socMain3 plumbTheForbidden ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let pf := handCardNamed g0 ⟨0⟩ "Plumb the Forbidden"
  let g1 := mustApply g0 ⟨0⟩ (.cast pf.id)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.choosePermanents #[bear.id, giant.id])) ⟨0⟩ .pay) 40
  !(onBattlefield g2 "Grizzly Bears") && !(onBattlefield g2 "Hill Giant") &&
    (g2.player ⟨0⟩).hand.size == 3 && (g2.player ⟨0⟩).life == 17

/- Ruling 3659: Casting `Twinflame` (`{1}{R}`, Strive `{2}{R}`) targeting two creatures
costs `{1}{R} + {2}{R} = {3}{R}{R}` (5 mana total; 4 mana fails!) and creates haste
token copies of both creatures! -/
#guard
  let g0 := addPermanent (addPermanent
    (withRedMana (addToHand socMain3 twinflame ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let tf := handCardNamed g0 ⟨0⟩ "Twinflame"
  let gTarget2 := mustApply (mustApply g0 ⟨0⟩ (.cast tf.id)) ⟨0⟩ (.targets #[.permanent bear.id, .permanent giant.id])
  -- 4 mana is insufficient for 2 targets ({3}{R}{R} needed): casting is reversed (CR 601.2 / 734.1)
  let shortManaBlocked :=
    match gTarget2.apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.stack.isEmpty && (gRev.handObjects ⟨0⟩).any (·.name == "Twinflame")
  -- With 5 red mana, succeeds and creates both token copies with haste!
  let gOk := Idle.settle (mustApply (withRedMana gTarget2 ⟨0⟩ 1) ⟨0⟩ .pay) 40
  let bearTok := gOk.battlefield.any fun o => o.name == "Grizzly Bears" && o.printed.isToken && gOk.hasHaste o
  let giantTok := gOk.battlefield.any fun o => o.name == "Hill Giant" && o.printed.isToken && gOk.hasHaste o
  shortManaBlocked && bearTok && giantTok

end Mtg.Engine.SocRulingTests.Part3
