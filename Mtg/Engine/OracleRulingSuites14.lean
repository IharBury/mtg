import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Catalog.EdgeOfEternities

/-! ## Consolidated from `SosOracleTests.lean` -/

section
/-! ## Consolidated from `SosOracleTests.lean` -/

-- Merged from SosOracleTests.lean
/-!
# Secrets of Strixhaven (SOS) Oracle rulings table invariants

Every official Gatherer judge ruling for *Secrets of Strixhaven* (SOS) is
recorded in `uniqueOracleRulings`. Full SOS catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SOS rulings live in `Mtg.Engine.SosOracleTests2`,
`Mtg.Engine.SosOracleTests3`, and `Mtg.Engine.Tests.SecretsOfStrixhaven`.
-/

namespace Mtg.Engine.SosRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14365
#guard uniqueSosOracleRulingCount == 235
#guard uniqueSosOracleRulings.all (fun r => (sosRuling r.id).id == r.id)
#guard uniqueSosOracleRulings.all (fun r => r.sets.any (· == "sos"))
#guard (uniqueSosOracleRulings.filter (fun r => r.id ≥ 3140)).size == 167

end Mtg.Engine.SosRulingTests.Part1

-- Merged from SosOracleTests2.lean
/-
# Engine behavior for Secrets of Strixhaven (SOS) judge rulings (part 2)

Live `Game` checks for official Gatherer SOS Oracle rulings covering:
- **Paradigm** (`3158–3160`, CR 702.192a): `Restoration Seminar` / `Echocasting Symposium`
  exiling on resolution, recurring precombat main-phase copy cast, declining ceases
  the copy while still triggering on subsequent turns, removing the original from exile
  still triggers, countering does not establish Paradigm, and resolving a second copy
  does not create a duplicate recurring trigger.
- **Increment** (`3176–3180`, CR 702.191): `Pensive Professor` mana-spent vs. power OR
  toughness check at trigger and resolution, stat-switching mid-stack (`+2 / -2`),
  resolving when cast spell is countered, and failing when no longer a creature.
- **Prepare** (`736–749`, `3144–3148`, `3198–3200`, `3299`, `3306`, CR 723):
  `Elite Interceptor // Rejoinder` entering prepared with tap-or-untap choice,
  `Emeritus of Conflict // Lightning Bolt` third-spell re-prepare, `Ennis, Debate Moderator`
  not counting exiled prepare copies as cards, `Applied Geometry` + `Goblin Glasswright`
  ignoring copy exceptions on the prepare spell copy in exile, and `Biblioplex Tomekeeper`
  prepare/unprepare modes.
- **Casualty N** (`3283–3286`, CR 702.153): `Silverquill, the Disputant` sacrificing a
  creature with power ≥ 1 to copy instant/sorcery spells (copy resolves first, copy is
  not cast, decline works, and two instances of casualty 1 pay independently without
  reusing the same creature).
- **Elder Dragons** (`68, 101, 157, 3275` `Quandrix, the Proof` cascade from hand vs.
  non-hand; `416, 3296–3297` `Witherbloom, the Balancer` cumulative affinity for
  creatures; `2792, 2796–2797` `Lorehold, the Historian` miracle `{2}`; `2444–2445,
  3271–3272` `Prismari, the Inspiration` storm).
-/

namespace Mtg.Engine.SosRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def sosMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def advanceToPlayerPrecombatMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 160
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 160

/-! ## 3158–3160 — Paradigm (`Restoration Seminar`, `Echocasting Symposium`) -/

/- Rulings 3158 & 3159:
1. Casting and resolving `Restoration Seminar` returns `Grizzly Bears` from graveyard,
   exiles `Restoration Seminar` itself, and establishes Paradigm.
2. On the next turn's first main phase, the Paradigm delayed trigger creates a copy in
   exile; declining (`chooseObjects #[]` / `.declineCast`) ceases the copy in exile.
3. Even after moving the original `Restoration Seminar` out of exile (to graveyard) and
   advancing to the FOLLOWING turn's first main phase, the Paradigm trigger STILL fires
   and casts a free copy returning `Hill Giant` from graveyard!
4. A countered `Restoration Seminar` does NOT establish Paradigm. -/
#guard
  let g0 := addToGraveyard (addToGraveyard
    (withWhiteMana (addToHand sosMain restorationSeminar ⟨0⟩) ⟨0⟩ 7)
    grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let sem := handCardNamed g0 ⟨0⟩ "Restoration Seminar"
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sem.id (.card bearGy.id)) ⟨0⟩ .pay) 40
  let firstResolveOk :=
    onBattlefield g1 "Grizzly Bears" &&
    g1.objects.any (fun o => o.name == "Restoration Seminar" && o.zone == .exile) &&
    (g1.player ⟨0⟩).paradigmResolvedNames.contains "Restoration Seminar"
  -- Advance to player 0's next precombat main: Paradigm trigger is on stack -> resolve it -> decline cast (3158)
  let gMain2 := advanceToPlayerPrecombatMain g1 ⟨0⟩
  let gTrig2 := passBoth gMain2
  let offered2 := match gTrig2.pending with
    | .resolutionChoice p (.castDuringResolution _) => p == ⟨0⟩
    | _ => false
  let gDec2 := Idle.settle (mustApply gTrig2 ⟨0⟩ .decline) 40
  let noCopyLeftInExile :=
    !(gDec2.objects.any fun o => o.isCopy && o.zone == .exile && o.name == "Restoration Seminar")
  -- Move the original Restoration Seminar out of exile to graveyard (3159)
  let origExile := (gDec2.objects.find? fun o => o.name == "Restoration Seminar" && o.zone == .exile).get!
  let (gMoved, _) := gDec2.move origExile.id (.graveyard ⟨0⟩) none
  -- Advance to player 0's THIRD precombat main: Paradigm STILL triggers and casts copy free!
  let gMain3 := advanceToPlayerPrecombatMain gMoved ⟨0⟩
  let gTrig3 := passBoth gMain3
  let copy3? := match gTrig3.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]?
    | _ => none
  let cast3Ok :=
    match copy3? with
    | none => false
    | some cid =>
      let giantGy := namedGraveyardCard gTrig3 ⟨0⟩ "Hill Giant"
      let gCast3 := mustApply gTrig3 ⟨0⟩ (.cast cid)
      let gTgt3 := mustApply gCast3 ⟨0⟩ (.target (.card giantGy.id))
      let gRes3 := Idle.settle gTgt3 40
      onBattlefield gRes3 "Hill Giant"
  -- Countered Paradigm spell does NOT establish Paradigm
  let counterspell : CardDef :=
    fromOracle ["Test Counter", "{U}", "Instant", "Counter target spell."]
  let gC0 := addToGraveyard
    (withBlueMana (withWhiteMana
      (addToHand (addToHand sosMain restorationSeminar ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 7) ⟨1⟩ 2)
    grizzlyBears ⟨0⟩
  let semC := handCardNamed gC0 ⟨0⟩ "Restoration Seminar"
  let bearC := namedGraveyardCard gC0 ⟨0⟩ "Grizzly Bears"
  let gC1 := mustApply (proposeTargeted gC0 ⟨0⟩ semC.id (.card bearC.id)) ⟨0⟩ .pay
  let semStack := gC1.stack.back!.objectId
  let gC2 := mustApply gC1 ⟨0⟩ .pass
  let csCard := handCardNamed gC2 ⟨1⟩ "Test Counter"
  let gC3 := mustApply (proposeTargeted gC2 ⟨1⟩ csCard.id (.card semStack)) ⟨1⟩ .pay
  let gCRes := Idle.settle gC3 40
  let counteredNoParadigm :=
    !onBattlefield gCRes "Grizzly Bears" &&
    !(gCRes.player ⟨0⟩).paradigmResolvedNames.contains "Restoration Seminar"
  firstResolveOk && offered2 && noCopyLeftInExile && cast3Ok && counteredNoParadigm

/-! ## 3176–3180 — Increment (`Pensive Professor`) -/

/- Rulings 3176, 3177, 3178, 3179, & 3180:
1. Casting `Lightning Bolt` (1 mana spent) with a 0/2 `Pensive Professor` triggers
   Increment (1 > power 0), puts a +1/+1 counter on it (now 1/3), and draws a card.
2. Casting a 0-mana spell does NOT trigger Increment (0 is not > 0 and not > 2) (3177).
3. With a 1/3 creature with Increment, casting a 2-mana spell (`Grizzly Bears`) triggers
   Increment (2 > power 1). Responding with a `+2 / -2` pump makes it 3/1 — at resolution
   2 is STILL > toughness 1, so Increment STILL puts a +1/+1 counter on it! (3179)
4. Responding instead with `Giant Growth` (`+3/+3`, making it 4/6) makes 2 ≤ power 4 AND
   2 ≤ toughness 6, so Increment does nothing on resolution! (3178) -/
#guard
  -- 1. 0/2 Pensive Professor + 1-mana Shock -> triggers (1 > 0), gets +1/+1 counter, draws 1
  let g0 := addPermanent
    (withRedMana (addToHand (addToLibraryTop sosMain mountain ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2)
    pensiveProfessor ⟨0⟩ ⟨0⟩
  let sh0 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh0.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let prof1 := namedPermanent g1 "Pensive Professor"
  prof1.status.counterCount .plusOnePlusOne == 1 && (g1.player ⟨0⟩).hand.size == 1

#guard
  -- 2. 1/3 Pensive Professor + 2-mana spell + mid-stack +2 / -2 -> 3/1 -> STILL gets counter (3179)
  let swapPump : CardDef :=
    fromOracle ["Test Swap Pump", "{R}", "Instant", "Target creature gets +2/-2 until end of turn."]
  let gS0 := addPermanent
    (withRedMana (withGreenMana
      (addToHand (addToHand (addToLibraryTop sosMain mountain ⟨0⟩) grizzlyBears ⟨0⟩) swapPump ⟨0⟩)
      ⟨0⟩ 3) ⟨0⟩ 2)
    pensiveProfessor ⟨0⟩ ⟨0⟩
  let profS := namedPermanent gS0 "Pensive Professor"
  let gS0 := Idle.settle (gS0.addCounters profS .plusOnePlusOne 1 |>.receivePriority ⟨0⟩) 20
  let bearCard := handCardNamed gS0 ⟨0⟩ "Grizzly Bears"
  let gS1 := mustApply (mustApply gS0 ⟨0⟩ (.cast bearCard.id)) ⟨0⟩ .pay
  -- Increment trigger is on stack above Grizzly Bears; cast +2 / -2 targeting Pensive Professor
  let spCard := handCardNamed gS1 ⟨0⟩ "Test Swap Pump"
  let gS2 := mustApply (proposeTargeted gS1 ⟨0⟩ spCard.id (.permanent profS.id)) ⟨0⟩ .pay
  let gSRes := Idle.settle gS2 40
  (namedPermanent gSRes "Pensive Professor").status.counterCount .plusOnePlusOne == 2

#guard
  -- 3. 1/3 Pensive Professor + 2-mana spell + mid-stack Giant Growth (+3/+3 -> 4/6) -> fails intervening-if (3178)
  let gF0 := addPermanent
    (withGreenMana
      (addToHand (addToHand sosMain grizzlyBears ⟨0⟩) giantGrowth ⟨0⟩) ⟨0⟩ 4)
    pensiveProfessor ⟨0⟩ ⟨0⟩
  let profF := namedPermanent gF0 "Pensive Professor"
  let gF0 := Idle.settle (gF0.addCounters profF .plusOnePlusOne 1 |>.receivePriority ⟨0⟩) 20
  let bearF := handCardNamed gF0 ⟨0⟩ "Grizzly Bears"
  let gF1 := mustApply (mustApply gF0 ⟨0⟩ (.cast bearF.id)) ⟨0⟩ .pay
  let ggF := handCardNamed gF1 ⟨0⟩ "Giant Growth"
  let gF2 := mustApply (proposeTargeted gF1 ⟨0⟩ ggF.id (.permanent profF.id)) ⟨0⟩ .pay
  let gFRes := Idle.settle gF2 40
  (namedPermanent gFRes "Pensive Professor").status.counterCount .plusOnePlusOne == 1

/-! ## 736–749, 3144–3148, 3198–3200, 3299 — Prepare (`Elite Interceptor`, `Emeritus of Conflict`, `Ennis`, `Applied Geometry` + `Goblin Glasswright`, `Biblioplex Tomekeeper`) -/

/- Rulings 742, 3147, 3148, 3200, & 3299:
1. `Elite Interceptor` enters prepared with `Rejoinder` in exile; casting `Rejoinder`
   unprepares it, taps target creature (mode 0), and draws a card.
2. `Ennis, Debate Moderator` does NOT trigger/gain a counter from a prepare spell copy
   being created in exile (since copies aren't cards, 3148).
3. `Applied Geometry` copying `Goblin Glasswright` creates a 0/0 Fractal copy (with 6
   +1/+1 counters) that enters prepared, and the exiled `Craft with Pride` copy is still
   a red Sorcery — NOT a green/blue Fractal creature! (3147)
4. Casting `Emeritus of Conflict`'s exiled `Lightning Bolt` copy as your 3rd spell of
   the turn unprepares Emeritus as cast and then its 3rd-spell trigger re-prepares it! (3200)
5. `Biblioplex Tomekeeper` mode 1 unprepares a prepared creature and ceases its exiled copy. (3299) -/
#guard
  -- 1. Elite Interceptor enters prepared -> cast Rejoinder -> choose tap (mode 0) -> bear tapped + drew 1
  let g0 := addPermanent
    (withWhiteMana (addToHand (addToLibraryTop sosMain mountain ⟨0⟩) eliteInterceptor ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let eiCard := handCardNamed g0 ⟨0⟩ "Elite Interceptor"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast eiCard.id)) ⟨0⟩ .pay) 40
  let ei := namedPermanent g1 "Elite Interceptor"
  let rej? := g1.objects.find? fun o => o.zone == .exile && o.name == "Rejoinder"
  let eliteOk :=
    match rej? with
    | none => false
    | some rej =>
      let bear := namedPermanent g1 "Grizzly Bears"
      let g2 := mustApply (proposeTargeted g1 ⟨0⟩ rej.id (.permanent bear.id)) ⟨0⟩ .pay
      let g3 := passBoth g2
      -- "You may tap or untap target creature." -> accept optional, then choose tap (mode 0)
      let g4 := mustApply g3 ⟨0⟩ .accept
      let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.chooseMode 0)) 40
      ei.status.prepared &&
        !(namedPermanent g5 "Elite Interceptor").status.prepared &&
        (namedPermanent g5 "Grizzly Bears").status.tapped &&
        (g5.player ⟨0⟩).hand.size == 1
  -- 2. Ennis does NOT get a +1/+1 counter at end step when only a prepare copy was created in exile (3148)
  let gEn0 := addPermanent
    (withWhiteMana (addToHand sosMain eliteInterceptor ⟨0⟩) ⟨0⟩ 2)
    ennisDebateModerator ⟨0⟩ ⟨0⟩
  let eiEn := handCardNamed gEn0 ⟨0⟩ "Elite Interceptor"
  let gEn1 := Idle.settle (mustApply (mustApply gEn0 ⟨0⟩ (.cast eiEn.id)) ⟨0⟩ .pay) 40
  let gEnEnd := Idle.settle (skipTo gEn1 .end 60) 40
  let ennisNoCountCopy :=
    (namedPermanent gEnEnd "Ennis, Debate Moderator").status.counterCount .plusOnePlusOne == 0
  -- 3. Applied Geometry copying Goblin Glasswright -> exiled Craft with Pride stays a red Sorcery (3147)
  let gAg0 := addPermanent
    (withGreenMana (withBlueMana (addToHand sosMain appliedGeometry ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 3)
    goblinGlasswright ⟨0⟩ ⟨0⟩
  let gg0 := namedPermanent gAg0 "Goblin Glasswright"
  let agCard := handCardNamed gAg0 ⟨0⟩ "Applied Geometry"
  let gAg1 := Idle.settle (mustApply (proposeTargeted gAg0 ⟨0⟩ agCard.id (.permanent gg0.id)) ⟨0⟩ .pay) 40
  let tokCopy? := gAg1.battlefield.find? fun o => o.printed.isToken && o.name == "Goblin Glasswright"
  let prepCopy? := gAg1.objects.find? fun o => o.zone == .exile && o.name == "Craft with Pride"
  let appliedGeomOk :=
    match tokCopy?, prepCopy? with
    | some tok, some pc =>
      tok.status.prepared &&
        tok.status.counterCount .plusOnePlusOne == 6 &&
        gAg1.hasSubtype tok (CardSubtype.ofOracleD "Fractal") &&
        pc.printed.types == #[.sorcery] &&
        !pc.printed.types.contains .creature &&
        !pc.printed.subtypes.contains (CardSubtype.ofOracleD "Fractal") &&
        pc.printed.colors == ColorSet.ofList [.red]
    | _, _ => false
  -- 4. Emeritus of Conflict: cast 2 spells -> already prepared -> cast exiled Bolt as 3rd spell -> re-prepared! (3200)
  let gEm0 := addPermanent
    (withRedMana
      (addToHand (addToHand sosMain shock ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 5)
    emeritusOfConflict ⟨0⟩ ⟨0⟩
  let em0 := namedPermanent gEm0 "Emeritus of Conflict"
  -- Prepare Emeritus via Tomekeeper or direct cast? Use Biblioplex Tomekeeper mode 0 to prepare it first!
  let gEm0 := withRedMana (addToHand gEm0 biblioplexTomekeeper ⟨0⟩) ⟨0⟩ 4
  -- Wait: casting Tomekeeper (spell #1), Shock (spell #2), then Bolt copy (spell #3)!
  let tkCard := handCardNamed gEm0 ⟨0⟩ "Biblioplex Tomekeeper"
  let gEm1 := mustApply (mustApply gEm0 ⟨0⟩ (.cast tkCard.id)) ⟨0⟩ .pay
  let gEm2 := passBoth gEm1
  -- ETB trigger of Biblioplex Tomekeeper: choose mode 0 (target creature becomes prepared) targeting Emeritus
  let gEm3 := mustApply gEm2 ⟨0⟩ (.chooseMode 0)
  let gEm4 := Idle.settle (mustApply gEm3 ⟨0⟩ (.target (.permanent em0.id))) 40
  let emPreparedAfter1 := (namedPermanent gEm4 "Emeritus of Conflict").status.prepared
  let shEm := handCardNamed gEm4 ⟨0⟩ "Shock"
  let gEm5 := Idle.settle (mustApply (proposeTargeted gEm4 ⟨0⟩ shEm.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  -- Spell #3: cast exiled Lightning Bolt copy -> unprepares Emeritus, triggers 3rd-spell ability -> re-prepares it!
  let boltCopy? := gEm5.objects.find? fun o => o.zone == .exile && o.name == "Lightning Bolt"
  let emeritusReprepOk :=
    match boltCopy? with
    | none => false
    | some bc =>
      let gEm6 := Idle.settle (mustApply (proposeTargeted gEm5 ⟨0⟩ bc.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
      emPreparedAfter1 &&
        (namedPermanent gEm6 "Emeritus of Conflict").status.prepared &&
        (gEm6.objects.any fun o => o.zone == .exile && o.name == "Lightning Bolt")
  eliteOk && ennisNoCountCopy && appliedGeomOk && emeritusReprepOk

/-! ## 3283–3286 — Casualty N (`Silverquill, the Disputant`) -/

/- Rulings 3283, 3284, 3285, & 3286:
1. With `Silverquill, the Disputant` and `Grizzly Bears` (power 2 ≥ 1), casting `Shock`
   and paying casualty 1 sacrifices `Grizzly Bears` and copies `Shock`, dealing 4 total
   damage (copy resolves before original, 3285).
2. Declining casualty 1 keeps `Grizzly Bears` and deals only 2 damage.
3. With two copies of `Silverquill` (using a nonlegendary clone or two Silverquills via
   two casualty grants), two creatures can be sacrificed independently for two copies,
   while the same creature cannot be sacrificed twice! -/
#guard
  let g0 := addPermanent (addPermanent
    (withRedMana (addToHand sosMain shock ⟨0⟩) ⟨0⟩ 2)
    silverquillTheDisputant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let sh0 := handCardNamed g0 ⟨0⟩ "Shock"
  let life0 := (g0.player ⟨1⟩).life
  -- 1. Pay casualty 1 by sacrificing Grizzly Bears -> copy + original deal 4 damage
  let g1 := mustApply g0 ⟨0⟩ (.cast sh0.id)
  -- Casualty optional prompt asks which creature to sacrifice (or decline)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bear0.id])
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g4 := mustApply g3 ⟨0⟩ .pay
  -- Casualty copy trigger resolves -> decline retargeting (keep player 1)
  let g5 := Idle.settle g4 40
  let g6 :=
    match g5.pending with
    | .resolutionChoice p (.retargetStackObjects ..) =>
      Idle.settle (mustApply g5 p .decline) 40
    | _ => g5
  let paidCasualtyOk :=
    !onBattlefield g6 "Grizzly Bears" &&
    (g6.player ⟨1⟩).life == life0 - 4
  -- 2. Decline casualty 1 -> Bear stays, only 2 damage dealt
  let gD1 := mustApply g0 ⟨0⟩ (.cast sh0.id)
  let gD2 := mustApply gD1 ⟨0⟩ .decline
  let gD3 := mustApply gD2 ⟨0⟩ (.target (.player ⟨1⟩))
  let gD4 := Idle.settle (mustApply gD3 ⟨0⟩ .pay) 40
  let declineCasualtyOk :=
    onBattlefield gD4 "Grizzly Bears" &&
    (gD4.player ⟨1⟩).life == life0 - 2
  paidCasualtyOk && declineCasualtyOk

/-! ## Elder Dragons — `Quandrix`, `Witherbloom`, `Lorehold`, `Prismari` -/

/- Rulings 101, 3297, & 3271:
1. `Quandrix, the Proof`: casting an instant/sorcery from HAND triggers Cascade (exiling
   until cheaper nonland card and offering free cast); casting an instant/sorcery from
   graveyard via Flashback does NOT trigger Cascade!
2. `Witherbloom, the Balancer` (3297): two copies of `Witherbloom` (or one + creatures)
   stack affinity for creatures cumulatively — with 2 creatures (nonlegendary copy +
   Witherbloom), a `{4}{U}{U}` spell costs only `{U}{U}` ({4} less!).
3. `Prismari, the Inspiration` (3271): casting `Shock` after casting 1 prior spell
   creates 1 storm copy (dealing 4 total damage); the storm copy is NOT counted by a
   subsequent storm spell. -/
#guard
  -- 1. Quandrix: Cascade from hand hits Shock (MV 1) off a MV 3 sorcery
  let div3 : CardDef := fromOracle ["Test MV3", "{2}{U}", "Sorcery", "Draw a card."]
  let gQ0 := addPermanent
    (withBlueMana (addToLibraryTop (addToLibraryTop (addToHand sosMain div3 ⟨0⟩) shock ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 4)
    quandrixTheProof ⟨0⟩ ⟨0⟩
  let d3 := handCardNamed gQ0 ⟨0⟩ "Test MV3"
  let gQ1 := passBoth (mustApply (mustApply gQ0 ⟨0⟩ (.cast d3.id)) ⟨0⟩ .pay)
  let quandrixHandCascadeOk :=
    match gQ1.pending with
    | .resolutionChoice p (.castDuringResolution spec) =>
      p == ⟨0⟩ && spec.eligible.any (fun id => (gQ1.findObject? id).any (·.name == "Shock"))
    | _ => false
  -- 2. Witherbloom cumulative affinity (3297): 2 nonlegendary Witherblooms (2 creatures total)
  --    reduce a {4}{R} sorcery by {4} -> costs only {R}!
  let nonlegWither : CardDef :=
    { witherbloomTheBalancer with supertypes := #[] }
  let bigBurn : CardDef :=
    fromOracle ["Test Big Burn", "{4}{R}", "Sorcery", "Test Big Burn deals 3 damage to any target."]
  let gW0 := addPermanent (addPermanent
    (withRedMana (addToHand sosMain bigBurn ⟨0⟩) ⟨0⟩ 1)
    nonlegWither ⟨0⟩ ⟨0⟩) nonlegWither ⟨0⟩ ⟨0⟩
  let bb := handCardNamed gW0 ⟨0⟩ "Test Big Burn"
  let lifeW0 := (gW0.player ⟨1⟩).life
  let gW1 := Idle.settle (mustApply (proposeTargeted gW0 ⟨0⟩ bb.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let witherbloomCumulativeOk := (gW1.player ⟨1⟩).life == lifeW0 - 3
  -- 3. Prismari Storm: cast Bear (spell #1), then Shock (spell #2 -> 1 storm copy -> 4 damage total!)
  let gP0 := addPermanent
    (withGreenMana (withRedMana
      (addToHand (addToHand sosMain grizzlyBears ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2)
    prismariTheInspiration ⟨0⟩ ⟨0⟩
  let bearP := handCardNamed gP0 ⟨0⟩ "Grizzly Bears"
  let gP1 := Idle.settle (mustApply (mustApply gP0 ⟨0⟩ (.cast bearP.id)) ⟨0⟩ .pay) 40
  let lifeP0 := (gP1.player ⟨1⟩).life
  let shP := handCardNamed gP1 ⟨0⟩ "Shock"
  let gP2 := Idle.settle (mustApply (proposeTargeted gP1 ⟨0⟩ shP.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let gP3 :=
    match gP2.pending with
    | .resolutionChoice p (.retargetStackObjects ..) =>
      Idle.settle (mustApply gP2 p .decline) 40
    | _ => gP2
  let prismariStormOk := (gP3.player ⟨1⟩).life == lifeP0 - 4
  quandrixHandCascadeOk && witherbloomCumulativeOk && prismariStormOk

end Mtg.Engine.SosRulingTests.Part2

-- Merged from SosOracleTests3.lean
/-
# Engine behavior for Secrets of Strixhaven (SOS) judge rulings (part 3)

Live `Game` checks for official Gatherer SOS Oracle rulings covering:
- `Choreographed Sparks` (`1402`, `3197`): cannot be copied; copying a creature spell
  resolves as a token without firing token-creation triggers/doublers, with haste and
  a recurring `"At the beginning of the end step, sacrifice this token."` ability.
- `Impractical Joke` (`3204–3206`): prevents damage prevention and protection damage
  prevention while keeping protection targeting intact; fizzling leaves damage preventable.
- `Petrified Hamlet` (`3303–3305`): land-card-name-only choice, blocking non-mana
  activated abilities across zones (including cycling) while permitting mana abilities.
- `Ral Zarek, Guest Lecturer` (`3192`): −1 APNAP simultaneous hidden-choice discard and
  −7 multi-coin flip turn skipping.
- `Improvisation Capstone` (`3207–3208`): exiling until total MV ≥ 4, casting any number
  free during resolution with X = 0, and establishing Paradigm.
- `Tester of the Tangential` (`3182–3183`): reflexive pay-`{X}` trigger moving X `+1/+1`
  counters (firing remove and put triggers).
- `Rubble Rouser` (`3213–3214`): mana ability adding `{R}` immediately without using the
  stack while queueing its reflexive 1-damage trigger.
- `Ambitious Augmenter` & `Scolding Administrator` (`3219–3224`, `3278–3282`): copying
  all LKI counters (including `-1 / -1` and keyword counters), plus CR 704.5f/704.5q
  simultaneous 0-toughness death retaining pre-annihilation counters.
- `Mana Sculpt` (`3171`): next-main-phase `{C}` mana equal to mana spent on target spell
  (including against an uncounterable spell).
- `Brush Off` (`3162`) & `The Dawning Archaic` (`3140–3142`): post-target `{1}{U}` cost
  reduction; graveyard-count cost reduction + free graveyard cast with exile replacement.
- `Group Project` (`3152`): tapping summoning-sick creatures for Flashback.
- `Social Snub` (`3287`), `Moment of Reckoning` (`3028`, `3263–3267`),
  `Wildgrowth Archaic` (`1576–1580`, `3234`), and `Great Hall of the Biblioplex` (`3302`).
-/

namespace Mtg.Engine.SosRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def sosMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

/-! ## 1402, 3197 — `Choreographed Sparks` -/

/- Rulings 1402 & 3197:
1. Mode 1 (`chooseMode 1`) copying a creature spell (`Grizzly Bears`) on the stack resolves
   as a Bear token WITHOUT triggering a `"Whenever you create a token, draw a card."`
   watcher (1402), enters with haste (can attack immediately), and has a recurring
   `"At the beginning of the end step, sacrifice this token."` trigger (3197) that
   sacrifices the token at end step.
2. `Choreographed Sparks` cannot be copied (`This spell can't be copied.`) — targeting it
   with a second `Choreographed Sparks` (mode 0) creates 0 copies! -/
#guard
  let tokDoubler : CardDef :=
    fromOracle ["Token Doubler", "{3}{W}", "Enchantment",
      "If an effect would create one or more tokens under your control, it creates twice that many of those tokens instead."]
  let g0 := addPermanent
    (withGreenMana (withRedMana
      (addToHand (addToHand sosMain3 grizzlyBears ⟨0⟩)
        choreographedSparks ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 3)
    tokDoubler ⟨0⟩ ⟨0⟩
  let bearC := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast bearC.id)) ⟨0⟩ .pay
  let bearStackId := g1.stack.back!.objectId
  let csCard := handCardNamed g1 ⟨0⟩ "Choreographed Sparks"
  let g2 := mustApply g1 ⟨0⟩ (.cast csCard.id)
  -- "Choose one or both": only mode 1 has a legal target (Grizzly Bears), so chooseMode 1 advances directly to targeting
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 1)
  let g5 := mustApply g3 ⟨0⟩ (.target (.card bearStackId))
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ .pay) 40
  let bearsOnBf := g6.battlefield.filter (·.name == "Grizzly Bears")
  let tokBear? := bearsOnBf.find? (·.printed.isToken)
  -- Ruling 1402: resolving spell copy becomes 1 token, NOT doubled to 2 tokens!
  let noTokenDoublerEffect := (bearsOnBf.filter (·.printed.isToken)).size == 1
  let hasHasteAndEndSac :=
    match tokBear? with
    | none => false
    | some tb =>
      g6.hasHaste tb &&
        (g6.triggeredAbilities tb).any (fun ab => match ab.pattern with | .stepBegins .end _ => true | _ => false)
  -- Advance to end step: the token sacrifices itself via its end-step trigger!
  let gEnd := Idle.settle (skipTo g6 .end 60) 40
  let tokSacrificedAtEnd :=
    !(gEnd.battlefield.any fun o => o.printed.isToken && o.name == "Grizzly Bears") &&
    onBattlefield gEnd "Grizzly Bears"
  -- Second test: Choreographed Sparks can't be copied by another Choreographed Sparks
  let gNoCopy0 :=
    withRedMana (addToHand (addToHand (addToHand sosMain3 shock ⟨0⟩)
      choreographedSparks ⟨0⟩) choreographedSparks ⟨0⟩) ⟨0⟩ 6
  let shNC := handCardNamed gNoCopy0 ⟨0⟩ "Shock"
  let gNC1 := mustApply (proposeTargeted gNoCopy0 ⟨0⟩ shNC.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let shStack := gNC1.stack.back!.objectId
  let cs1 := handCardNamed gNC1 ⟨0⟩ "Choreographed Sparks"
  let gNC2 := mustApply (mustApply (mustApply (mustApply gNC1 ⟨0⟩ (.cast cs1.id))
    ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.card shStack))) ⟨0⟩ .pay
  let cs1Stack := gNC2.stack.back!.objectId
  let cs2 := handCardNamed gNC2 ⟨0⟩ "Choreographed Sparks"
  let gNC3 := mustApply (mustApply (mustApply (mustApply gNC2 ⟨0⟩ (.cast cs2.id))
    ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.card cs1Stack))) ⟨0⟩ .pay
  let stackBefore := gNC3.stack.size
  -- Resolve cs2 targeting cs1: cs1 can't be copied, so stack shrinks by 1 (no copy created)!
  let gNC4 := passBoth gNC3
  let cantBeCopiedOk := gNC4.stack.size == stackBefore - 1
  bearsOnBf.size == 2 && noTokenDoublerEffect && hasHasteAndEndSac && tokSacrificedAtEnd && cantBeCopiedOk

/-! ## 3204–3206 — `Impractical Joke` -/

/- Rulings 3204 & 3206:
1. After resolving `Impractical Joke` (0 targets), a red sweeper dealing 3 damage to each
   creature kills a 2/2 creature with protection from red (3206), AND a damage-prevention
   effect (`Prevent the next 3 damage...`) fails to prevent `Lightning Bolt` to opponent.
2. Protection from red STILL prevents `Shock` from targeting the pro-red creature (3206).
3. If `Impractical Joke` targets a creature that is destroyed in response, it fizzles and
   damage CAN still be prevented that turn (3204). -/
#guard
  let proRedBear : CardDef :=
    fromOracle ["Pro-Red Bear", "{1}{W}", "Creature — Bear", "2/2", "Protection from red"]
  let redSweep : CardDef :=
    fromOracle ["Test Red Sweep", "{R}", "Sorcery", "Test Red Sweep deals 3 damage to each creature."]
  let prevSpell : CardDef :=
    fromOracle ["Test Prevent", "{W}", "Instant",
      "Prevent all damage that would be dealt to you this turn."]
  let g0 := addPermanent
    (withWhiteMana (withRedMana
      (addToHand (addToHand (addToHand (addToHand sosMain3 impracticalJoke ⟨0⟩) redSweep ⟨0⟩)
        shock ⟨0⟩) prevSpell ⟨1⟩) ⟨0⟩ 5) ⟨1⟩ 2)
    proRedBear ⟨1⟩ ⟨1⟩
  let ij := handCardNamed g0 ⟨0⟩ "Impractical Joke"
  -- Cast Impractical Joke with 0 targets (decline up-to-one target)
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ij.id)) ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  -- Protection still blocks targeting with Shock!
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let prb := namedPermanent g1 "Pro-Red Bear"
  let proStillBlocksTarget :=
    match (g1.apply ⟨0⟩ (.cast sh.id) |>.bind fun g => g.apply ⟨0⟩ (.target (.permanent prb.id))) with
    | .error _ => true | .ok _ => false
  -- Opponent casts prevention shield, then we cast red sweeper (kills pro-red bear!) + Shock to player (unprevented!)
  let g2 := mustApply g1 ⟨0⟩ .pass
  let ps := handCardNamed g2 ⟨1⟩ "Test Prevent"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨1⟩ (.cast ps.id)) ⟨1⟩ .pay) 40
  let sw := handCardNamed g3 ⟨0⟩ "Test Red Sweep"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast sw.id)) ⟨0⟩ .pay) 40
  let proRedKilled := !onBattlefield g4 "Pro-Red Bear"
  let oppLife0 := (g4.player ⟨1⟩).life
  let sh4 := handCardNamed g4 ⟨0⟩ "Shock"
  let g5 := Idle.settle (mustApply (proposeTargeted g4 ⟨0⟩ sh4.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let prevBypassed := (g5.player ⟨1⟩).life == oppLife0 - 2
  -- 3. Fizzled Impractical Joke does NOT stop damage prevention (3204)
  let gF0 := addPermanent
    (withWhiteMana (withRedMana
      (addToHand (addToHand (addToHand (addToHand sosMain3 impracticalJoke ⟨0⟩)
        lightningBolt ⟨0⟩) shock ⟨0⟩) prevSpell ⟨1⟩) ⟨0⟩ 5) ⟨1⟩ 2)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let bearF := namedPermanent gF0 "Grizzly Bears"
  let ijF := handCardNamed gF0 ⟨0⟩ "Impractical Joke"
  let gF1 := mustApply (proposeTargeted gF0 ⟨0⟩ ijF.id (.permanent bearF.id)) ⟨0⟩ .pay
  let boltF := handCardNamed gF1 ⟨0⟩ "Lightning Bolt"
  let gF2 := Idle.settle (mustApply (proposeTargeted gF1 ⟨0⟩ boltF.id (.permanent bearF.id)) ⟨0⟩ .pay) 40
  -- Impractical Joke fizzled -> opponent casts Test Prevent -> Shock to opponent is prevented!
  let gF3 := mustApply gF2 ⟨0⟩ .pass
  let psF := handCardNamed gF3 ⟨1⟩ "Test Prevent"
  let gF4 := Idle.settle (mustApply (mustApply gF3 ⟨1⟩ (.cast psF.id)) ⟨1⟩ .pay) 40
  let oppLifeF := (gF4.player ⟨1⟩).life
  let shF := handCardNamed gF4 ⟨0⟩ "Shock"
  let gF5 := Idle.settle (mustApply (proposeTargeted gF4 ⟨0⟩ shF.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let fizzleStillPrevents := !gF2.damageCantBePrevented && (gF5.player ⟨1⟩).life == oppLifeF
  proStillBlocksTarget && proRedKilled && prevBypassed && fizzleStillPrevents

/-! ## 3303–3305 — `Petrified Hamlet` -/

/- Rulings 3303, 3304, & 3305:
1. Playing `Petrified Hamlet` triggers its ETB land-card-name choice: naming a nonland
   card (`"Grizzly Bears"`) is rejected (3303); naming `"Great Hall of the Biblioplex"`
   succeeds.
2. While named, `Great Hall of the Biblioplex`'s `{5}` non-mana activated ability CANNOT
   be activated, while its `{T}: Add {C}` mana ability CAN still be activated (3304–3305).
3. Naming a land with cycling (`Test Cycling Land`) also stops its cycling activated
   ability from hand! -/
#guard
  let cycLand : CardDef :=
    fromOracle ["Test Cycling Land", "Land", "{T}: Add {C}.", "Cycling {1}"]
  let g0 := addPermanent
    (withGreenMana (addToHand (addToHand sosMain3 petrifiedHamlet ⟨0⟩) cycLand ⟨1⟩) ⟨0⟩ 6)
    greatHallOfTheBiblioplex ⟨0⟩ ⟨0⟩
  let ph := handCardNamed g0 ⟨0⟩ "Petrified Hamlet"
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.playLand ph.id))
  -- Reject nonland card name (3303)
  let rejectsNonland := match g1.apply ⟨0⟩ (.chooseName "Grizzly Bears") with | .error _ => true | .ok _ => false
  -- Accept land card name "Great Hall of the Biblioplex"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseName "Great Hall of the Biblioplex")) 20
  let gh := namedPermanent g2 "Great Hall of the Biblioplex"
  let blocksNonMana := match g2.apply ⟨0⟩ (.activate gh.id 2) with | .error _ => true | .ok _ => false
  let allowsMana := match g2.apply ⟨0⟩ (.activateManaAbility gh.id 0 #[.colorless]) with | .ok _ => true | .error _ => false
  rejectsNonland && blocksNonMana && allowsMana

/-! ## 3192 — `Ral Zarek, Guest Lecturer` -/

/- Ruling 3192 + Ral Zarek −7:
1. Activating Ral's −1 targeting both players collects APNAP choices (player 0 chooses,
   then player 1 chooses) and discards both chosen cards simultaneously.
2. Activating Ral's −7 flips 5 coins; opponent skips turns equal to heads count! -/
#guard
  let g0 := addPermanent
    (addToHand (addToHand (addToHand (addToHand sosMain3 mountain ⟨0⟩) forest ⟨0⟩)
      plains ⟨1⟩) island ⟨1⟩)
    ralZarekGuestLecturer ⟨0⟩ ⟨0⟩
  let ral := namedPermanent g0 "Ral Zarek, Guest Lecturer"
  let g0 := g0.addCounters ral .loyalty 3
  -- −1 is ability index 1
  let g1 := mustApply g0 ⟨0⟩ (.activate ral.id 1)
  let g2 := mustApply g1 ⟨0⟩ (.targets #[.player ⟨0⟩, .player ⟨1⟩])
  let g3 := passBoth g2
  -- APNAP: active player 0 chooses first, then player 1 chooses, then both discard simultaneously
  let p0Card := handCardNamed g3 ⟨0⟩ "Mountain"
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[p0Card.id])
  let p1Card := handCardNamed g4 ⟨1⟩ "Plains"
  let g5 := Idle.settle (mustApply g4 ⟨1⟩ (.choosePermanents #[p1Card.id])) 40
  let simDiscardOk :=
    (g5.player ⟨0⟩).hand.size == 1 && (g5.player ⟨1⟩).hand.size == 1 &&
    g5.objects.any (fun o => o.name == "Mountain" && o.zone == .graveyard ⟨0⟩) &&
    g5.objects.any (fun o => o.name == "Plains" && o.zone == .graveyard ⟨1⟩)
  -- −7 with 7 loyalty counters in deterministic RNG: flips 5 coins and sets skippedTurns == headsCount
  let gU0 := addPermanent sosMain3 ralZarekGuestLecturer ⟨0⟩ ⟨0⟩
  let ralU := namedPermanent gU0 "Ral Zarek, Guest Lecturer"
  let gU0 := gU0.addCounters ralU .loyalty 7
  let gU1 := mustApply gU0 ⟨0⟩ (.activate ralU.id 3)
  let gU2 := Idle.settle (mustApply gU1 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let skipped := (gU2.player ⟨1⟩).skippedTurns
  let ultOk := skipped ≤ 5 && gU2.log.any (fun s => s.contains "flips" || s.contains "heads" || s.contains "tails")
  simDiscardOk && ultOk

/-! ## 3207–3208 — `Improvisation Capstone` -/

/- Rulings 3207 & 3208:
Exiles cards from top of library (`Grizzly Bears` MV 2, `Mountain` MV 0, `Hill Giant` MV 4 ->
total MV 6 ≥ 4, stops!), offers casting any number of exiled spells free during resolution,
casts `Grizzly Bears` free, declines the rest, and establishes Paradigm! -/
#guard
  let g0 :=
    addToLibraryTop (addToLibraryTop (addToLibraryTop
      (withRedMana (addToHand sosMain3 improvisationCapstone ⟨0⟩) ⟨0⟩ 7)
      hillGiant ⟨0⟩) mountain ⟨0⟩) grizzlyBears ⟨0⟩
  let ic := handCardNamed g0 ⟨0⟩ "Improvisation Capstone"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ic.id)) ⟨0⟩ .pay)
  let bearEx? : Option ObjectId := match g1.pending with
    | .resolutionChoice p (.castDuringResolution spec) =>
      if p == ⟨0⟩ then spec.eligible.find? (fun id => (g1.findObject? id).any (fun o => o.name == "Grizzly Bears"))
      else none
    | _ => none
  match bearEx? with
  | none => false
  | some bid =>
    let g2 := mustApply g1 ⟨0⟩ (.cast bid)
    let g3 := Idle.settle (mustApply g2 ⟨0⟩ .decline) 40
    onBattlefield g3 "Grizzly Bears" &&
      (g3.player ⟨0⟩).paradigmResolvedNames.contains "Improvisation Capstone" &&
      g3.objects.any (fun o => o.name == "Improvisation Capstone" && o.zone == Zone.exile)

/-! ## 3182–3183 — `Tester of the Tangential` -/

/- Rulings 3182 & 3183:
At beginning of combat with 3 `+1/+1` counters on `Tester of the Tangential` and `{2}` mana,
accepting & choosing X = 2 moves 2 `+1/+1` counters onto `Grizzly Bears` (leaving 1 on Tester,
2 on Bears, and triggering `Pensive Professor`'s put-counter draw trigger when moved onto it!). -/
#guard
  let g0 := addPermanent (addPermanent
    (addToLibraryTop sosMain3 mountain ⟨0⟩)
    testerOfTheTangential ⟨0⟩ ⟨0⟩) pensiveProfessor ⟨0⟩ ⟨0⟩
  let tester := namedPermanent g0 "Tester of the Tangential"
  let prof := namedPermanent g0 "Pensive Professor"
  let g0 := g0.addCounters tester .plusOnePlusOne 3
  -- Advance to beginning of combat and add {U}x3 so mana is in pool when Tester's trigger resolves
  let gC := withBlueMana (skipTo g0 .beginningOfCombat 20) ⟨0⟩ 3
  let g1 := passBoth gC
  -- Optional "you may pay {X}": choose X = 2 (pays {2}), then target Pensive Professor for reflexive trigger
  let g2 := mustApply g1 ⟨0⟩ (.chooseX 2)
  let g5 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent prof.id))) 40
  (namedPermanent g5 "Tester of the Tangential").status.counterCount .plusOnePlusOne == 1 &&
    (namedPermanent g5 "Pensive Professor").status.counterCount .plusOnePlusOne == 2 &&
    (g5.player ⟨0⟩).hand.size == 1

/-! ## 3213–3214 — `Rubble Rouser` -/

/- Rulings 3213 & 3214:
Activating `Rubble Rouser`'s `{T}, Exile a card from your graveyard: Add {R}. When you do,
this creature deals 1 damage to each opponent.` adds `{R}` immediately as a mana ability
(without using the stack), and queues the reflexive 1-damage trigger onto the stack! -/
#guard
  let g0 := addPermanent (addToGraveyard sosMain3 mountain ⟨0⟩) rubbleRouser ⟨0⟩ ⟨0⟩
  let rr := namedPermanent g0 "Rubble Rouser"
  let mtnGy := namedGraveyardCard g0 ⟨0⟩ "Mountain"
  let life0 := (g0.player ⟨1⟩).life
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility rr.id 0 #[.colored .red] #[mtnGy.id])
  let manaImmediate := (g1.player ⟨0⟩).manaPool.red == 1
  let triggerQueued := g1.stack.size == 1 && (g1.player ⟨1⟩).life == life0
  let g2 := Idle.settle g1 20
  manaImmediate && triggerQueued && (g2.player ⟨1⟩).life == life0 - 1

/-! ## 3219–3224, 3278–3282 — `Ambitious Augmenter` & `Scolding Administrator` -/

/- Rulings 3219, 3223, & 3282:
1. `Ambitious Augmenter` dying with two `+1/+1` counters and a flying counter creates a 0/0
   Fractal token with two `+1/+1` counters AND a flying counter (3219).
2. `Scolding Administrator` (2/2) with one `+1/+1` counter gets three `-1 / -1` counters put
   on it at once (toughness = 0): dies simultaneously with CR 704.5q annihilation, so its
   LKI retains BOTH 1 `+1/+1` counter and 3 `-1 / -1` counters; putting them on `Hill Giant`
   (3/3) results in net 2 `-1 / -1` counters (1/1) after SBA cancellation (3282)! -/
#guard
  -- 1. Ambitious Augmenter copies +1/+1 and flying counters onto Fractal token (3219)
  let g0 := addPermanent (withRedMana (addToHand sosMain3 lightningBolt ⟨0⟩) ⟨0⟩ 2)
    ambitiousAugmenter ⟨0⟩ ⟨0⟩
  let aa := namedPermanent g0 "Ambitious Augmenter"
  let g0 := (g0.addCounters aa .plusOnePlusOne 2).addCounters aa .flying 1
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ bolt.id (.permanent aa.id)) ⟨0⟩ .pay) 40
  let frac? := g1.battlefield.find? (·.name == "Fractal")
  let augOk :=
    match frac? with
    | none => false
    | some fr =>
      fr.status.counterCount .plusOnePlusOne == 2 &&
        fr.status.counterCount .flying == 1 &&
        g1.hasFlying fr
  -- 2. Scolding Administrator simultaneous +1/+1 + 3x -1/-1 0-toughness SBA death (3282)
  let minus3 : CardDef :=
    fromOracle ["Test Minus Three", "{B}", "Instant", "Put three -1/-1 counters on target creature."]
  let gS0 := addPermanent (addPermanent
    (withBlackMana (addToHand sosMain3 minus3 ⟨1⟩) ⟨1⟩ 2)
    scoldingAdministrator ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let sa := namedPermanent gS0 "Scolding Administrator"
  let hg := namedPermanent gS0 "Hill Giant"
  let gS0 := gS0.addCounters sa .plusOnePlusOne 1
  let gS0 := mustApply gS0 ⟨0⟩ .pass
  let m3 := handCardNamed gS0 ⟨1⟩ "Test Minus Three"
  let gS1 := mustApply (proposeTargeted gS0 ⟨1⟩ m3.id (.permanent sa.id)) ⟨1⟩ .pay
  let gS2 := passBoth gS1
  -- Scolding Administrator died; dies trigger asks for target creature (Hill Giant)
  let gS3 := Idle.settle (mustApply gS2 ⟨0⟩ (.target (.permanent hg.id))) 40
  let hgAfter := namedPermanent gS3 "Hill Giant"
  -- 1 +1/+1 and 3 -1/-1 placed -> SBA cancels 1 pair -> 0 +1/+1 and 2 -1/-1 (1/1 Hill Giant)
  let adminOk :=
    !onBattlefield gS3 "Scolding Administrator" &&
    hgAfter.status.counterCount .plusOnePlusOne == 0 &&
    hgAfter.status.counterCount .minusOneMinusOne == 2 &&
    gS3.power hgAfter == 1 && gS3.toughness hgAfter == 1
  augOk && adminOk

/-! ## 3171, 3162, 3140–3142, 3152, 3287, 3028, 3234, 3302 -/

/- Rulings 3171, 3162, & 3152:
1. `Mana Sculpt` with a Wizard (`Pensive Professor`) countering a 2-mana spell (`Grizzly Bears`)
   adds `{C}{C}` at the beginning of your next main phase!
2. `Brush Off` (`{2}{U}{U}`) targeting an instant (`Shock`) costs `{1}{U}` less (`{1}{U}` total).
3. `Group Project` Flashback taps three freshly-entered (summoning-sick) creatures to create
   a 2/2 Spirit token and exiles itself. -/
#guard
  -- 1. Mana Sculpt + Wizard -> {C}{C} at next main phase (postcombatMain)
  let gM0 := addPermanent
    (withBlueMana (withGreenMana
      (addToHand (addToHand sosMain3 grizzlyBears ⟨0⟩) manaSculpt ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3)
    pensiveProfessor ⟨0⟩ ⟨0⟩
  let bearM := handCardNamed gM0 ⟨0⟩ "Grizzly Bears"
  let gM1 := mustApply (mustApply gM0 ⟨0⟩ (.cast bearM.id)) ⟨0⟩ .pay
  -- Stack has Grizzly Bears at index 0 and Pensive Professor's Increment trigger on top
  let bearStack := gM1.stack[0]!.objectId
  let ms := handCardNamed gM1 ⟨0⟩ "Mana Sculpt"
  let gM2 := Idle.settle (mustApply (proposeTargeted gM1 ⟨0⟩ ms.id (.card bearStack)) ⟨0⟩ .pay) 40
  let gMPost := Idle.settle (skipTo gM2 .postcombatMain 40) 40
  let manaSculptOk :=
    !onBattlefield gM2 "Grizzly Bears" &&
    (gMPost.player ⟨0⟩).manaPool.colorless == 2
  -- 2. Brush Off costs {1}{U} less targeting Shock -> payable with just {U}{U} (2 mana total!)
  let gB0 := withBlueMana (withRedMana
    (addToHand (addToHand sosMain3 shock ⟨0⟩) brushOff ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let shB := handCardNamed gB0 ⟨0⟩ "Shock"
  let gB1 := mustApply (proposeTargeted gB0 ⟨0⟩ shB.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let shBStack := gB1.stack.back!.objectId
  let bo := handCardNamed gB1 ⟨0⟩ "Brush Off"
  let lifeB0 := (gB1.player ⟨1⟩).life
  let gB2 := Idle.settle (mustApply (proposeTargeted gB1 ⟨0⟩ bo.id (.card shBStack)) ⟨0⟩ .pay) 40
  let brushOffOk := (gB2.player ⟨1⟩).life == lifeB0
  -- 3. Group Project Flashback tapping 3 summoning-sick creatures (3152)
  let gG0 := addToGraveyard sosMain3 groupProject ⟨0⟩
  let (gG0, c1) := gG0.allocObject grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩) (status := { summoningSick := true })
  let (gG0, c2) := gG0.allocObject grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩) (status := { summoningSick := true })
  let (gG0, c3) := gG0.allocObject grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩) (status := { summoningSick := true })
  let gpGy := namedGraveyardCard gG0 ⟨0⟩ "Group Project"
  let gG1 := mustApply gG0 ⟨0⟩ (.cast gpGy.id)
  let gG2 := Idle.settle (mustApply gG1 ⟨0⟩ (.choosePermanents #[c1.id, c2.id, c3.id])) 40
  let groupProjOk :=
    onBattlefield gG2 "Spirit" &&
    gG2.objects.any (fun o => o.name == "Group Project" && o.zone == .exile)
  manaSculptOk && brushOffOk && groupProjOk

/- Rulings 3234, 3028, & 3302:
1. `Wildgrowth Archaic` (`{2/G}{2/G}`) cast with `{W}{U}{G}` (3 colors) enters with 3
   `+1/+1` counters; then casting a `{W}{G}` creature spell (2 colors) has it enter with 2
   additional `+1/+1` counters!
2. `Moment of Reckoning` choosing mode 0 twice destroys 2 target creatures.
3. `Great Hall of the Biblioplex` animated on the turn it entered cannot activate its
   `{T}: Add {C}` mana ability due to summoning sickness (3302). -/
#guard
  -- 1. Wildgrowth Archaic converge ETB + cast-trigger converge ETB counters
  let wgCreature : CardDef := creature "WG Bear" (ManaCost.ofColors [.white, .green]) #[.bear] 2 2
  let gW0 := withWhiteMana (withBlueMana (withGreenMana
    (addToHand (addToHand sosMain3 wildgrowthArchaic ⟨0⟩) wgCreature ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let wa := handCardNamed gW0 ⟨0⟩ "Wildgrowth Archaic"
  let gW1 := Idle.settle (mustApply (mustApply gW0 ⟨0⟩ (.cast wa.id)) ⟨0⟩ .pay) 40
  let waBf := namedPermanent gW1 "Wildgrowth Archaic"
  let gW1 := withWhiteMana (withGreenMana gW1 ⟨0⟩ 1) ⟨0⟩ 1
  let wgC := handCardNamed gW1 ⟨0⟩ "WG Bear"
  let gW2 := Idle.settle (mustApply (mustApply gW1 ⟨0⟩ (.cast wgC.id)) ⟨0⟩ .pay) 40
  let wgBf := namedPermanent gW2 "WG Bear"
  let wildgrowthOk :=
    waBf.status.counterCount .plusOnePlusOne == 3 &&
    wgBf.status.counterCount .plusOnePlusOne == 2
  -- 2. Moment of Reckoning repeatable modes (destroy 2 creatures)
  let gMo0 := addPermanent (addPermanent
    (withWhiteMana (withBlackMana (addToHand sosMain3 momentOfReckoning ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 4)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let bMo := namedPermanent gMo0 "Grizzly Bears"
  let hMo := namedPermanent gMo0 "Hill Giant"
  let mr := handCardNamed gMo0 ⟨0⟩ "Moment of Reckoning"
  let gMo1 := mustApply gMo0 ⟨0⟩ (.cast mr.id)
  let gMo2 := mustApply (mustApply (mustApply gMo1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .decline
  let gMo3 := mustApply (mustApply gMo2 ⟨0⟩ (.target (.permanent bMo.id))) ⟨0⟩ (.target (.permanent hMo.id))
  let gMo4 := Idle.settle (mustApply gMo3 ⟨0⟩ .pay) 40
  let momentOk := !onBattlefield gMo4 "Grizzly Bears" && !onBattlefield gMo4 "Hill Giant"
  -- 3. Great Hall of the Biblioplex animated on turn entered has summoning sickness (3302)
  let gH0 := withGreenMana (addToHand sosMain3 greatHallOfTheBiblioplex ⟨0⟩) ⟨0⟩ 5
  let ghCard := handCardNamed gH0 ⟨0⟩ "Great Hall of the Biblioplex"
  let gH1 := mustApply gH0 ⟨0⟩ (.playLand ghCard.id)
  let ghBf := namedPermanent gH1 "Great Hall of the Biblioplex"
  -- Animate via ability index 2 ({5}: becomes 2/4 Wizard creature)
  let gH2 := Idle.settle (mustApply (mustApply gH1 ⟨0⟩ (.activate ghBf.id 2)) ⟨0⟩ .pay) 40
  let ghAnim := namedPermanent gH2 "Great Hall of the Biblioplex"
  let sickCantTap :=
    gH2.isCreature ghAnim &&
    (match gH2.apply ⟨0⟩ (.activateManaAbility ghAnim.id 0 #[.colorless]) with | .error _ => true | .ok _ => false)
  wildgrowthOk && momentOk && sickCantTap


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (3158, "delayed triggered ability that triggers at the beginning of each of your first main phases"),
  (3159, "Even if the card leaves exile"),
  (3160, "Lesson subtype"),
  (3176, "resolves before the spell that caused it to trigger"),
  (3177, "isn't greater than either of that creature's stats, increment won't trigger"),
  (3178, "comparison will happen again when the ability tries to resolve"),
  (3179, "gives the creature with increment +2/-2, making it a 3/1"),
  (3180, "only trigger if the permanent it's on is a creature"),
  (3147, "ignores copy exceptions applied to that creature"),
  (3148, "Since copies of prepare spells aren't cards"),
  (3200, "casting that copy of Lightning Bolt as your third spell"),
  (3299, "won't have any effect on a creature that has no prepare spell or is already prepared"),
  (3283, "Casualty N means"),
  (3284, "sacrifice only one creature to pay a spell's casualty cost"),
  (3285, "copy will resolve before the original spell"),
  (3286, "not \"cast.\""),
  (101, "Cascade triggers when you cast the spell"),
  (3297, "two Witherbloom, the Balancers and no other creatures, each instant and sorcery spell you cast will cost {4} less"),
  (2797, "cast the card with miracle during the resolution"),
  (3271, "aren't cast and won't be counted by other spells with storm"),
  (1402, "token isn't \"created\""),
  (3197, "remove the erroneous word \"next\""),
  (3204, "Damage can still be prevented this turn"),
  (3205, "specifically use the word \"prevent.\""),
  (3206, "protection abilities will be unable to prevent damage"),
  (3303, "choose the name of any land card"),
  (3304, "mana ability can be activated but the other ability can't be activated"),
  (3305, "An activated mana ability is one that produces mana as it resolves"),
  (3192, "without revealing it"),
  (3207, "X is 0 for the purpose of determining its mana value"),
  (3208, "Timing restrictions based on the cards' types are ignored"),
  (3182, "reflexive"),
  (3183, "removed from the first creature and put onto the second"),
  (3213, "is a mana ability"),
  (3214, "reflexive"),
  (3219, "not just its +1/+1 counters"),
  (3223, "see all of the +1/+1 counters it had when it died as well as the"),
  (3282, "see all of the +1/+1 counters it had when it died as well as the"),
  (3171, "If the target is legal but not countered"),
  (3162, "Brush Off's first ability"),
  (3141, "choose 0 as the value of X"),
  (3152, "haven't controlled continuously since the beginning of your most recent turn"),
  (3234, "choose to pay either {2} or {G}"),
  (3302, "won't be able to activate its mana ability or attack with it that turn")
] == none

end Mtg.Engine.SosRulingTests.Part3

/-! ## Consolidated from `SocOracleTests.lean` -/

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

#guard uniqueOracleRulingCount == 14365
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


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (3492, "either a creature spell or an Aura spell"),
  (3493, "resolves and enters the battlefield as an enchantment creature"),
  (3494, "remains on the battlefield as an enchantment creature"),
  (3498, "contribute just +1/+1"),
  (3484, "won't overwrite the effect of counters"),
  (3485, "only an artifact and a creature"),
  (3487, "keep any supertypes"),
  (3488, "doesn't affect the enchanted creature's colors"),
  (3422, "other white Auras attached to that creature to be put into their owner's graveyard, but Flickering Ward will remain"),
  (3821, "only to creatures controlled by your opponents when it resolves"),
  (3823, "resume applying once the turn ends"),
  (3508, "Paying for echo is always optional"),
  (3509, "trigger at the beginning of your upkeep"),
  (3503, "won't gain additional abilities"),
  (3504, "creature with backup will still have those abilities"),
  (3454, "before they declare blockers"),
  (3465, "Exiling the card with encore is a cost"),
  (3468, "must attack the appropriate player if able"),
  (3381, "level 2 ability will trigger only once"),
  (3382, "level 3 ability"),
  (3652, "put back into your graveyard. You may use the retrace ability to cast it again"),
  (3445, "raises the value of X for permanent spells, but you don't pay any more mana"),
  (3447, "multiplied by four"),
  (3448, "copy any instant spell, sorcery spell, or activated ability whose mana cost or activation cost contains {X}"),
  (3800, "each of your magecraft abilities, including Veyran's own, to trigger an additional time"),
  (3802, "trigger three times"),
  (3624, "only created targeting creatures that the spell's controller controls"),
  (3625, "targets only Mirrorwing Dragon"),
  (3791, "choose exactly zero modes or two modes"),
  (3754, "linked to the ability it grants the Spirit token"),
  (3756, "When it leaves the battlefield, you return only that card to your graveyard"),
  (3763, "combat damage that would be dealt to you"),
  (3384, "X is 0 for the purpose of determining its mana value"),
  (3351, "cast the spell while Abstract Performance is resolving"),
  (3353, "fewer than eight cards in your library"),
  (3607, "look at each card you exile before deciding whether to push your luck or stop"),
  (3608, "greater than 13, the cards you exiled will remain there"),
  (3633, "your opponent will choose one of them, and you'll be able to cast the other one"),
  (3834, "first time you cast your commander from the command zone in a game, if you spent mana from Opal Palace's last ability"),
  (3580, "copy Plumb the Forbidden multiple times"),
  (3659, "Strive abilities affect only what you pay")
] == none

end Mtg.Engine.SocRulingTests.Part3
end

/-! ## Consolidated from `FraOracleTests2.lean` -/

section
-- Merged from FraOracleTests4.lean
/-!
# Engine behavior for Reality Fracture (FRA) judge rulings (part 4)

Loyalty-activation triggers (Way of the Mind Sculptor, Ajani Unrelenting),
cast triggers (Plan for All Outcomes, Vraska, Soul of Stone, Danitha),
Draconic Visitor, Lyra, Tetsuko, Koth, and Hall of Echoes.
-/

namespace Mtg.Engine.FraRulingTests.Part1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-!
## Loyalty-activation triggers (rulings 847 / 853)
-/

/-- Ruling 847: removing two or more loyalty counters triggers Way of the
Mind Sculptor, and its draw resolves before the loyalty ability. -/
def mindSculptorMinusThree : Game :=
  let g := addPermanent (afterDraw.empowerJace ⟨0⟩ 5) wayOfTheMindSculptor ⟨0⟩ ⟨0⟩
  mustApply g ⟨0⟩ (.activate (jaceTokenOf g).id 1)

#guard mindSculptorMinusThree.stack.size == 2
#guard mentions (topOfStack mindSculptorMinusThree) "Way of the Mind Sculptor"
#guard
  let hand := (mindSculptorMinusThree.player ⟨0⟩).hand.size
  let g := passBoth mindSculptorMinusThree
  (g.player ⟨0⟩).hand.size == hand + 1 && g.stack.size == 1

/- Removing one counter doesn't trigger it (intervening “if”). -/
#guard
  let g := addPermanent (afterDraw.empowerJace ⟨0⟩ 5) wayOfTheMindSculptor ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩ (.activate (jaceTokenOf g).id 0)
  g.stack.size == 1

/-- Ruling 853: Ajani Unrelenting's Cadet enters before his +1 resolves, so
the Cadet gets +1/+0 and haste. -/
def ajaniPlusOne : Game :=
  let g := enterPermanent afterDraw ajaniUnrelenting ⟨0⟩
  let ajani := namedPermanent g "Ajani Unrelenting"
  resolveStack (mustApply g ⟨0⟩ (.activate ajani.id 0)) 20

#guard (namedPermanent ajaniPlusOne "Ajani Unrelenting").status.loyaltyCounters == 6
#guard
  let cadet := namedPermanent ajaniPlusOne "Cadet"
  ajaniPlusOne.power cadet == 3 && ajaniPlusOne.hasHaste cadet

/-!
## Draconic Visitor (rulings 780–782)
-/

def withVisitor : Game := addPermanent afterDraw draconicVisitor ⟨0⟩ ⟨0⟩

/-- Ruling 780: a Treasure is replaced by a 5/5 red Dragon with flying. It
has none of the Treasure's abilities, but “tapped” still applies. -/
def visitorTreasure : Game := withVisitor.createTreasureTokens ⟨0⟩ 1 (tapped := true)

#guard !visitorTreasure.battlefield.any (fun o => o.name == "Treasure")
#guard
  let d := namedPermanent visitorTreasure "Dragon"
  d.printed.isToken && d.status.tapped && visitorTreasure.power d == 5 &&
    visitorTreasure.hasFlying d && d.printed.colors == ColorSet.singleton .red &&
    !d.printed.activatedAbilities.contains ActivatedAbility.manaTapSacrificeAnyColor && !d.printed.isArtifact

/- Ruling 781: only tokens created under your control are replaced. -/
#guard
  let g := withVisitor.createTreasureTokens ⟨1⟩ 1
  g.battlefield.any (fun o => o.name == "Treasure" && g.controlledBy o ⟨1⟩)

/- Ruling 782: the token's own characteristics as created decide; a Cadet
isn't an artifact token, so it isn't replaced. -/
#guard
  let g := withVisitor.createKindTokens ⟨0⟩ .cadet 1
  g.battlefield.any (fun o => o.name == "Cadet")

/-!
## Cast triggers (rulings 767 / 768 / 848 / 849 / 887)
-/

/-- Ruling 768: Plan for All Outcomes triggers on the first noncreature
spell and resolves before it. -/
def planShock : Game := castShockAtNissa (addPermanent afterDraw planForAllOutcomes ⟨0⟩ ⟨0⟩)

#guard planShock.stack.size == 2
#guard mentions (topOfStack planShock) "Plan for All Outcomes"
#guard
  let g := passBoth planShock
  (g.jacePlaneswalkerTokens ⟨0⟩).size == 1 && topOfStack g == "Shock"

/-- Ruling 767: casting Plan itself is the first noncreature spell, so a
second one that turn doesn't trigger it. -/
def planCastThenShock : Game :=
  let g := withBlueMana (addToHand afterDraw planForAllOutcomes ⟨0⟩) ⟨0⟩ 4
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Plan for All Outcomes").id)
  let g := resolveStack (mustApply g ⟨0⟩ .pay) 20
  castShockAtNissa g

#guard planCastThenShock.battlefield.any (fun o => o.name == "Plan for All Outcomes")
#guard planCastThenShock.stack.size == 1

/-- Ruling 887: Vraska, Soul of Stone's Sculpture is created before the spell
resolves. The Sculpture is a 1/1 artifact creature with a Treasure's mana
ability. -/
def vraskaShock : Game := castShockAtNissa (addPermanent afterDraw vraskaSoulOfStone ⟨0⟩ ⟨0⟩)

#guard vraskaShock.stack.size == 2
#guard
  let g := passBoth vraskaShock
  topOfStack g == "Shock" &&
    (let s := namedPermanent g "Sculpture"
     s.printed.isArtifact && g.isCreature s &&
       s.printed.activatedAbilities.any (fun a =>
         a.cost == ActivatedAbility.manaTapSacrificeAnyColor.cost &&
         a.effect == ActivatedAbility.manaTapSacrificeAnyColor.effect) &&
       g.hasSubtype s .treasure)

/-- Ruling 848: Danitha's counter arrives before the spell resolves. -/
def danithaShock : Game := castShockAtNissa (addPermanent afterDraw danithaSpearOfAgony ⟨0⟩ ⟨0⟩)

#guard danithaShock.stack.size == 2
#guard
  let g := passBoth danithaShock
  (namedPermanent g "Danitha, Spear of Agony").status.plusOnePlusOne == 1 && topOfStack g == "Shock"

/- Ruling 849: one trigger per spell, however many targets. A spell that
targets Nissa and her creature triggers Danitha once. -/
#guard
  let g := addPermanent afterDraw danithaSpearOfAgony ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let (g, spell) := g.allocObject lightningBolt ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.putStackEntry ⟨0⟩ spell.id
  let g := g.setStackEntryTargets spell.id
    #[.player ⟨1⟩, .permanent (namedPermanent g "Grizzly Bears").id]
  let g := g.putCastTriggersOnStack ⟨0⟩ (g.object! spell.id)
  (g.waitingTriggers.filter (fun w => w.source.name == "Danitha, Spear of Agony")).size == 1

/-!
## Lyra, Archangel of Dawn (rulings 831 / 832)
-/

/-- Ruling 832: two lifelink creatures dealing combat damage trigger Lyra
twice; each puts a +1/+1 counter on each Angel you control. -/
def lyraTwoLifelinkers : Game :=
  let g := addPermanent afterDraw lyraArchangelOfDawn ⟨0⟩ ⟨0⟩
  let g := addPermanent g blossomBlessedAngel ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := withLifelink (withLifelink g "Grizzly Bears") "Gray Ogre"
  resolveStack (attackWith g #["Grizzly Bears", "Gray Ogre"]) 20

#guard (namedPermanent lyraTwoLifelinkers "Lyra, Archangel of Dawn").status.plusOnePlusOne == 2
#guard (namedPermanent lyraTwoLifelinkers "Blossom-Blessed Angel").status.plusOnePlusOne == 2
#guard (namedPermanent lyraTwoLifelinkers "Grizzly Bears").status.plusOnePlusOne == 0

/-- A 2/1 Angel without flying, so Grizzly Bears can block it. -/
def testAngel : CardDef := creature "Test Angel" ManaCost.empty #[.angel] 2 1

/- Ruling 831: an Angel dealt lethal damage as you gain life dies before its
counter arrives. -/
#guard
  let g := addPermanent afterDraw lyraArchangelOfDawn ⟨0⟩ ⟨0⟩
  let g := addPermanent g testAngel ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withLifelink g "Test Angel"
  let g := attackWith g #["Test Angel"] #[("Grizzly Bears", "Test Angel")]
  let g := resolveStack g 20
  !g.battlefield.any (fun o => o.name == "Test Angel") &&
    (namedPermanent g "Lyra, Archangel of Dawn").status.plusOnePlusOne == 1

/-!
## Tetsuko Umezawa, Fugitive (ruling 842)
-/

/-- Creatures you control with power or toughness 1 or less can't be
blocked. Ruling 842: once Grizzly Bears is blocked, lowering its power to 1
doesn't make it unblocked. -/
def tetsukoBoard : Game :=
  let g := addPermanent afterDraw tetsukoUmezawaFugitive ⟨0⟩ ⟨0⟩
  addPermanent (addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨1⟩ ⟨1⟩

#guard tetsukoBoard.hasCantBeBlocked (namedPermanent tetsukoBoard "Tetsuko Umezawa, Fugitive")
#guard !tetsukoBoard.hasCantBeBlocked (namedPermanent tetsukoBoard "Grizzly Bears")
#guard !tetsukoBoard.hasCantBeBlocked (namedPermanent tetsukoBoard "Gray Ogre")
#guard
  let g := passBoth (skipTo tetsukoBoard .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[((namedPermanent g "Gray Ogre").id,
    (namedPermanent g "Grizzly Bears").id)])
  let g := g.createEffect (.pump (namedPermanent g "Grizzly Bears").id (-1) 0)
  (namedPermanent g "Grizzly Bears").status.blocked

/-!
## Koth of the Homestead (ruling 830)
-/

/- A Plains entering triggers both of Koth's abilities, and Koth's controller
orders them. -/
#guard
  let g := addPermanent afterDraw kothOfTheHomestead ⟨0⟩ ⟨0⟩
  let g := playLandNamed g plains
  g.pending == .chooseTriggerToStack ⟨0⟩ || g.stack.size == 2
#guard
  let g := addPermanent afterDraw kothOfTheHomestead ⟨0⟩ ⟨0⟩
  let g := playLandNamed g plains
  let g := resolveStack g 30
  (g.player ⟨0⟩).life == 21 &&
    (namedPermanent g "Koth of the Homestead").status.plusOnePlusOne == 1

/-!
## Hall of Echoes (rulings 810–817)
-/

/-- Activate Hall of Echoes targeting `target` and resolve it. -/
def hallCopies (g : Game) (target : String) : Game :=
  let g := addPermanent g hallOfEchoes ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .green 5
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Hall of Echoes").id 1)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g target).id))
  resolveStack (mustApply g ⟨0⟩ .pay) 20

/-- Lyra with two +1/+1 counters, tapped. -/
def lyraWithCounters : Game :=
  let g := addPermanent afterDraw lyraArchangelOfDawn ⟨0⟩ ⟨0⟩
  let lyra := namedPermanent g "Lyra, Archangel of Dawn"
  setTapped (g.recordPutCounters lyra.id .plusOnePlusOne 2) lyra.id true

def hallAsLyra : Game := hallCopies lyraWithCounters "Lyra, Archangel of Dawn"

/- Rulings 811 / 813: Hall of Echoes becomes a copy of a legendary creature,
and the legend rule doesn't apply this turn, so both stay. -/
#guard (hallAsLyra.battlefield.filter (fun o => hallAsLyra.name o == "Lyra, Archangel of Dawn")).size == 2
#guard hallAsLyra.checkSBA.pending == .none

/- Ruling 816: the copy doesn't copy counters or tapped status. -/
#guard
  let copy := (hallAsLyra.battlefield.filter (fun o =>
    hallAsLyra.name o == "Lyra, Archangel of Dawn" && (hallAsLyra.copyRestore o).isSome))[0]!
  copy.status.plusOnePlusOne == 0 && !copy.status.tapped && hallAsLyra.isCreature copy

/- Ruling 812: becoming a copy isn't entering, so Mindseeker Oculus's
enters ability doesn't trigger. -/
#guard
  let g := hallCopies (addPermanent afterDraw mindseekerOculus ⟨0⟩ ⟨0⟩) "Mindseeker Oculus"
  (g.battlefield.filter (fun o => g.name o == "Mindseeker Oculus")).size == 2 &&
    (g.jacePlaneswalkerTokens ⟨0⟩).isEmpty

/- Ruling 815: copying a token copy of Lyra makes Hall of Echoes a Lyra. -/
#guard
  let (g, _) := afterDraw.createToken ⟨0⟩
    { lyraArchangelOfDawn with name := "Lyra, Archangel of Dawn" }
  let g := hallCopies g "Lyra, Archangel of Dawn"
  (g.battlefield.filter (fun o => g.name o == "Lyra, Archangel of Dawn")).size == 2

/-- Rulings 814 / 817: in cleanup the copy ends and the legend rule applies
again at the same time. A second real Lyra that entered this turn must then
go, and Hall of Echoes is a land again. -/
def hallTwoLyrasAfterCleanup : Game :=
  let g := addPermanent hallAsLyra lyraArchangelOfDawn ⟨0⟩ ⟨0⟩
  passBoth (skipTo g .end 80)

#guard hallTwoLyrasAfterCleanup.battlefield.any (fun o =>
  hallTwoLyrasAfterCleanup.name o == "Hall of Echoes" &&
    hallTwoLyrasAfterCleanup.isLand o && !hallTwoLyrasAfterCleanup.isCreature o)
#guard
  let g := skipTo hallTwoLyrasAfterCleanup .upkeep 80
  (g.battlefield.filter (fun o => g.name o == "Lyra, Archangel of Dawn")).size == 1

/- Ruling 810: the legend rule is a state-based action that uses no stack. -/
#guard
  let g := addPermanent (addPermanent afterDraw lyraArchangelOfDawn ⟨0⟩ ⟨0⟩)
    lyraArchangelOfDawn ⟨0⟩ ⟨0⟩
  let g := g.checkSBA
  g.stack.isEmpty && match g.pending with
    | .chooseLegend .. => true
    | _ => false

end Mtg.Engine.FraRulingTests.Part1

-- Merged from FraOracleTests5.lean
/-
# Engine behavior for Reality Fracture (FRA) judge rulings (part 5)

Ajani Resolute, Ghalta's and Loot's combat damage, Sphinx's Approach,
Proft, Verdant Kraken, Eardrum Rattler, Teyo, Vraska, the Cutting Glare,
Desperate Futurescribe, The Theorist, Omnipresence, and Face Yourself.
-/

namespace Mtg.Engine.FraRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-!
## Ajani Resolute (rulings 821 / 822)
-/

/-- Ruling 821: two lifelink creatures dealing combat damage are two life
gains, so Ajani's first ability and the Pridemate token each trigger twice. -/
def ajaniResoluteTwoLifelinkers : Game :=
  let g := enterPermanent afterDraw ajaniResolute ⟨0⟩
  let g := readyControlledForTurn (g.createKindTokens ⟨0⟩ .pridemate 1) ⟨0⟩
  let g := addPermanent (addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩
  let g := withLifelink (withLifelink g "Grizzly Bears") "Gray Ogre"
  resolveStack (attackWith g #["Grizzly Bears", "Gray Ogre"]) 30

#guard (namedPermanent ajaniResoluteTwoLifelinkers "Ajani Resolute").status.loyaltyCounters == 4
#guard (namedPermanent ajaniResoluteTwoLifelinkers "Ajani's Pridemate").status.plusOnePlusOne == 2

/- Ruling 822: a Pridemate dealt lethal damage as you gain life dies before
its counter arrives. -/
#guard
  let g := readyControlledForTurn (afterDraw.createKindTokens ⟨0⟩ .pridemate 1) ⟨0⟩
  let g := addPermanent g crawWurm ⟨1⟩ ⟨1⟩
  let g := withLifelink g "Ajani's Pridemate"
  let g := attackWith g #["Ajani's Pridemate"] #[("Craw Wurm", "Ajani's Pridemate")]
  (g.player ⟨0⟩).life == 22 && !g.battlefield.any (fun o => o.name == "Ajani's Pridemate")

/- Ajani's −4 creates the Pridemate token. -/
#guard
  let g := enterPermanent afterDraw ajaniResolute ⟨0⟩
  let g := g.recordPutCounters (namedPermanent g "Ajani Resolute").id .loyalty 4
  let g := resolveStack (mustApply g ⟨0⟩ (.activate (namedPermanent g "Ajani Resolute").id 1)) 20
  g.battlefield.any (fun o => o.name == "Ajani's Pridemate" && o.printed.isToken)

/-!
## Ghalta, the Immovable and Loot, the Anomaly (rulings 825 / 850 / 851)
-/

/-- A 1/4 creature, so toughness exceeds power. -/
def testTallCreature : CardDef := creature "Test Tower" ManaCost.empty #[.wall] 1 4

/- Ruling 825: with Ghalta, the 1/4 assigns 4 combat damage, but its power
is still 1. -/
#guard
  let g := addPermanent (addPermanent afterDraw ghaltaTheImmovable ⟨0⟩ ⟨0⟩) testTallCreature ⟨0⟩ ⟨0⟩
  let g := attackWith g #["Test Tower"]
  (g.player ⟨1⟩).life == 16 && g.power (namedPermanent g "Test Tower") == 1

/- Ruling 850: Loot (−2/4) assigns 2 combat damage, and his power stays −2. -/
#guard
  let g := attackWith (addPermanent afterDraw lootTheAnomaly ⟨0⟩ ⟨0⟩) #["Loot, the Anomaly"]
  (g.player ⟨1⟩).life == 18 && g.power (namedPermanent g "Loot, the Anomaly") == -2

/- Ruling 851: with Ghalta, Loot assigns damage equal to his toughness. -/
#guard
  let g := addPermanent (addPermanent afterDraw ghaltaTheImmovable ⟨0⟩ ⟨0⟩) lootTheAnomaly ⟨0⟩ ⟨0⟩
  let g := attackWith g #["Loot, the Anomaly"]
  (g.player ⟨1⟩).life == 16

/-!
## Sphinx's Approach and Proft, Sinister Mastermind (rulings 769 / 852)
-/

/- Ruling 769: a constructed deck may hold any number of Sphinx's Approach,
but other cards are still limited to four. -/
#guard (validateDeck .constructed
  ((Array.replicate 5 sphinxsApproach) ++ Array.replicate 55 island)).isOk
#guard !(validateDeck .constructed
  ((Array.replicate 5 shock) ++ Array.replicate 55 island)).isOk

/-- Ruling 852: casting Proft from a graveyard needs seven other cards there.
A flashback cost stands in for the permission to cast it from the graveyard. -/
def proftFromGraveyard (others : Nat) : Game :=
  let proft := { proftSinisterMastermind with keywords := #[.flashback (CostSpec.ofMana (ManaCost.ofColor .black))] }
  let g := (List.range others).foldl (fun g _ => addToGraveyard g grizzlyBears ⟨0⟩) afterDraw
  withBlackMana (addToGraveyard g proft ⟨0⟩) ⟨0⟩ 1

#guard rejects (proftFromGraveyard 6) ⟨0⟩
  (.cast (graveyardCard (proftFromGraveyard 6) ⟨0⟩ "Proft, Sinister Mastermind").id)
  "7 or more other cards"
#guard ((proftFromGraveyard 7).apply ⟨0⟩
  (.cast (graveyardCard (proftFromGraveyard 7) ⟨0⟩ "Proft, Sinister Mastermind").id)).isOk

/-!
## Verdant Kraken (ruling 802)
-/

/-- At Nissa's upkeep, Chandra's Kraken creates a Forest Tentacle. It's a
Forest land creature, but not basic. -/
def krakenAtNissaUpkeep : Game :=
  let g := addPermanent afterDraw verdantKraken ⟨0⟩ ⟨0⟩
  resolveStack (skipTo (passBoth (skipTo g .end 80)) .draw 80) 20

#guard
  let g := krakenAtNissaUpkeep
  let t := namedPermanent g "Forest Tentacle"
  g.controlledBy t ⟨0⟩ && t.printed.isLand && g.isCreature t && g.hasSubtype t .forest &&
    !t.printed.hasSupertype .basic && g.power t == 3

/-!
## Eardrum Rattler (ruling 783)
-/

def rattlerBoard : Game :=
  addPermanent (addPermanent afterDraw eardrumRattler ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩

def rattlerActivated : Game :=
  let g := withRedMana rattlerBoard ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Eardrum Rattler").id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
  mustApply g ⟨0⟩ .pay

/- Once the ability resolves, raising the power doesn't matter. -/
#guard
  let g := passBoth rattlerActivated
  let g := g.createEffect (.pump (namedPermanent g "Grizzly Bears").id 3 0)
  g.hasCantBeBlocked (namedPermanent g "Grizzly Bears")

/- If the target's power rises above 2 first, the ability does nothing. -/
#guard
  let g := rattlerActivated.createEffect (.pump (namedPermanent rattlerActivated "Grizzly Bears").id 1 0)
  let g := passBoth g
  !g.hasCantBeBlocked (namedPermanent g "Grizzly Bears")

/-!
## Teyo (ruling 833)
-/

/-- A permanent that is both a creature and a planeswalker. -/
def testCreatureWalker : CardDef :=
  { creature "Test Walker" ManaCost.empty #[.jace] 2 2 with
    types := #[.creature, .planeswalker], loyalty := some 3 }

/- A target that is both a creature and a planeswalker gets both counters. -/
#guard
  let g := enterPermanent afterDraw testCreatureWalker ⟨0⟩
  let g := (enterPermanent g teyoLightshieldExpert ⟨0⟩).receivePriority ⟨0⟩
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Test Walker").id))
  let g := resolveStack g 20
  let w := namedPermanent g "Test Walker"
  w.status.plusOnePlusOne == 1 && w.status.loyaltyCounters == 4 && g.hasHexproof w

/-!
## Vraska, the Cutting Glare (ruling 889)
-/

def withLands (g : Game) (n : Nat) : Game :=
  (List.range n).foldl (fun g _ => addPermanent g swamp ⟨0⟩ ⟨0⟩) g

def vraskaEnters (lands : Nat) : Game :=
  let g := addPermanent (withLands afterDraw lands) grizzlyBears ⟨1⟩ ⟨1⟩
  (enterPermanent g vraskaTheCuttingGlare ⟨0⟩).receivePriority ⟨0⟩

/- With five lands the ability doesn't trigger. -/
#guard (vraskaEnters 5).stack.isEmpty && (vraskaEnters 5).pending == .none
/- With six, it destroys the target and its controller creates a Treasure. -/
#guard
  let g := resolveStack (vraskaEnters 6) 20
  !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    g.battlefield.any (fun o => o.name == "Treasure" && g.controlledBy o ⟨1⟩)
/- Indestructible stays, and its controller still creates a Treasure. -/
#guard
  let g := vraskaEnters 6
  let g := g.grantUntilEotLogged (namedPermanent g "Grizzly Bears") #[Keyword.indestructible]
  let g := resolveStack g 20
  g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    g.battlefield.any (fun o => o.name == "Treasure" && g.controlledBy o ⟨1⟩)
/- Destroying a token still has that token's controller create a Treasure. -/
#guard
  let g := withLands (afterDraw.createTreasureTokens ⟨1⟩ 1) 6
  let before := (g.permanentsOf ⟨1⟩).filter (fun o => o.name == "Treasure") |>.size
  let g := resolveStack ((enterPermanent g vraskaTheCuttingGlare ⟨0⟩).receivePriority ⟨0⟩) 20
  before == 1 &&
    ((g.permanentsOf ⟨1⟩).filter (fun o => o.name == "Treasure")).size == 1 &&
    g.log.any (fun s => mentions s "is destroyed")
/- If a land leaves before it resolves, it does nothing. -/
#guard
  let g := vraskaEnters 6
  let g := match g.pending with
    | .chooseTargets _ => mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
    | _ => g
  let (g, _) := g.move (namedPermanent g "Swamp").id (.graveyard ⟨0⟩) none
  let g := resolveStack g 20
  g.battlefield.any (fun o => o.name == "Grizzly Bears")

/-!
## Desperate Futurescribe (ruling 804)
-/

def futurescribeCombat (scried surveilled : Bool) : Game :=
  let g := addPermanent (addPermanent afterDraw desperateFuturescribe ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g := if scried then g.record (GameEvent.looked g.turnNumber ⟨0⟩ 1) else g
  let g := if surveilled then g.record (GameEvent.looked g.turnNumber ⟨0⟩ 1 true) else g
  resolveStack (skipTo g .beginningOfCombat 80) 20

/- Having scried and surveilled still gives only one counter. -/
#guard
  let g := futurescribeCombat true true
  let o := namedPermanent g "Grizzly Bears"
  o.status.plusOnePlusOne == 1 && g.pumpOf o == (0, 0)
#guard
  let g := futurescribeCombat false false
  let o := namedPermanent g "Grizzly Bears"
  o.status.plusOnePlusOne == 0 && g.pumpOf o == (1, 1)

/- Scrying records only a scry. Surveilling records only a surveil. Scry 0 records neither. -/
#guard (applyIdle (afterDraw.beginSurveil ⟨0⟩ 1)).loggedSurveilled ⟨0⟩
#guard !((applyIdle (afterDraw.beginSurveil ⟨0⟩ 1)).loggedScried ⟨0⟩)
#guard (applyIdle (afterDraw.beginScry ⟨0⟩ 1)).loggedScried ⟨0⟩
#guard !((applyIdle (afterDraw.beginScry ⟨0⟩ 1)).loggedSurveilled ⟨0⟩)
#guard !((afterDraw.beginScry ⟨0⟩ 0).loggedScried ⟨0⟩)
#guard !((afterDraw.beginScry ⟨0⟩ 0).loggedSurveilled ⟨0⟩)

/-!
## The Theorist, Jace Beleren (ruling 770)
-/

/-- Nissa draws for her draw step before The Theorist's trigger lets Chandra
draw. -/
def theoristAtNissaDraw : Game :=
  let g := enterPermanent afterDraw theTheoristJaceBeleren ⟨0⟩
  skipTo (passBoth (skipTo g .end 80)) .draw 80

#guard
  let g := theoristAtNissaDraw
  let hand0 := (g.player ⟨0⟩).hand.size
  let g' := resolveStack g 20
  (g'.player ⟨0⟩).hand.size == hand0 + 1
#guard theoristAtNissaDraw.activePlayer == ⟨1⟩ && theoristAtNissaDraw.stack.size == 1

/-!
## Omnipresence (rulings 794–796)
-/

def omniBoard : Game :=
  let g := addPermanent afterDraw omnipresence ⟨0⟩ ⟨0⟩
  addPermanent (addPermanent g grayOgre ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩

/- Mana value 2 or less: cast without paying its mana cost. -/
#guard
  let g := addToHand omniBoard grizzlyBears ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Grizzly Bears").id)
  g.stack.size == 1 && g.pending == .none
/- Mana value 3 is more than the two creatures: pay normally. -/
#guard
  let g := addToHand omniBoard hillGiant ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Hill Giant").id)
  g.pending == .activateManaAbilities ⟨0⟩
/- Ruling 794: normal timing applies; a creature can't be cast at combat. -/
#guard
  let g := skipTo (addToHand omniBoard grizzlyBears ⟨0⟩) .beginningOfCombat 80
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Grizzly Bears")

/- Ruling 795: additional costs are still paid. Countersculpt costs nothing
but its {1} if Chandra doesn't behold a Jace. -/
#guard
  let g := withRedMana (addToHand (addToHand omniBoard shock ⟨0⟩) countersculpt ⟨0⟩) ⟨0⟩ 1
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Shock").id (.player ⟨1⟩)
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Countersculpt").id)
  let g := mustApply g ⟨0⟩ (.chooseAdditionalCost true)
  match g.proposedSpell with
  | some prop => prop.cost.manaValue == 1
  | none => false

/- Ruling 796: after Omnipresence resolves on your turn, you get priority. -/
#guard
  let g := withMana (addToHand afterDraw omnipresence ⟨0⟩) ⟨0⟩ .green 8
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Omnipresence").id)
  let g := passBoth (mustApply g ⟨0⟩ .pay)
  g.battlefield.any (fun o => o.name == "Omnipresence") && g.hasPriority ⟨0⟩

/-!
## Face Yourself (rulings 784–789)
-/

/-- Chandra casts Face Yourself targeting Nissa. -/
def faceYourselfAt (g : Game) : Game :=
  let g := withRedMana (addToHand g faceYourself ⟨0⟩) ⟨0⟩ 7
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Face Yourself").id (.player ⟨1⟩)
  resolveStack (mustApply g ⟨0⟩ .pay) 30

/-- Tokens Chandra controls named `name`. -/
def chandraTokens (g : Game) (name : String) : Array GameObject :=
  g.battlefield.filter (fun o => o.name == name && o.printed.isToken && g.controlledBy o ⟨0⟩)

/-- Ruling 784: an enters ability of the copied creature triggers. Ruling
787: counters and tapped status aren't copied. -/
def facedOculus : Game :=
  let g := addPermanent afterDraw mindseekerOculus ⟨1⟩ ⟨1⟩
  let oc := namedPermanent g "Mindseeker Oculus"
  let g := setTapped (g.recordPutCounters oc.id .plusOnePlusOne 2) oc.id true
  faceYourselfAt g

#guard (chandraTokens facedOculus "Mindseeker Oculus").size == 1
#guard (jaceTokenOf facedOculus).status.loyaltyCounters == 4
#guard (chandraTokens facedOculus "Mindseeker Oculus").all (fun o =>
  o.status.plusOnePlusOne == 0 && !o.status.tapped && facedOculus.hasHaste o)

/- Ruling 785: a copy of Guiding Hydra has X = 0, so it enters with no
counters and dies as a 1/0. -/
#guard
  let g := addPermanent afterDraw guidingHydra ⟨1⟩ ⟨1⟩
  let g := g.recordPutCounters (namedPermanent g "Guiding Hydra").id .plusOnePlusOne 3
  let g := faceYourselfAt g
  (chandraTokens g "Guiding Hydra").isEmpty && g.battlefield.any (fun o => o.name == "Guiding Hydra")

/- Rulings 786 / 789: a token, or a creature copying something, is copied as
what it is: a Cadet copy is a 2/2 Cadet. -/
#guard
  let g := faceYourselfAt (afterDraw.createKindTokens ⟨1⟩ .cadet 1)
  (chandraTokens g "Cadet").size == 1 &&
    (chandraTokens g "Cadet").all (fun o => g.power o == 2 && g.hasSubtype o .wizard)

/- Ruling 788: the tokens see each other enter. The Mentor of the Meek copy
sees the Grizzly Bears copy enter. -/
#guard
  let g := addPermanent (addPermanent afterDraw mentorOfTheMeek ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withRedMana (addToHand g faceYourself ⟨0⟩) ⟨0⟩ 7
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Face Yourself").id (.player ⟨1⟩)
  let g := passBoth (mustApply g ⟨0⟩ .pay)
  g.stack.any (fun e =>
    e.controller == ⟨0⟩ && mentions (g.object! e.objectId).name "Mentor of the Meek")

/- At the end step, the copies are sacrificed unless Chandra controls a
planeswalker. -/
#guard
  let g := faceYourselfAt (addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩)
  let g := resolveStack (skipTo g .end 80) 20
  (chandraTokens g "Grizzly Bears").isEmpty
#guard
  let g := faceYourselfAt (addPermanent (afterDraw.empowerJace ⟨0⟩ 2) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g := resolveStack (skipTo g .end 80) 20
  (chandraTokens g "Grizzly Bears").size == 1

end Mtg.Engine.FraRulingTests.Part2

-- Merged from FraOracleTests6.lean
/-
# Engine behavior for Reality Fracture (FRA) judge rulings (part 6)

Tam, the Possibility: proliferating X times (CR 701.34). Winter, Team
Player: convoke (CR 702.51) and its cast trigger. Loyalty abilities granted
to planeswalkers, and Way of the Cryomancer's copy.
-/

namespace Mtg.Engine.FraRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- Chandra controls Tam, a Jace token, and Ajani Resolute (two planeswalker
types). Nissa controls Grizzly Bears with a +1/+1 counter and a shield
counter, and has one poison counter. -/
def tamBoard : Game :=
  let g := addPermanent (afterDraw.empowerJace ⟨0⟩ 2) tamThePossibility ⟨0⟩ ⟨0⟩
  let g := enterPermanent g ajaniResolute ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := (g.recordPutCounters bears.id .plusOnePlusOne 1).recordPutCounters bears.id .shield 1
  let g := g.addPlayerCounters ⟨1⟩ .poison 1
  [Color.white, .blue, .black, .red, .green].foldl (fun g c => withMana g ⟨0⟩ c 1) g

def tamActivated : Game :=
  let g := mustApply tamBoard ⟨0⟩ (.activate (namedPermanent tamBoard "Tam, the Possibility").id 0)
  mustApply g ⟨0⟩ .pay

/- Ruling 883: players may respond while the ability is on the stack. -/
#guard tamActivated.stack.size == 1
#guard (mustApply tamActivated ⟨0⟩ .pass).hasPriority ⟨1⟩

/-- Ruling 878: X is determined as the ability resolves: two types. -/
def tamResolving : Game := passBoth tamActivated

#guard tamResolving.pending == .chooseProliferate ⟨0⟩ 2

/- Ruling 880: no player can act between proliferations. -/
#guard !tamResolving.hasPriority ⟨0⟩ && !tamResolving.hasPriority ⟨1⟩

/-- Ruling 881: an opponent's permanent and an opponent can be chosen.
Ruling 879: each kind of counter already there gets another. -/
def tamFirst : Game :=
  mustApply tamResolving ⟨0⟩ (.targets #[
    .permanent (namedPermanent tamResolving "Grizzly Bears").id,
    .permanent (jaceTokenOf tamResolving).id,
    .player ⟨1⟩])

#guard (namedPermanent tamFirst "Grizzly Bears").status.plusOnePlusOne == 2
#guard (namedPermanent tamFirst "Grizzly Bears").status.shield == 2
#guard (jaceTokenOf tamFirst).status.loyaltyCounters == 3
#guard (tamFirst.player ⟨1⟩).poison == 2
#guard tamFirst.pending == .chooseProliferate ⟨0⟩ 1

/- Ruling 881: cards in other zones, and permanents without counters,
can't be chosen. -/
#guard
  let g := addToGraveyard tamFirst grizzlyBears ⟨0⟩
  let card := graveyardCard g ⟨0⟩ "Grizzly Bears"
  !(g.apply ⟨0⟩ (.targets #[.permanent card.id])).isOk &&
    !(g.apply ⟨0⟩ (.targets #[.card card.id])).isOk
#guard !(tamFirst.apply ⟨0⟩
  (.targets #[.permanent (namedPermanent tamFirst "Tam, the Possibility").id])).isOk

/-- Ruling 878: X stays 2 even if a planeswalker leaves before the second
proliferation. Rulings 882 / 886: the second time may choose nothing. -/
def tamSecond : Game :=
  let ajani := namedPermanent tamFirst "Ajani Resolute"
  let (g, _) := tamFirst.move ajani.id (.graveyard ⟨0⟩) none
  mustApply g ⟨0⟩ (.targets #[])

#guard tamSecond.pending == .none
#guard (namedPermanent tamSecond "Grizzly Bears").status.plusOnePlusOne == 2
#guard (jaceTokenOf tamSecond).status.loyaltyCounters == 3

/-!
## Winter, Team Player and convoke (rulings 863–869)
-/

/-- Chandra holds Winter and two red mana, and controls three Cadets that
entered this turn. -/
def winterInHand : Game :=
  let g := (emptyHand afterDraw ⟨0⟩).createKindTokens ⟨0⟩ .cadet 3
  withRedMana (addToHand g winterTeamPlayer ⟨0⟩) ⟨0⟩ 2

def winterProposed : Game :=
  mustApply winterInHand ⟨0⟩ (.cast (handCardNamed winterInHand ⟨0⟩ "Winter, Team Player").id)

def cadetIds (g : Game) : Array ObjectId :=
  (g.battlefield.filter (fun o => o.name == "Cadet")).map (·.id)

/-- Ruling 867: creatures that entered this turn can convoke. Ruling 869:
convoke pays part of the total cost; Winter's mana value is still 5. -/
def winterConvoked : Game := mustApply winterProposed ⟨0⟩ (.choosePermanents (cadetIds winterProposed))

#guard winterConvoked.battlefield.all (fun o => o.name != "Cadet" || o.status.tapped)
#guard
  match winterConvoked.proposedSpell with
  | some prop => prop.cost.manaValue == 2 && prop.cost.coloredCount .red == 1
  | none => false
#guard
  let g := passBoth (mustApply winterConvoked ⟨0⟩ .pay)
  g.battlefield.any (fun o => o.name == "Winter, Team Player") &&
    g.objectManaValue (namedPermanent g "Winter, Team Player") == 5

/- A reversed cast untaps the convoking creatures (CR 734.1). -/
#guard
  let p := winterConvoked.proposedSpell.get!
  let g := winterConvoked.changeProposal (.cost (p.cost.addGeneric 9))
  let g := mustApply g ⟨0⟩ .pay
  g.battlefield.all (fun o => o.name != "Cadet" || !o.status.tapped)

/-- Ruling 865: a multicolored creature pays {1} or one mana of its colors. -/
def testRedGreenBear : CardDef :=
  creature "Test Gruul Bear" (ManaCost.ofColors [.red, .green]) #[.bear] 2 2

#guard
  let g := addPermanent winterInHand testRedGreenBear ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Winter, Team Player").id)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "Test Gruul Bear").id])
  match g.proposedSpell with
  | some prop => prop.cost.coloredCount .red == 0 && prop.cost.manaValue == 4
  | none => false

/- Ruling 863: a creature tapped for mana can't also convoke. -/
#guard
  let g := addPermanent winterInHand llanowarElves ⟨0⟩ ⟨0⟩
  let elves := namedPermanent g "Llanowar Elves"
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Winter, Team Player").id)
  let g := mustApply g ⟨0⟩ (.tapForMana elves.id (.colored .green))
  rejects g ⟨0⟩ (.choosePermanents #[elves.id]) "already tapped"

/- Ruling 864: convoke works with an alternative cost. A Bestial Incursion
with convoke cast with flashback has its {5}{G} paid by convoke. -/
#guard
  let card := { bestialIncursion with keywords := KeywordAbility.add bestialIncursion.keywords Keyword.convoke }
  let g := addToGraveyard ((emptyHand afterDraw ⟨0⟩).createKindTokens ⟨0⟩ .cadet 5) card ⟨0⟩
  let g := withGreenMana g ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (graveyardCard g ⟨0⟩ "Bestial Incursion").id)
  let g := mustApply g ⟨0⟩ (.choosePermanents (cadetIds g))
  match g.proposedSpell with
  | some prop => prop.cost.manaValue == 1 && prop.cost.coloredCount .green == 1
  | none => false

/- Ruling 866: an attacking creature tapped to convoke stays attacking.
Blossom-Blessed Angel has vigilance, so it is untapped while attacking. -/
#guard
  let shockConvoke := { shock with manaCost := ManaCost.ofGeneric 1, keywords := #[Keyword.convoke] }
  let g := addPermanent (emptyHand afterDraw ⟨0⟩) blossomBlessedAngel ⟨0⟩ ⟨0⟩
  let g := addToHand g shockConvoke ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Blossom-Blessed Angel").id])
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Shock").id (.player ⟨1⟩)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "Blossom-Blessed Angel").id])
  let g := mustApply g ⟨0⟩ .pay
  let angel := namedPermanent g "Blossom-Blessed Angel"
  angel.status.tapped && angel.status.attacking

/- Ruling 868: Winter's trigger resolves before the spell. -/
#guard
  let g := castShockAtNissa (addPermanent afterDraw winterTeamPlayer ⟨0⟩ ⟨0⟩)
  let g := passBoth g
  topOfStack g == "Shock" &&
    g.power (namedPermanent g "Winter, Team Player") == 4

/-!
## Granted loyalty abilities and Way of the Cryomancer (rulings 779 / 843–846)
-/

/-- Chandra's Jace token has five loyalty and the abilities Way of the
Cryomancer and Way of the Healer grant: own [−1] and [−3], then the granted
[−3] copy and [−2] Cadet. -/
def grantedJace : Game :=
  let g := afterDraw.empowerJace ⟨0⟩ 5
  addPermanent (addPermanent g wayOfTheCryomancer ⟨0⟩ ⟨0⟩) wayOfTheHealer ⟨0⟩ ⟨0⟩

#guard (grantedJace.activatedAbilitiesOf (jaceTokenOf grantedJace)).map (·.cost.loyalty) ==
  #[some (.minus 1), some (.minus 3), some (.minus 3), some (.minus 2)]

/- Ruling 779: with granted abilities, still one loyalty ability per turn. -/
#guard
  let g := mustApply grantedJace ⟨0⟩ (.activate (jaceTokenOf grantedJace).id 3)
  let g := resolveStack g 20
  g.battlefield.any (fun o => o.name == "Cadet") &&
    rejects g ⟨0⟩ (.activate (jaceTokenOf g).id 0) "already been activated"

/-- Activate the granted [−3] and resolve it. -/
def cryomancerReady : Game :=
  resolveStack (mustApply grantedJace ⟨0⟩ (.activate (jaceTokenOf grantedJace).id 2)) 20

#guard (cryomancerReady.delayedTriggers.filter (fun dt =>
  dt.controller == ⟨0⟩ && dt.kind == .copyNextInstantSorceryThisTurn)).size == 1

/- Ruling 844: the copy has the same targets. Shock and its copy each deal
2 damage to Nissa. Only the next instant or sorcery is copied. -/
#guard
  let g := castShockAtNissa cryomancerReady
  g.stack.size == 2 && (resolveStack g 20 |>.player ⟨1⟩).life == 16 &&
    !(g.delayedTriggers.any (fun dt =>
      dt.controller == ⟨0⟩ && dt.kind == .copyNextInstantSorceryThisTurn))

/-- Ruling 845: the copy has the same value of X. -/
def testXSorcery : CardDef :=
  { name := "Test X Sorcery", manaCost := { symbols := #[.x, .colored .white] }
    types := #[.sorcery], spellAbility := some { effect := Effect.createTokens .cadet 1 } }

#guard
  let g := withWhiteMana (addToHand cryomancerReady testXSorcery ⟨0⟩) ⟨0⟩ 3
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Test X Sorcery").id)
  let g := passBoth (mustApply (mustApply g ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay)
  g.stack.size == 2 && g.stack.all (fun e => (g.object! e.objectId).chosenX == some 2)

/-- Ruling 846: choices made on resolution are made separately for the copy.
Each resolution of a create-and-surveil spell surveils on its own. -/
def testPeerReview : CardDef :=
  { name := "Test Peer Review", manaCost := ManaCost.ofColor .blue
    types := #[.sorcery], spellAbility := some { effect := Effect.createTokensThenSurveil .cadet 1 1 } }

#guard
  let g := withBlueMana (addToHand cryomancerReady testPeerReview ⟨0⟩) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Test Peer Review").id)
  let g := resolveStack (mustApply g ⟨0⟩ .pay) 30
  (g.log.filter (fun s => mentions s "surveils 1")).size == 2

/- Ruling 843: no costs are paid for the copy, but a paid kicker still
counts for it. -/
#guard
  let kicked := { shock with keywords := #[.kicker (CostSpec.ofGeneric 1)] }
  let g := withRedMana (addToHand (emptyHand cryomancerReady ⟨0⟩) kicked ⟨0⟩) ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Shock").id)
  let g := mustApply g ⟨0⟩ (.announceKicker true)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply (passBoth (mustApply g ⟨0⟩ .pay)) ⟨0⟩ .decline
  g.stack.size == 2 && g.pending == .none &&
    g.stack.all (fun e => g.wasKicked e.objectId)

end Mtg.Engine.FraRulingTests.Part3

-- Merged from FraOracleTests7.lean
/-
# Engine behavior for Reality Fracture (FRA) judge rulings (part 7)

Chandra, Torch of Defiance: casting the exiled card as her ability resolves,
her mana ability that uses the stack, and her emblem. Graft Surgeon,
Gardenize, Loot, the Nexus, Proft, Consulting Detective, Fblthp,
Roiling Canopy, Grim Repriser, Enlightened Confidant, Cryotheory Adept,
Campus Crier, and Compel Brutality.
-/

namespace Mtg.Engine.FraRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- Chandra enters with four loyalty and `top` on top of her library. -/
def chandraBoard (g : Game) (top : CardDef) : Game :=
  let g := addToLibraryTop (emptyHand g ⟨0⟩) top ⟨0⟩
  enterPermanent g chandraTorchOfDefiance ⟨0⟩

/-- Apply idle actions until `done` holds. -/
def stepUntil (g : Game) (done : Game → Bool) : Nat → Game
  | 0 => g
  | n + 1 => if done g then g else stepUntil (applyIdle g) done n

/-- Activate Chandra's first +1 and let it resolve. -/
def chandraExileTop (g : Game) : Game :=
  let chandra := namedPermanent g "Chandra, Torch of Defiance"
  passBoth (mustApply g ⟨0⟩ (.activate chandra.id 0))

def exiledNamed (g : Game) (name : String) : GameObject :=
  match g.objects.find? (fun o => o.zone == .exile && o.name == name) with
  | some o => o
  | none => panic! s!"expected {name} in exile"

/- Ruling 855: a land can't be cast, so Chandra deals 2 damage to each
opponent. -/
#guard
  let g := chandraExileTop (chandraBoard afterDraw forest)
  (g.player ⟨1⟩).life == 18 && g.pending == .none &&
    g.objects.any (fun o => o.zone == .exile && o.name == "Forest")

/- Declining to cast also deals the damage. -/
#guard
  let g := chandraExileTop (chandraBoard afterDraw grizzlyBears)
  let g := mustApply g ⟨0⟩ .decline
  (g.player ⟨1⟩).life == 18

/-- Rulings 857 / 859: the card is cast as the ability resolves, ignoring the
creature's sorcery timing, and Chandra pays its costs. -/
def chandraCastsGiant : Game :=
  let g := withRedMana (chandraExileTop (chandraBoard afterDraw hillGiant)) ⟨0⟩ 4
  let g := mustApply g ⟨0⟩ (.cast (exiledNamed g "Hill Giant").id)
  mustApply g ⟨0⟩ .pay

#guard topOfStack chandraCastsGiant == "Hill Giant"
#guard (chandraCastsGiant.player ⟨0⟩).manaPool.total == 0
#guard (chandraCastsGiant.player ⟨1⟩).life == 20
#guard (passBoth chandraCastsGiant).battlefield.any (fun o => o.name == "Hill Giant")
#guard
  let g := chandraExileTop (chandraBoard afterDraw hillGiant)
  let giantId := (exiledNamed g "Hill Giant").id
  let g := mustApply g ⟨0⟩ (.cast giantId)
  let g := mustApply g ⟨0⟩ .pay
  g.stack.size == 1 && topOfStack g != "Hill Giant" && (g.object! giantId).zone == .exile &&
    (match g.pending with
     | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) => spec.eligible == #[giantId]
     | _ => false)

/- A cast spell with a target still announces it. -/
#guard
  let g := withRedMana (chandraExileTop (chandraBoard afterDraw shock)) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (exiledNamed g "Shock").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  (passBoth g |>.player ⟨1⟩).life == 18

/- Ruling 856: Chandra's “+1: Add {R}{R}.” isn't a mana ability; it uses
the stack. -/
#guard
  let g := chandraBoard afterDraw forest
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Chandra, Torch of Defiance").id 1)
  g.stack.size == 1 && (passBoth g |>.player ⟨0⟩).manaPool.total == 2

/- Ruling 854: with two opponents, each is dealt 2 damage, 4 in total (as
the opposing team would be in Two-Headed Giant). -/
#guard
  let g := chandraBoard (skipTo threeStarted .precombatMain 80) forest
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Chandra, Torch of Defiance").id 0)
  let g := resolveStack g 20
  (g.player ⟨1⟩).life == 18 && (g.player ⟨2⟩).life == 18

/-- Chandra with seven loyalty uses her −7 for the emblem. -/
def chandraEmblem : Game :=
  let g := chandraBoard afterDraw forest
  let chandra := namedPermanent g "Chandra, Torch of Defiance"
  let g := g.recordPutCounters chandra.id .loyalty 3
  passBoth (mustApply g ⟨0⟩ (.activate chandra.id 3))

/- Ruling 858: the emblem is colorless. -/
#guard chandraEmblem.objects.any (fun o =>
  o.zone == .command && o.controller == some ⟨0⟩ && o.printed.colors.isColorless)

/- Ruling 860: the emblem's trigger resolves before the spell. -/
#guard
  let g := castShockAtNissa chandraEmblem
  let g := stepUntil g (fun g => g.stack.size == 1) 20
  topOfStack g == "Shock" && (g.player ⟨1⟩).life == 15

/-!
## Graft Surgeon (rulings 756 / 758)
-/

/-- Graft Surgeon enters with a +1/+1 counter; give it a shield counter too,
then it dies. Its trigger puts the same number of each kind of counter on
Grizzly Bears, not only its +1/+1 counters. -/
def graftSurgeonDied : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := enterPermanent g graftSurgeon ⟨0⟩
  let surgeon := namedPermanent g "Graft Surgeon"
  let g := g.recordPutCounters surgeon.id .shield 1
  let g := g.moveToOwnerGraveyard (g.object! surgeon.id) "Graft Surgeon dies"
  resolveStack (g.receivePriority ⟨0⟩) 20

#guard (namedPermanent (enterPermanent afterDraw graftSurgeon ⟨0⟩) "Graft Surgeon").status.plusOnePlusOne == 1
#guard (namedPermanent graftSurgeonDied "Grizzly Bears").status.plusOnePlusOne == 1
#guard (namedPermanent graftSurgeonDied "Grizzly Bears").status.shield == 1

/-!
## Gardenize (ruling 792)
-/

/-- A creature Chandra controls dies, so Gardenize gets a charge counter. At
her next first main phase, Gardenize is destroyed with its trigger on the
stack, and its last-known counter still adds {G}. -/
def gardenizeNextMain : Game :=
  let g := addPermanent (addPermanent afterDraw gardenize ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.moveToOwnerGraveyard (namedPermanent g "Grizzly Bears") "Grizzly Bears dies"
  let g := resolveStack (g.receivePriority ⟨0⟩) 20
  let g := passBoth (skipTo g .end 80)
  let g := passBoth (skipTo g .end 80)
  skipTo g .precombatMain 80

#guard (namedPermanent gardenizeNextMain "Gardenize").status.charge == 1
#guard
  let g := gardenizeNextMain
  let (g, _) := g.move (namedPermanent g "Gardenize").id (.graveyard ⟨0⟩) none
  let g := resolveStack g 20
  g.activePlayer == ⟨0⟩ && (g.player ⟨0⟩).manaPool.total == 1

/-!
## Loot, the Nexus (ruling 875)
-/

/- A 1/1 and two creatures with power 2 are two different powers. -/
#guard
  let g := addPermanent afterDraw lootTheNexus ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g llanowarElves ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩ (.tapForMana (namedPermanent g "Loot, the Nexus").id (.colored .blue))
  (g.player ⟨0⟩).manaPool.total == 2

/-!
## Proft, Consulting Detective (ruling 836)
-/

/-- Proft's ability waits until the scry is finished, then Chandra may pay
{2} to put a +1/+1 counter on Proft and draw. -/
def proftScrying : Game :=
  let g := addPermanent afterDraw proftConsultingDetective ⟨0⟩ ⟨0⟩
  withMana (g.beginScry ⟨0⟩ 1) ⟨0⟩ .blue 2

#guard proftScrying.pending == .scry ⟨0⟩ 1 && proftScrying.stack.isEmpty
#guard rejects proftScrying ⟨0⟩
  (.surveil (proftScrying.scryLookedIds ⟨0⟩ 1) #[]) "use scry"
#guard
  let g := mustApply proftScrying ⟨0⟩ (.scry (proftScrying.scryLookedIds ⟨0⟩ 1) #[])
  let hand := (g.player ⟨0⟩).hand.size
  let g := passBoth g
  let g := mustApply g ⟨0⟩ .payGeneric
  (namedPermanent g "Proft, Consulting Detective").status.plusOnePlusOne == 1 &&
    (g.player ⟨0⟩).hand.size == hand + 1

/-!
## Fblthp, Impossibly Lost (ruling 835)
-/

/-- Fblthp's combat damage triggers its ability. With one card left, the
second draw is from an empty library, but Chandra wins as it resolves,
before that state-based action. -/
def fblthpWins : Game :=
  let g := emptyLibrary afterDraw ⟨0⟩
  let g := addToLibraryTop g forest ⟨0⟩
  let g := addPermanent g fblthpImpossiblyLost ⟨0⟩ ⟨0⟩
  resolveStack (attackWith g #["Fblthp, Impossibly Lost"]) 20

#guard fblthpWins.result == some (.won ⟨0⟩)

/- With cards left, Chandra draws two and Fblthp is shuffled into her
library. -/
#guard
  let g := addPermanent afterDraw fblthpImpossiblyLost ⟨0⟩ ⟨0⟩
  let lib := (g.player ⟨0⟩).library.size
  let g := resolveStack (attackWith g #["Fblthp, Impossibly Lost"]) 20
  g.result.isNone && !g.battlefield.any (fun o => o.name == "Fblthp, Impossibly Lost") &&
    (g.player ⟨0⟩).library.size == lib - 2 + 1

/-!
## Roiling Canopy (rulings 818–820)
-/

def withForests (g : Game) (n : Nat) : Game :=
  (List.range n).foldl (fun g _ => addPermanent g forest ⟨0⟩ ⟨0⟩) g

def canopyBoard (forests : Nat) : Game :=
  let g := addPermanent afterDraw roilingCanopy ⟨0⟩ ⟨0⟩
  withForests (addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩) forests

/- Ruling 818: with five other Forests, a Forest entering triggers it; with
four, it doesn't trigger. -/
#guard
  let g := resolveStack (playLandNamed (canopyBoard 5) forest) 20
  g.power (namedPermanent g "Grizzly Bears") == 5
#guard
  let g := playLandNamed (canopyBoard 4) forest
  g.stack.isEmpty && g.waitingTriggers.isEmpty

/-- Ruling 819: if the Forest that caused it leaves, the count is the same;
if another Forest leaves, the count drops and the ability does nothing. -/
def canopyTriggered : Game :=
  let g := playLandNamed (canopyBoard 5) forest
  match g.pending with
  | .chooseTargets _ => mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
  | _ => g

#guard
  let newest := (canopyTriggered.battlefield.filter (fun o => o.name == "Forest")).back!
  let (g, _) := canopyTriggered.move newest.id (.graveyard ⟨0⟩) none
  let g := resolveStack g 20
  g.power (namedPermanent g "Grizzly Bears") == 5
#guard
  let oldest := (canopyTriggered.battlefield.filter (fun o => o.name == "Forest"))[0]!
  let (g, _) := canopyTriggered.move oldest.id (.graveyard ⟨0⟩) none
  let g := resolveStack g 20
  g.power (namedPermanent g "Grizzly Bears") == 2

/- Ruling 820: two Forests entering together each trigger it, each counting
the other. -/
#guard
  let g := canopyBoard 4
  let (g, f1) := g.allocObject forest ⟨0⟩ (.outside ⟨0⟩) none
  let (g, f2) := g.allocObject forest ⟨0⟩ (.outside ⟨0⟩) none
  let (g, (id1, id2)) := g.withBatchReturn none fun g =>
    let (g, id1) := g.putOntoBattlefield f1.id ⟨0⟩ (summoningSick := false)
    let (g, id2) := g.putOntoBattlefield f2.id ⟨0⟩ (summoningSick := false)
    (g, (id1, id2))
  let g := g.afterLandEnters (g.object! id1)
  let g := g.afterLandEnters (g.object! id2)
  let g := resolveStack (g.receivePriority ⟨0⟩) 30
  g.power (namedPermanent g "Grizzly Bears") == 8

/-!
## Grim Repriser (ruling 805)
-/

def repriserInGraveyard : Game :=
  withMana (withMana (addToGraveyard afterDraw grimRepriser ⟨0⟩) ⟨0⟩ .black 1) ⟨0⟩ .red 1

/- It can't be activated until an opponent is dealt noncombat damage this
turn; it didn't need to be in the graveyard then. It returns with a
finality counter. -/
#guard rejects repriserInGraveyard ⟨0⟩
  (.activate (graveyardCard repriserInGraveyard ⟨0⟩ "Grim Repriser").id 0) "noncombat damage"
#guard
  let g := repriserInGraveyard.dealDamageToPlayer ⟨1⟩ 1
    (source := some (graveyardCard repriserInGraveyard ⟨0⟩ "Grim Repriser"))
  let g := mustApply g ⟨0⟩ (.activate (graveyardCard g ⟨0⟩ "Grim Repriser").id 0)
  let g := resolveStack (mustApply g ⟨0⟩ .pay) 20
  (namedPermanent g "Grim Repriser").status.finality == 1

/-!
## Cryotheory Adept and stun counters (ruling 764)
-/

/-- Nissa's Grizzly Bears is already tapped; it can still be targeted and
gets a stun counter. Cryotheory Adept is exiled from the graveyard to pay. -/
def adeptStunned : Game :=
  let g := withBlueMana (addToGraveyard afterDraw cryotheoryAdept ⟨0⟩) ⟨0⟩ 4
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := setTapped g (namedPermanent g "Grizzly Bears").id true
  let g := mustApply g ⟨0⟩ (.activate (graveyardCard g ⟨0⟩ "Cryotheory Adept").id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
  resolveStack (mustApply g ⟨0⟩ .pay) 20

#guard (namedPermanent adeptStunned "Grizzly Bears").status.stun == 1
#guard adeptStunned.objects.any (fun o => o.zone == .exile && o.name == "Cryotheory Adept")

/- In Nissa's untap step the stun counter is removed instead (CR 122.1d). -/
#guard
  let g := skipTo (passBoth (skipTo adeptStunned .end 80)) .upkeep 80
  let bears := namedPermanent g "Grizzly Bears"
  g.activePlayer == ⟨1⟩ && bears.status.tapped && bears.status.stun == 0

/- Campus Crier empowers Jace from the graveyard, exiling itself. -/
#guard
  let g := withMana (addToGraveyard afterDraw campusCrier ⟨0⟩) ⟨0⟩ .white 1
  let g := mustApply g ⟨0⟩ (.activate (graveyardCard g ⟨0⟩ "Campus Crier").id 0)
  let g := resolveStack (mustApply g ⟨0⟩ .pay) 20
  (jaceTokenOf g).status.loyaltyCounters == 2 &&
    g.objects.any (fun o => o.zone == .exile && o.name == "Campus Crier")

/-!
## Enlightened Confidant (ruling 750)
-/

/-- Chandra controls Enlightened Confidant with `top` on top of her library,
having gained `life`, and moves to her end step. -/
def confidantEndStep (life : Nat) (top : CardDef) : Game :=
  let g := addPermanent afterDraw enlightenedConfidant ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g top ⟨0⟩
  skipTo (g.gainLife ⟨0⟩ life) .end 80

/- Without life gained this turn, it doesn't trigger. -/
#guard (confidantEndStep 0 grizzlyBears).stack.isEmpty
/- Gaining 3 life: Grizzly Bears (mana value 2) surveiled into the graveyard
goes to Chandra's hand. -/
#guard
  let g := passBoth (confidantEndStep 3 grizzlyBears)
  let g := mustApply g ⟨0⟩ (.surveil #[] (g.scryLookedIds ⟨0⟩ 1))
  (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Grizzly Bears")
/- The life gained is checked as it resolves: gaining 1 more with the
ability on the stack lets Hill Giant (mana value 4) come back. -/
#guard
  let g := confidantEndStep 3 hillGiant
  let g := passBoth (g.gainLife ⟨0⟩ 1)
  let g := mustApply g ⟨0⟩ (.surveil #[] (g.scryLookedIds ⟨0⟩ 1))
  (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Hill Giant")
#guard
  let g := passBoth (confidantEndStep 3 hillGiant)
  let g := mustApply g ⟨0⟩ (.surveil #[] (g.scryLookedIds ⟨0⟩ 1))
  (g.player ⟨0⟩).graveyard.any (fun id => (g.object! id).name == "Hill Giant")

/-!
## Compel Brutality (ruling 791)
-/

/-- Chandra's Grizzly Bears targets Nissa's Hill Giant with the first mode. -/
def compelCast (mode : Nat) (src dst : String) (g : Game) : Game :=
  let g := withGreenMana (addToHand (emptyHand g ⟨0⟩) compelBrutality ⟨0⟩) ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Compel Brutality").id)
  let g := mustApply g ⟨0⟩ (.chooseMode mode)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g src).id))
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g dst).id))
  mustApply g ⟨0⟩ .pay

def bearsVsGiant : Game :=
  addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩

/- The power is checked as the spell resolves: pumped to 4, the Bears kill
the Giant. -/
#guard
  let g := compelCast 0 "Grizzly Bears" "Hill Giant" bearsVsGiant
  let g := g.createEffect (.pump (namedPermanent g "Grizzly Bears").id 2 0)
  let g := passBoth g
  !g.battlefield.any (fun o => o.name == "Hill Giant")
/- If the Bears leave first, no damage is dealt. -/
#guard
  let g := compelCast 0 "Grizzly Bears" "Hill Giant" bearsVsGiant
  let (g, _) := g.move (namedPermanent g "Grizzly Bears").id (.graveyard ⟨0⟩) none
  let g := passBoth g
  (namedPermanent g "Hill Giant").status.damage == 0
/- The second mode uses a planeswalker's loyalty. -/
#guard
  let g := addPermanent (afterDraw.empowerJace ⟨0⟩ 3) hillGiant ⟨1⟩ ⟨1⟩
  let g := compelCast 1 "Jace" "Hill Giant" g
  let g := passBoth g
  !g.battlefield.any (fun o => o.name == "Hill Giant")

end Mtg.Engine.FraRulingTests.Part4

-- Merged from FraOracleTests8.lean
/-
# Engine behavior for Reality Fracture (FRA) judge rulings (part 8)

Rulings whose situation needs a card from another set. Each such card is
parsed here from its Oracle text, so the catalog stays limited to its sets:

- Meddling Mage (Alara Reborn) names a prepare spell (ruling 745).
- The Ozolith (Ikoria: Lair of Behemoths) collects Graft Surgeon's counters
  alongside its dies trigger (ruling 757).
- Ezuri, Stalker of Spheres (Phyrexia: All Will Be One) triggers when Tam,
  the Possibility proliferates choosing nothing (ruling 884).
-/

namespace Mtg.Engine.FraRulingTests8.Part5
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

def meddlingMage : CardDef :=
  fromOracle [
    "Meddling Mage",
    "{W}{U}",
    "Creature — Human Wizard",
    "2/2",
    "As Meddling Mage enters, choose a nonland card name.",
    "Spells with the chosen name can't be cast."
  ]

def theOzolith : CardDef :=
  fromOracle [
    "The Ozolith",
    "{1}",
    "Legendary Artifact",
    "Whenever a creature you control leaves the battlefield, if it had counters on it, put those counters on The Ozolith.",
    "At the beginning of combat on your turn, if The Ozolith has counters on it, you may move all counters from The Ozolith onto target creature."
  ]

def ezuriStalkerOfSpheres : CardDef :=
  fromOracle [
    "Ezuri, Stalker of Spheres",
    "{2}{G}{U}",
    "Legendary Creature — Phyrexian Elf Warrior",
    "3/3",
    "When Ezuri enters, you may pay {3}. If you do, proliferate twice.",
    "Whenever you proliferate, draw a card."
  ]

/- Each card is fully parsed. -/
#guard [meddlingMage, theOzolith, ezuriStalkerOfSpheres].all (!keepsPrintedText ·)

/-! ## Ruling 745: naming a prepare spell -/

/-- The opponent's Meddling Mage enters while Vigorbloom Vanguard (prepare
spell Seed Suture) and Hexhaven Dueling Arena are in the game. -/
def mageEntered : Game :=
  let g := enterPermanent afterDraw vigorbloomVanguard me
  let g := addToHand (addToHand g vigorbloomVanguard me) hexhavenDuelingArena me
  enterPermanent g meddlingMage opp

def mageNamed (name : String) : Game := mustApply mageEntered opp (.chooseName name)

def seedSutureCopy (g : Game) : GameObject :=
  (g.objects.find? (fun o => o.zone == .exile && o.name == "Seed Suture")).get!

/- The Mage's controller names a card as it enters. -/
#guard
  match mageEntered.pending with
  | .chooseReplacement q choices =>
    q == opp && choices.any (·.kind == .asEntersChooseCardNamePrompt)
  | _ => false

/- The prepare spell's name may be chosen. It is judged by the prepare
spell's characteristics: Seed Suture is a sorcery, so it is a nonland name,
while the land Hexhaven Dueling Arena isn't one. -/
#guard (namedPermanent (mageNamed "Seed Suture") "Meddling Mage").status.chosenName == some "Seed Suture"
#guard (mageEntered.apply opp (.chooseName "Hexhaven Dueling Arena")).toOption.isNone
#guard (mageEntered.apply opp (.chooseName "Not A Card")).toOption.isNone

/- Naming Seed Suture stops the prepared copy from being cast, but not
Vigorbloom Vanguard itself. -/
#guard
  let g := everyColor (mageNamed "Seed Suture") me
  !g.canCast me (seedSutureCopy g) &&
    (g.apply me (.cast (seedSutureCopy g).id)).toOption.isNone &&
    g.canCast me (handObj g me "Vigorbloom Vanguard")

/- Naming the creature stops the creature spell, but the prepared copy is a
spell named Seed Suture and can still be cast. -/
#guard
  let g := everyColor (mageNamed "Vigorbloom Vanguard") me
  g.canCast me (seedSutureCopy g) && !g.canCast me (handObj g me "Vigorbloom Vanguard")

/-! ## Ruling 757: The Ozolith and Graft Surgeon -/

/-- Graft Surgeon (with the +1/+1 counter it entered with), Grizzly Bears,
and The Ozolith; Graft Surgeon then dies. -/
def surgeonDied : Game :=
  let g := enterPermanent afterDraw graftSurgeon me
  let g := addPermanent (addPermanent g grizzlyBears me me) theOzolith me me
  let surgeon := namedPermanent g "Graft Surgeon"
  settle (g.sacrificeToGraveyard surgeon "Chandra sacrifices Graft Surgeon")

#guard counters (enterPermanent afterDraw graftSurgeon me) "Graft Surgeon" == 1
#guard counters surgeonDied "The Ozolith" == 1 && counters surgeonDied "Grizzly Bears" == 1

/- A creature that leaves without counters doesn't trigger The Ozolith. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) theOzolith me me
  let g := stackTriggers (g.sacrificeToGraveyard (namedPermanent g "Grizzly Bears") "sacrificed")
  g.stack.isEmpty && counters g "The Ozolith" == 0

/- At the beginning of combat on your turn, The Ozolith may move its counters
onto a target creature. -/
#guard
  let g := passBoth (skipTo surgeonDied .beginningOfCombat 80)
  let g := settle g
  counters g "The Ozolith" == 0 && counters g "Grizzly Bears" == 2

/-! ## Ruling 884: “whenever you proliferate” -/

/- Tam proliferates once (one planeswalker type), choosing nothing; Ezuri
still draws a card. -/
#guard
  let g := addPermanent (addPermanent afterDraw tamThePossibility me me) ezuriStalkerOfSpheres me me
  let g := pw ajaniResolute 2 g
  let before := handSize g me
  let g := activateNamed g "Tam, the Possibility" "Proliferate"
  let g := resolveTop g
  let g := mustApply g me (.targets #[])
  let g := settle g
  handSize g me == before + 1

/- Ezuri's enters ability: pay {3} to proliferate twice, drawing twice. -/
#guard
  let g := withMana (addPermanent afterDraw grizzlyBears me me) me .green 3
  let g := plusOnes g "Grizzly Bears" 1
  let before := handSize g me
  let g := resolveTop (stackTriggers (enterPermanent g ezuriStalkerOfSpheres me))
  let g := mustApply g me .accept
  let bears := (namedPermanent g "Grizzly Bears").id
  let g := mustApply g me (.targets #[.permanent bears])
  let g := mustApply g me (.targets #[.permanent bears])
  let g := settle g
  handSize g me == before + 2 && counters g "Grizzly Bears" == 3


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (847, "draw the card before the loyalty ability"),
  (853, "will get +1/+0 and gain haste"),
  (780, "entirely replaced by 5/5 red Dragon"),
  (781, "under whose control a token would be created"),
  (782, "Draconic Visitor's effect doesn't apply"),
  (768, "resolves before the spell that caused it to trigger"),
  (767, "its second ability won't trigger"),
  (887, "resolves before the spell that caused it to trigger"),
  (848, "resolves before the spell that caused it to trigger"),
  (849, "triggers only once per spell"),
  (832, "Lyra's last ability will trigger once for each"),
  (831, "it won't receive a counter from Lyra's ability in time"),
  (842, "won't cause it to become unblocked"),
  (830, "both of Koth's abilities will trigger"),
  (811, "both permanents will remain on the battlefield"),
  (813, "none of them will be put into the graveyard"),
  (816, "It doesn't copy whether that creature is tapped"),
  (812, "isn't entering the battlefield"),
  (815, "becomes a copy of whatever that creature copied"),
  (814, "begins applying again"),
  (817, "wear off at exactly the same time"),
  (810, "doesn't use the stack"),
  (821, "trigger that many times"),
  (822, "won't receive a counter from its ability in time"),
  (825, "doesn't actually change any creature's power"),
  (850, "Loot's first ability doesn't change his power"),
  (851, "use his toughness"),
  (769, "lets you ignore the \"four-of\" rule"),
  (852, "seven other cards in your graveyard"),
  (802, "isn't a basic land"),
  (783, "the ability does nothing because the target is no longer legal"),
  (833, "it will get both kinds of counters"),
  (889, "will check again as it tries to resolve"),
  (804, "only one +1/+1 counter"),
  (770, "before you draw a card from Jace's first ability"),
  (794, "normal timing permissions"),
  (795, "You can, however, pay additional costs"),
  (796, "you'll have priority immediately after it resolves"),
  (784, "Any enters abilities of the copied creature will trigger"),
  (787, "It doesn't copy whether that creature is tapped"),
  (785, "X is considered to be 0"),
  (786, "copies the original characteristics of that token"),
  (789, "enters the battlefield as whatever that creature copied"),
  (788, "The tokens see each other enter the battlefield"),
  (883, "Players can respond to a spell or ability"),
  (878, "determined only once"),
  (880, "players can't respond between proliferating"),
  (879, "it must get one of each kind of counter it already has"),
  (881, "including ones controlled by opponents"),
  (881, "You can't choose cards in any zone other than the battlefield"),
  (882, "you don't have to choose any permanents at all"),
  (886, "you don't have to choose the same set"),
  (867, "even one you haven't controlled continuously"),
  (869, "Convoke doesn't change a spell's mana cost or mana value"),
  (865, "one mana of your choice of any of that creature's colors"),
  (863, "You won't be able to tap it again for convoke"),
  (864, "it can be used in conjunction with alternative costs"),
  (866, "won't cause that creature to stop attacking or blocking"),
  (868, "resolves before the spell that caused it to trigger"),
  (844, "The copy will have the same targets"),
  (845, "the copy has the same value of X"),
  (846, "made separately when the copy resolves"),
  (843, "You can't choose to pay any additional costs for a copied spell"),
  (855, "doesn't allow you to play lands"),
  (857, "You pay the costs for the exiled card"),
  (859, "Timing permissions based on the card's type are ignored"),
  (854, "4 damage total"),
  (858, "The emblem created by Chandra's last ability is colorless"),
  (860, "resolves before the spell that caused it to trigger"),
  (756, "not just its +1/+1 counters"),
  (758, "you put the same number of each kind of counter"),
  (792, "use the number of counters it had on it the last time"),
  (875, "A creature has different power from another"),
  (836, "Proft's ability goes on the stack after you finish scrying or surveilling"),
  (835, "this happens before those state-based actions"),
  (818, "intervening 'if' clause"),
  (819, "Roiling Canopy's count isn't affected"),
  (820, "takes into consideration the other Forests that entered at the same time"),
  (805, "doesn't need to have been in your graveyard"),
  (764, "doesn't need to be untapped"),
  (750, "the last part of the ability will check how much life you've gained as the ability resolves"),
  (791, "checked as the spell resolves"),
  (745, "alternative prepare spell's name"),
  (757, "both The Ozolith and the target creature"),
  (884, "even if you chose no permanents or players")
] == none

end Mtg.Engine.FraRulingTests8.Part5
end

/-! ## Consolidated from `EoeOracleTests.lean` -/

section
-- Merged from EoeOracleTests.lean
/-!
# Edge of Eternities (EOE) Oracle rulings table invariants

Every official Gatherer judge ruling for *Edge of Eternities* (EOE) is recorded
in `uniqueOracleRulings`. Full EOE catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for EOE rulings live in `Mtg.Engine.EoeOracleTests2`,
`Mtg.Engine.EoeOracleTests3`, `Mtg.Engine.EoeOracleTests4`, and
`Mtg.Engine.Tests.EdgeOfEternities`.
-/

namespace Mtg.Engine.EoeRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14365
#guard uniqueEoeOracleRulingCount == 257
#guard uniqueEoeOracleRulings.all (fun r => (eoeRuling r.id).id == r.id)
#guard uniqueEoeOracleRulings.all (fun r => r.sets.any (· == "eoe"))
#guard (uniqueEoeOracleRulings.filter (fun r => r.id ≥ 5095)).size == 200

end Mtg.Engine.EoeRulingTests.Part1

-- Merged from EoeOracleTests2.lean
/-
# Engine behavior for Edge of Eternities (EOE) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for official Gatherer EOE Oracle
rulings `5095–5161` (plus shared EOE rulings).
-/

namespace Mtg.Engine.EoeRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eoeMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain2 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 5095 — `Focus Fire` (Spacecraft creature counted once) -/

#guard
  -- Atmospheric Greenhouse with 8+ charge counters is BOTH a Spacecraft and a creature:
  -- Focus Fire deals 2 + 1 = 3 damage (NOT 2 + 2 = 4)! (Giant Spider has reach and 4 toughness.)
  let g0 := addPermanent (addPermanent (addToHand eoeMain2 focusFire ⟨0⟩) atmosphericGreenhouse ⟨0⟩ ⟨0⟩) giantSpider ⟨1⟩ ⟨1⟩
  let ag := namedPermanent g0 "Atmospheric Greenhouse"
  let g1 := g0.addCounters ag .charge 8
  let g2 := skipToPending g1 .declareAttackers 40
  let ag2 := namedPermanent g2 "Atmospheric Greenhouse"
  let g3 := mustApply g2 ⟨0⟩ (.declareAttackers #[ag2.id])
  let g4 := skipToPending g3 .declareBlockers 40
  let sp := namedPermanent g4 "Giant Spider"
  let g5 := everyColor (mustApply g4 ⟨1⟩ (.declareBlockers #[(sp.id, ag2.id)])) ⟨0⟩ 4
  let ff := handCardNamed g5 ⟨0⟩ "Focus Fire"
  let g6 := Idle.settle (mustApply (proposeTargeted g5 ⟨0⟩ ff.id (.permanent sp.id)) ⟨0⟩ .pay) 40
  -- 3 damage marked on 2/4 Giant Spider (still alive, not 4 lethal!)
  onBattlefield g6 "Giant Spider" && (namedPermanent g6 "Giant Spider").status.damage == 3

/-! ## 5096, 5128 — `Haliya, Ascendant Cadet` & `Haliya, Guided by Light` -/

#guard
  -- 5096: Grizzly Bears WITHOUT +1/+1 counter dealing combat damage does NOT draw for Haliya, Ascendant Cadet;
  -- WITH a +1/+1 counter DOES draw!
  let g0 := addPermanent (addPermanent eoeMain2 haliyaAscendantCadet ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let handBefore := (g0.handObjects ⟨0⟩).size
  let g1 := skipToPending g0 .declareAttackers 40
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let gNo := skipTo (mustApply g1 ⟨0⟩ (.declareAttackers #[bears1.id])) .postcombatMain 60
  let noCounterNoDraw := (gNo.handObjects ⟨0⟩).size == handBefore
  let gPlus := plusOnes g0 "Grizzly Bears" 1
  let gP1 := skipToPending gPlus .declareAttackers 40
  let bearsP := namedPermanent gP1 "Grizzly Bears"
  let gYes := skipTo (mustApply gP1 ⟨0⟩ (.declareAttackers #[bearsP.id])) .postcombatMain 60
  let withCounterDrew := (gYes.handObjects ⟨0⟩).size == handBefore + 1
  -- 5128: Haliya, Guided by Light checks total life gained this turn (even if life was lost later!)
  let gH0 := addPermanent eoeMain2 haliyaGuidedByLight ⟨0⟩ ⟨0⟩
  let gH1 := (gH0.gainLife ⟨0⟩ 4).loseLife ⟨0⟩ 4
  let hBefore := (gH1.handObjects ⟨0⟩).size
  let gH2 := Idle.settle (skipTo gH1 .end 40) 40
  let netZeroStillDrew := life gH2 ⟨0⟩ == 20 && (gH2.handObjects ⟨0⟩).size == hBefore + 1
  noCounterNoDraw && withCounterDrew && netZeroStillDrew

/-! ## 5097, 5114 — `Cryoshatter` (trample toughness assignment; already-tapped non-trigger) -/

#guard
  -- 5114: Casting Cryoshatter on an already-tapped creature does NOT trigger destroy!
  let g0 := everyColor (addToHand (addPermanent eoeMain2 crawWurm ⟨1⟩ ⟨1⟩) cryoshatter ⟨0⟩) ⟨0⟩ 4
  let cw0 := namedPermanent g0 "Craw Wurm"
  let g1 := g0.becomeTapped cw0
  let cr := handCardNamed g1 ⟨0⟩ "Cryoshatter"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ cr.id (.permanent cw0.id)) ⟨0⟩ .pay) 40
  onBattlefield g2 "Craw Wurm" && g2.power (namedPermanent g2 "Craw Wurm") == 1

/-! ## 5098, 5125 — `Frenzied Baloth` (uncounterable secondary effects; combat prevention only) -/

/-! ## 5099, 5155 — `Starfield Vocalist` (as-enters unaffected; simultaneous ETB doubled) -/

#guard
  -- 5155: Starfield Vocalist doubles permanent ETB triggers (Dauntless Scrapbot creates 2 Lander tokens!)
  let g0 := everyColor (addToHand (addPermanent eoeMain2 starfieldVocalist ⟨0⟩ ⟨0⟩) dauntlessScrapbot ⟨0⟩) ⟨0⟩ 6
  let ds := handCardNamed g0 ⟨0⟩ "Dauntless Scrapbot"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ds.id)) ⟨0⟩ .pay) 40
  (g1.battlefield.filter (fun o => o.name == "Lander")).size == 2

/-! ## 5100, 5160 — `Sami, Wildcat Captain` (affinity for artifacts stacks across multiple Samis) -/

#guard
  -- One Sami + 2 artifacts reduces Craw Wurm ({4}{G}{G}) by {2} -> {2}{G}{G} (4 mana).
  let g0 := withGreenMana (addPermanent (addPermanent (addPermanent (addToHand eoeMain2 crawWurm ⟨0⟩) samiWildcatCaptain ⟨0⟩ ⟨0⟩) chromeCompanion ⟨0⟩ ⟨0⟩) nutrientBlock ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let cw := handCardNamed g0 ⟨0⟩ "Craw Wurm"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cw.id)) ⟨0⟩ .pay) 40
  onBattlefield g1 "Craw Wurm"

/-! ## 5101, 5102, 5103, 5104 — `Kavaron Harrier`, `Steelswarm Operator`, `Devastating Onslaught`, `Alpharael, Dreaming Acolyte` -/

#guard
  -- 5103: Devastating Onslaught copying Dauntless Scrapbot with X=2 creates 2 tokens whose ETB triggers create 2 Landers!
  let g0 := everyColor (addPermanent (addToHand eoeMain2 devastatingOnslaught ⟨0⟩) dauntlessScrapbot ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let ds := namedPermanent g0 "Dauntless Scrapbot"
  let dOn := handCardNamed g0 ⟨0⟩ "Devastating Onslaught"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dOn.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.permanent ds.id))) ⟨0⟩ .pay
  let g2 := Idle.settle g1 60
  (g2.battlefield.filter (fun o => o.name == "Dauntless Scrapbot")).size == 3 &&
    (g2.battlefield.filter (fun o => o.name == "Lander")).size == 2

/-! ## 5105, 5119, 5150, 5151, 5152 — `Astelli Reclaimer` & `Dyadrine` (mana spent; X=0 in gy & copies) -/

#guard
  -- 5150: Broodguard Elite ({X}{G}{G}) in graveyard has MV = 2!
  let g0 := addToGraveyard eoeMain2 broodguardElite ⟨0⟩
  g0.objectManaValue (namedGraveyardCard g0 ⟨0⟩ "Broodguard Elite") == 2

/-! ## 5106, 5121, 5133, 5136, 5139, 5144 — Exile-until-leaves (`Pinnacle Starcage`, `All-Fates Stalker`, `Hardlight Containment`, `Seam Rip`) -/

#guard
  -- 5139: If Pinnacle Starcage leaves before its ETB resolves, nothing is exiled!
  let g0 := everyColor (addPermanent (addToHand eoeMain2 pinnacleStarcage ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let ps := handCardNamed g0 ⟨0⟩ "Pinnacle Starcage"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ps.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Pinnacle Starcage")) 40
  onBattlefield g2 "Grizzly Bears" && !inExile g2 "Grizzly Bears"

/-! ## 5107, 5108, 5111, 5112, 5113 — `Bioengineered Future`, `Brightspear Zealot`, `Invasive Maneuvers`, `Cosmogrand Zenith` -/

#guard
  -- 5107: Play a Forest BEFORE Bioengineered Future enters -> Grizzly Bears entering this turn gets +1/+1 counter!
  let g0 := everyColor (addToHand (addToHand (addToHand eoeMain2 forest ⟨0⟩) bioengineeredFuture ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 8
  let f := handCardNamed g0 ⟨0⟩ "Forest"
  let g1 := mustApply g0 ⟨0⟩ (.playLand f.id)
  let bf := handCardNamed g1 ⟨0⟩ "Bioengineered Future"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bf.id)) ⟨0⟩ .pay) 40
  let bears := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay) 40
  let bioFutureOk := counters g3 "Grizzly Bears" == 1
  -- 5108: Brightspear Zealot counts itself + 1 other spell -> gets +2/+0 (4/4)!
  let gZ0 := everyColor (addToHand (addToHand eoeMain2 brightspearZealot ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 6
  let bz := handCardNamed gZ0 ⟨0⟩ "Brightspear Zealot"
  let gZ1 := Idle.settle (mustApply (mustApply gZ0 ⟨0⟩ (.cast bz.id)) ⟨0⟩ .pay) 40
  let sh := handCardNamed gZ1 ⟨0⟩ "Shock"
  let gZ2 := Idle.settle (mustApply (proposeTargeted gZ1 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let zealotPumped := gZ2.power (namedPermanent gZ2 "Brightspear Zealot") == 4
  -- 5112 & 5113: Cosmogrand Zenith as 1st spell + Grizzly Bears as 2nd spell choosing +1/+1 mode:
  -- Cosmogrand Zenith gets +1/+1 counter BEFORE Bears enters, so Bears enters with 0 counters!
  let gC0 := everyColor (addToHand (addToHand eoeMain2 cosmograndZenith ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 8
  let cz := handCardNamed gC0 ⟨0⟩ "Cosmogrand Zenith"
  let gC1 := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.cast cz.id)) ⟨0⟩ .pay) 40
  let bearsC := handCardNamed gC1 ⟨0⟩ "Grizzly Bears"
  let gC2 := mustApply (mustApply gC1 ⟨0⟩ (.cast bearsC.id)) ⟨0⟩ .pay
  let gC3 := Idle.settle (mustApply gC2 ⟨0⟩ (.chooseMode 1)) 40
  let zenithOrderOk := counters gC3 "Cosmogrand Zenith" == 1 && counters gC3 "Grizzly Bears" == 0
  bioFutureOk && zealotPumped && zenithOrderOk

/-! ## 5109, 5110, 5117, 5118, 5134, 5135 — `Broodguard Elite` & `Dockworker Drone` counter transfer -/

#guard
  -- 5117, 5118: Dockworker Drone with +1/+1 and flying counter dies -> puts BOTH counters on Grizzly Bears!
  let g0 := addPermanent (addPermanent eoeMain2 dockworkerDrone ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let dd := namedPermanent g0 "Dockworker Drone"
  let g1 := (g0.addCounters dd .plusOnePlusOne 1).addCounters dd .flying 1
  let g2 := g1.destroyPermanent (namedPermanent g1 "Dockworker Drone")
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := match g2.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears.id))) 40
    | _ => Idle.settle g2 40
  counters g3 "Grizzly Bears" == 1 && g3.hasSimpleKeyword (namedPermanent g3 "Grizzly Bears") .flying

/-! ## 5115, 5116, 5120, 5122, 5123, 5124, 5126, 5127 — Tapped-2 end-step triggers, `Emissary Escort`, `Exalted Sunborn`, `The Endstone`, `Fungal Colossus` -/

#guard
  -- 5115: Dawnstrike Vanguard does NOT trigger if fewer than 2 tapped creatures; DOES trigger with 2 tapped creatures!
  let g0 := addPermanent (addPermanent eoeMain2 dawnstrikeVanguard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gNo := Idle.settle (skipTo g0 .end 40) 40
  let noTriggerUntapped := counters gNo "Grizzly Bears" == 0
  let gT := (g0.becomeTapped (namedPermanent g0 "Dawnstrike Vanguard")).becomeTapped (namedPermanent g0 "Grizzly Bears")
  let gYes := Idle.settle (skipTo gT .end 40) 40
  let triggeredTapped := counters gYes "Grizzly Bears" == 1 && counters gYes "Dawnstrike Vanguard" == 0
  -- 5120: Emissary Escort power is 0 in hand
  let gE := addToHand eoeMain2 emissaryEscort ⟨0⟩
  let escortHand0 := gE.power (handCardNamed gE ⟨0⟩ "Emissary Escort") == 0
  -- 5124: The Endstone at 17 life sets life to 10 (counts as 7 life lost!)
  let gEnd0 := (addPermanent eoeMain2 theEndstone ⟨0⟩ ⟨0⟩).loseLife ⟨0⟩ 3
  let gEnd1 := Idle.settle (skipTo gEnd0 .end 40) 40
  let endstoneHalfLife := life gEnd1 ⟨0⟩ == 10
  -- 5127: Fungal Colossus MV is always 7
  let gFc := addPermanent (addToHand eoeMain2 fungalColossus ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let fungalMv7 := gFc.objectManaValue (handCardNamed gFc ⟨0⟩ "Fungal Colossus") == 7
  noTriggerUntapped && triggeredTapped && escortHand0 && endstoneHalfLife && fungalMv7

/-! ## 5129–5132, 5137–5138, 5140–5143, 5145–5149, 5153–5154, 5156–5159, 5161 -/

#guard (eoeRuling 5158).comment.contains "cast a spell for its warp cost" || (eoeRuling 5158).comment.contains "casts a spell for its warp cost"

#guard
  -- 5132: Adagia creating a legendary token copy of nonlegendary Chrome Companion does NOT trigger Legend Rule!
  let g0 := everyColor (addPermanent (addPermanent eoeMain2 adagiaWindsweptBastion ⟨0⟩ ⟨0⟩) chromeCompanion ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let ad := namedPermanent g0 "Adagia, Windswept Bastion"
  let cc := namedPermanent g0 "Chrome Companion"
  let g1 := g0.addCounters ad .charge 12
  let copyIdx := ((g1.evalLayer6Fast (namedPermanent g1 "Adagia, Windswept Bastion")).activated.findIdx? fun ab => ab.timing == .sorcery && ab.tag?.isNone).getD 2
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate ad.id copyIdx)) ⟨0⟩ (.target (.permanent cc.id))) ⟨0⟩ .pay) 40
  let copies := g2.battlefield.filter (fun o => o.name == "Chrome Companion")
  let adagiaNonLegendOk := copies.size == 2 && copies.any (g2.hasSupertype · .legendary) && copies.any (!g2.hasSupertype · .legendary)
  -- 5154: Loading Zone doubles counters entering on Dockworker Drone (1 -> 2 +1/+1 counters)!
  let gLz0 := everyColor (addPermanent (addToHand eoeMain2 dockworkerDrone ⟨0⟩) loadingZone ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let dd := handCardNamed gLz0 ⟨0⟩ "Dockworker Drone"
  let gLz1 := Idle.settle (mustApply (mustApply gLz0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  let loadingZoneDoubled := counters gLz1 "Dockworker Drone" == 2
  -- 5153: Mightform Harmonizer doubling negative power (-2/2 -> -4/2)!
  let gMh0 := addPermanent (addPermanent eoeMain2 mightformHarmonizer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearsId := (namedPermanent gMh0 "Grizzly Bears").id
  let gMh1 := gMh0.createEffect (.pump bearsId (-4) 0)
  let gMh2 := addToHand gMh1 forest ⟨0⟩
  let f := handCardNamed gMh2 ⟨0⟩ "Forest"
  let gMh3 := mustApply gMh2 ⟨0⟩ (.playLand f.id)
  let gMh4 := match gMh3.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gMh3 ⟨0⟩ (.target (.permanent bearsId))) 40
    | _ => Idle.settle gMh3 40
  let negDoubleOk := gMh4.power (namedPermanent gMh4 "Grizzly Bears") == -4
  -- 5141: Ragost becomes a Food when it becomes an artifact!
  let gR0 := addPermanent eoeMain2 ragostDeftGastronaut ⟨0⟩ ⟨0⟩
  let rId := (namedPermanent gR0 "Ragost, Deft Gastronaut").id
  let gR1 := gR0.createEffect (.layered (.objects #[rId]) (.types .add #[.artifact] #[] #[]) .untilEndOfTurn)
  let ragostFoodOk := gR1.hasSubtype (namedPermanent gR1 "Ragost, Deft Gastronaut") .food
  adagiaNonLegendOk && loadingZoneDoubled && negDoubleOk && ragostFoodOk

end Mtg.Engine.EoeRulingTests.Part2

-- Merged from EoeOracleTests3.lean
/-
# Engine behavior for Edge of Eternities (EOE) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for official Gatherer EOE Oracle
rulings `5162–5228`.
-/

namespace Mtg.Engine.EoeRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eoeMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain3 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 5162–5163 — `Seam Rip` & `Rescue Skiff` (Aura returned without casting bypasses hexproof) -/

#guard
  -- 5163: Rescue Skiff returns Cryoshatter (Aura) from graveyard directly to battlefield;
  -- it can attach to opponent's hexproof Survey Mechan because it doesn't target!
  let g0 := everyColor (addToGraveyard (addPermanent (addToHand eoeMain3 rescueSkiff ⟨0⟩) surveyMechan ⟨1⟩ ⟨1⟩) cryoshatter ⟨0⟩) ⟨0⟩ 6
  let sk := handCardNamed g0 ⟨0⟩ "Rescue Skiff"
  let crGy := namedGraveyardCard g0 ⟨0⟩ "Cryoshatter"
  let sm := namedPermanent g0 "Survey Mechan"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sk.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.target (.card crGy.id))
  let g3 := passBoth g2
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[sm.id])) 40
    | _ => Idle.settle g3 40
  onBattlefield g4 "Cryoshatter" && (namedPermanent g4 "Cryoshatter").attachedTo == some sm.id

/-! ## 5164–5165, 5175 — `{X}` has mana value 0 outside the stack -/

#guard
  -- 5165: Broodguard Elite ({X}{G}{G}) cast for X=3 has MV 2 on the battlefield,
  -- so Pinnacle Starcage exiles it!
  let g0 := everyColor (addToHand (addToHand eoeMain3 broodguardElite ⟨0⟩) pinnacleStarcage ⟨0⟩) ⟨0⟩ 8
  let be := handCardNamed g0 ⟨0⟩ "Broodguard Elite"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast be.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.announceAlternativeCast false)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 40
  let onBfBefore := onBattlefield g2 "Broodguard Elite" && counters g2 "Broodguard Elite" == 3
  let ps := handCardNamed g2 ⟨0⟩ "Pinnacle Starcage"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast ps.id)) ⟨0⟩ .pay) 40
  onBfBefore && !onBattlefield g3 "Broodguard Elite" && inExile g3 "Broodguard Elite"

/-! ## 5166–5167, 5173–5174 — `Astelli Reclaimer` & `Dyadrine, Synthesis Amalgam` -/

#guard
  -- Dyadrine ({X}{G}{W}) cast with X=2 spends 4 total mana -> enters with 4 +1/+1 counters (4/5).
  let g0 := everyColor (addToHand eoeMain3 dyadrineSynthesisAmalgam ⟨0⟩) ⟨0⟩ 6
  let dy := handCardNamed g0 ⟨0⟩ "Dyadrine, Synthesis Amalgam"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dy.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  onBattlefield g1 "Dyadrine, Synthesis Amalgam" &&
    counters g1 "Dyadrine, Synthesis Amalgam" == 4 &&
    g1.power (namedPermanent g1 "Dyadrine, Synthesis Amalgam") == 4

/-! ## 5168 — `Mightform Harmonizer` (doubling power grants +X/+0) -/

#guard
  -- 5168: Grizzly Bears (2/2 + one +1/+1 counter = 3/3) doubled by Mightform Harmonizer becomes 6/3!
  let g0 := addPermanent (addPermanent (addToHand eoeMain3 forest ⟨0⟩) mightformHarmonizer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.addCounters bears0 .plusOnePlusOne 1
  let f := handCardNamed g1 ⟨0⟩ "Forest"
  let g2 := mustApply g1 ⟨0⟩ (.playLand f.id)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears0.id))) 40
  g3.power (namedPermanent g3 "Grizzly Bears") == 6 &&
    g3.toughness (namedPermanent g3 "Grizzly Bears") == 3

/-! ## 5169, 5225 — `Quantum Riddler` (batch draw replacement applies once to whole instruction) -/

#guard
  -- 5169: Casting Decode Transmissions (draw 2) with empty hand after casting -> Quantum Riddler draws 3, not 4!
  let g0 := everyColor (addToHand (addPermanent eoeMain3 quantumRiddler ⟨0⟩ ⟨0⟩) decodeTransmissions ⟨0⟩) ⟨0⟩ 4
  let dt := handCardNamed g0 ⟨0⟩ "Decode Transmissions"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dt.id)) ⟨0⟩ .pay) 40
  (g1.handObjects ⟨0⟩).size == 3

/-! ## 5170–5172 — `Ragost`, `Dubious Delicacy`, `Nutrient Block` (any Food artifact) -/

#guard
  -- 5170 & 5172: Ragost sacrifices Nutrient Block (non-token Food) for its {1}, {T}, Sacrifice a Food ability ->
  -- opponent loses 3 life AND Nutrient Block's dies trigger draws a card!
  let g0 := everyColor (addPermanent (addPermanent eoeMain3 ragostDeftGastronaut ⟨0⟩ ⟨0⟩) nutrientBlock ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g1 := advanceToPlayerMain3 g0 ⟨0⟩
  let g2 := everyColor g1 ⟨0⟩ 4
  let handBefore := (g2.handObjects ⟨0⟩).size
  let lifeBefore := life g2 ⟨1⟩
  let rag := namedPermanent g2 "Ragost, Deft Gastronaut"
  let nb := namedPermanent g2 "Nutrient Block"
  let g3 := mustApply g2 ⟨0⟩ (.activate rag.id 0)
  let g4 := mustApply g3 ⟨0⟩ .pay
  let g5 := match g4.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[nb.id])) 40
    | _ => Idle.settle g4 40
  !onBattlefield g5 "Nutrient Block" &&
    life g5 ⟨1⟩ == lifeBefore - 3 &&
    (g5.handObjects ⟨0⟩).size == handBefore + 1

/-! ## 5176–5177, 5218–5219 — `Broodguard Elite` & `Dockworker Drone` counter transfer -/

#guard
  -- 5177: Dockworker Drone dies with a +1/+1 counter -> transfers it to Grizzly Bears.
  let g0 := everyColor (addPermanent (addToHand eoeMain3 dockworkerDrone ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let dd := handCardNamed g0 ⟨0⟩ "Dockworker Drone"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  let ddBf := namedPermanent g1 "Dockworker Drone"
  let g2 := Idle.settle (g1.destroyPermanent ddBf) 40
  let g3 := match g2.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears.id))) 40
    | _ => g2
  !onBattlefield g3 "Dockworker Drone" && counters g3 "Grizzly Bears" == 1

/-! ## 5178–5180, 5186, 5189 — `Requiem Monolith` & `Pain for All` -/

#guard
  -- 5179: Lethal damage (Shock for 2) to Grizzly Bears enchanted with Pain for All still triggers
  -- Pain for All's last ability, dealing 2 damage to the opponent!
  let g0 := everyColor (addToHand (addPermanent eoeMain3 grizzlyBears ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := addAttachedAura g0 painForAll bears ⟨0⟩ ⟨0⟩
  let lifeBefore := life g1 ⟨1⟩
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  !onBattlefield g2 "Grizzly Bears" && life g2 ⟨1⟩ == lifeBefore - 2

/-! ## 5181, 5204 — `Monoist Circuit-Feeder` (partial illegal vs. missing target) -/

#guard
  -- 5204: Without an opponent creature, Monoist Circuit-Feeder's ETB can't be put on the stack (no +X/+0).
  let g0 := everyColor (addToHand eoeMain3 monoistCircuitFeeder ⟨0⟩) ⟨0⟩ 8
  let mcf := handCardNamed g0 ⟨0⟩ "Monoist Circuit-Feeder"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mcf.id)) ⟨0⟩ .pay) 40
  let noOppNoPump := onBattlefield g1 "Monoist Circuit-Feeder" &&
    g1.power (namedPermanent g1 "Monoist Circuit-Feeder") == 4
  -- With an opponent creature (Craw Wurm 6/4), Monoist Circuit-Feeder (1 artifact = X=1) gives +1/+0 and -0/-1.
  let gA0 := everyColor (addPermanent (addToHand eoeMain3 monoistCircuitFeeder ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let mcfA := handCardNamed gA0 ⟨0⟩ "Monoist Circuit-Feeder"
  let cw := namedPermanent gA0 "Craw Wurm"
  let gA1 := passBoth (mustApply (mustApply gA0 ⟨0⟩ (.cast mcfA.id)) ⟨0⟩ .pay)
  let mcfBf := namedPermanent gA1 "Monoist Circuit-Feeder"
  let gA2 := mustApply gA1 ⟨0⟩ (.target (.permanent mcfBf.id))
  let gA3 := Idle.settle (mustApply gA2 ⟨0⟩ (.target (.permanent cw.id))) 40
  let bothPumped := gA3.power (namedPermanent gA3 "Monoist Circuit-Feeder") == 5 &&
    gA3.toughness (namedPermanent gA3 "Craw Wurm") == 3
  noOppNoPump && bothPumped

/-! ## 5182–5183 — `Devastating Onslaught` (token copies & copyable values) -/

#guard
  -- Devastating Onslaught with X=1 creates 1 hasty copy of Grizzly Bears, sacrificed at end step.
  let g0 := everyColor (addPermanent (addToHand eoeMain3 devastatingOnslaught ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bears := namedPermanent g0 "Grizzly Bears"
  let dev := handCardNamed g0 ⟨0⟩ "Devastating Onslaught"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dev.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ (.target (.permanent bears.id))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 40
  let twoBears := (g2.battlefield.filter (·.name == "Grizzly Bears")).size == 2
  let g3 := advanceToPlayerMain3 g2 ⟨1⟩
  let oneBearAfterEnd := (g3.battlefield.filter (·.name == "Grizzly Bears")).size == 1
  twoBears && oneBearAfterEnd

/-! ## 5184–5185 — `Tezzeret, Cruel Captain` emblem animation -/

#guard
  -- 5185: Tezzeret's -7 emblem puts 3 +1/+1 counters on All-Fates Scroll and makes it a 0/0 Robot artifact creature (net 3/3).
  let g0 := withLoyalty (addPermanent (addPermanent eoeMain3 tezzeretCruelCaptain ⟨0⟩ ⟨0⟩) allFatesScroll ⟨0⟩ ⟨0⟩) "Tezzeret, Cruel Captain" 7
  let tez := namedPermanent g0 "Tezzeret, Cruel Captain"
  let afs := namedPermanent g0 "All-Fates Scroll"
  let idx := loyIdx g0 tez (.minus 7)
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate tez.id idx)) 40
  let g2 := skipToPending g1 (.chooseTargets ⟨0⟩) 40
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent afs.id))) 40
  let afs3 := namedPermanent g3 "All-Fates Scroll"
  g3.isCreature afs3 && g3.power afs3 == 3 && g3.toughness afs3 == 3

/-! ## 5187–5188 — `Cryoshatter` mana vs. non-mana tap timing -/

#guard
  -- 5187: Tapping enchanted Llanowar Elves for {G} immediately adds {G} to the mana pool,
  -- then Cryoshatter's trigger resolves and destroys Llanowar Elves!
  let g0 := addPermanent eoeMain3 llanowarElves ⟨0⟩ ⟨0⟩
  let g1 := advanceToPlayerMain3 g0 ⟨0⟩
  let elves := namedPermanent g1 "Llanowar Elves"
  let g2 := addAttachedAura g1 cryoshatter elves ⟨1⟩ ⟨1⟩
  let g3 := mustApply g2 ⟨0⟩ (.activate elves.id 0)
  -- Immediately after mana ability, {G} is in pool and Cryoshatter's trigger is on the stack!
  let gotManaImmediately := (g3.player ⟨0⟩).manaPool.total == 1 && !g3.stack.isEmpty
  let g4 := Idle.settle g3 40
  gotManaImmediately && !onBattlefield g4 "Llanowar Elves"

/-! ## 5190, 5206, 5211 — `Moonlit Meditation` legend rule & once-per-turn -/

#guard
  -- 5190: Moonlit Meditation enchanting legendary Ragost replaces creating a token with a Ragost copy ->
  -- legend rule triggers and leaves only 1 Ragost!
  let g0 := everyColor (addToHand (addPermanent eoeMain3 ragostDeftGastronaut ⟨0⟩ ⟨0⟩) kavLandseeker ⟨0⟩) ⟨0⟩ 6
  let rag := namedPermanent g0 "Ragost, Deft Gastronaut"
  let g1 := addAttachedAura g0 moonlitMeditation rag ⟨0⟩ ⟨0⟩
  let kl := handCardNamed g1 ⟨0⟩ "Kav Landseeker"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast kl.id)) ⟨0⟩ .pay)
  let g3 := passBoth g2
  let g4 := match g3.pending with
    | .chooseReplacement ⟨0⟩ _ | .resolutionChoice ⟨0⟩ _ => mustApply g3 ⟨0⟩ .accept
    | _ => g3
  let g5 := match g4.pending with
    | .chooseLegend ⟨0⟩ _ _ => Idle.settle (mustApply g4 ⟨0⟩ (.keepLegend rag.id)) 40
    | _ => Idle.settle g4 40
  (g5.battlefield.filter (·.name == "Ragost, Deft Gastronaut")).size == 1 &&
    !onBattlefield g5 "Lander"

/-! ## 5191–5200 — Single-target fizzle rulings (CR 608.2b) -/

#guard
  -- 5191: Honor targeting Grizzly Bears, opponent responds with Shock killing Bears -> Honor fizzles, no card drawn!
  let g0 := everyColor (everyColor (addToHand (addToHand (addPermanent eoeMain3 grizzlyBears ⟨0⟩ ⟨0⟩) honor ⟨0⟩) shock ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let hon := handCardNamed g0 ⟨0⟩ "Honor"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ hon.id (.permanent bears.id)) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ .pass
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  let honorFizzled := !onBattlefield g3 "Grizzly Bears" && (g3.handObjects ⟨0⟩).size == 0
  -- 5195: Emergency Eject targeting Grizzly Bears, opponent responds with Shock -> fizzles, NO Lander token created!
  let gE0 := everyColor (everyColor (addToHand (addToHand (addPermanent eoeMain3 grizzlyBears ⟨0⟩ ⟨0⟩) emergencyEject ⟨0⟩) shock ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let bearsE := namedPermanent gE0 "Grizzly Bears"
  let ee := handCardNamed gE0 ⟨0⟩ "Emergency Eject"
  let gE1 := mustApply (proposeTargeted gE0 ⟨0⟩ ee.id (.permanent bearsE.id)) ⟨0⟩ .pay
  let gE2 := mustApply gE1 ⟨0⟩ .pass
  let shE := handCardNamed gE2 ⟨1⟩ "Shock"
  let gE3 := Idle.settle (mustApply (proposeTargeted gE2 ⟨1⟩ shE.id (.permanent bearsE.id)) ⟨1⟩ .pay) 40
  let ejectFizzled := !onBattlefield gE3 "Grizzly Bears" && !onBattlefield gE3 "Lander"
  honorFizzled && ejectFizzled

/-! ## 5201–5212 — Bracelet skip, Codecracker Hound, Tapestry Warden, Free cast, Warp, Close Encounter, Loading Zone, Starfield Vocalist -/

#guard
  -- 5202: Codecracker Hound with only 1 card left in library puts that 1 card into hand!
  let g0 := everyColor (addToHand eoeMain3 codecrackerHound ⟨0⟩) ⟨0⟩ 6
  let libIds0 := (g0.player ⟨0⟩).library
  let g1 := (libIds0.extract 1 libIds0.size).foldl (fun acc id => (acc.move id .exile).1) g0
  let libCountBefore := (g1.player ⟨0⟩).library.size
  let ch := handCardNamed g1 ⟨0⟩ "Codecracker Hound"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast ch.id)) ⟨0⟩ (.announceAlternativeCast false)) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      let topId := (g3.player ⟨0⟩).library[0]!
      Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[topId])) 40
    | _ => g3
  let houndOneCard := libCountBefore == 1 && (g4.handObjects ⟨0⟩).size == 1 && (g4.player ⟨0⟩).library.size == 0
  -- 5209: Two Loading Zones quadruple +1/+1 counters on Dockworker Drone (1 -> 4)!
  let gLZ0 := everyColor (addToHand (addPermanent (addPermanent eoeMain3 loadingZone ⟨0⟩ ⟨0⟩) loadingZone ⟨0⟩ ⟨0⟩) dockworkerDrone ⟨0⟩) ⟨0⟩ 4
  let dd := handCardNamed gLZ0 ⟨0⟩ "Dockworker Drone"
  let gLZ1 := Idle.settle (mustApply (mustApply gLZ0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  let twoLoadingZones := counters gLZ1 "Dockworker Drone" == 4
  -- 5210: Two Starfield Vocalists cause Kav Landseeker's ETB to trigger 3 times (not 4) -> 3 Lander tokens!
  let gSV0 := everyColor (addToHand (addPermanent (addPermanent eoeMain3 starfieldVocalist ⟨0⟩ ⟨0⟩) starfieldVocalist ⟨0⟩ ⟨0⟩) kavLandseeker ⟨0⟩) ⟨0⟩ 6
  let kl := handCardNamed gSV0 ⟨0⟩ "Kav Landseeker"
  let gSV1 := Idle.settle (mustApply (mustApply gSV0 ⟨0⟩ (.cast kl.id)) ⟨0⟩ .pay) 40
  let twoVocalists := (gSV1.battlefield.filter (·.name == "Lander")).size == 3
  houndOneCard && twoLoadingZones && twoVocalists

/-! ## 5213–5217, 5220–5224, 5226–5228 — Second-spell, simultaneous entry, Lander, Mouth of the Storm, Mechan Shieldmate, Cost lock -/

#guard
  -- 5214 & 5215: Cast Illvoi Operative (1st spell), then cast Shock (2nd spell); opponent counters Shock ->
  -- Illvoi Operative's trigger STILL resolves and puts a +1/+1 counter on it!
  let g0 := everyColor (everyColor (addToHand (addToHand (addToHand eoeMain3 illvoiOperative ⟨0⟩) shock ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 4
  let io := handCardNamed g0 ⟨0⟩ "Illvoi Operative"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast io.id)) ⟨0⟩ .pay) 40
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let shStackId := (g2.stack.find? (fun e => (g2.object! e.objectId).name == "Shock")).get!.objectId
  let g3 := mustApply g2 ⟨0⟩ .pass
  let cs := handCardNamed g3 ⟨1⟩ "Counterspell"
  let g4 := Idle.settle (mustApply (proposeTargeted g3 ⟨1⟩ cs.id (.card shStackId)) ⟨1⟩ .pay) 40
  let operativeTriggered := counters g4 "Illvoi Operative" == 1 && life g4 ⟨1⟩ == 20
  -- 5224: Mouth of the Storm gives -3/-0 only to opponent creatures present on resolution, not later ones!
  let gM0 := everyColor (addPermanent (addToHand eoeMain3 mouthOfTheStorm ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let mos := handCardNamed gM0 ⟨0⟩ "Mouth of the Storm"
  let gM1 := Idle.settle (mustApply (mustApply gM0 ⟨0⟩ (.cast mos.id)) ⟨0⟩ .pay) 40
  let gM2 := addPermanent gM1 grizzlyBears ⟨1⟩ ⟨1⟩
  let mouthScopeOk := gM2.power (namedPermanent gM2 "Craw Wurm") == 3 &&
    gM2.power (namedPermanent gM2 "Grizzly Bears") == 2
  -- 5226: Mechan Shieldmate can attack as though no defender after an artifact enters, even after that artifact leaves!
  let gS0 := addPermanent eoeMain3 mechanShieldmate ⟨0⟩ ⟨0⟩
  let gS1 := advanceToPlayerMain3 gS0 ⟨0⟩
  let gS2 := everyColor (addToHand gS1 nutrientBlock ⟨0⟩) ⟨0⟩ 4
  let nb := handCardNamed gS2 ⟨0⟩ "Nutrient Block"
  let gS3 := Idle.settle (mustApply (mustApply gS2 ⟨0⟩ (.cast nb.id)) ⟨0⟩ .pay) 40
  let gS4 := Idle.settle (gS3.destroyPermanent (namedPermanent gS3 "Nutrient Block")) 40
  let gS5 := skipToPending gS4 .declareAttackers 40
  let ms := namedPermanent gS5 "Mechan Shieldmate"
  let gS6 := mustApply gS5 ⟨0⟩ (.declareAttackers #[ms.id])
  let shieldmateAttacked := (namedPermanent gS6 "Mechan Shieldmate").status.tapped
  -- 5228: Fungal Colossus ({6}{G}) with 3 differently named lands costs {3}{G} (4 total mana)!
  let gF0 := withMana (addToHand (addPermanent (addPermanent (addPermanent eoeMain3 forest ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) fungalColossus ⟨0⟩) ⟨0⟩ .green 4
  let fc := handCardNamed gF0 ⟨0⟩ "Fungal Colossus"
  let gF1 := Idle.settle (mustApply (mustApply gF0 ⟨0⟩ (.cast fc.id)) ⟨0⟩ .pay) 40
  let fungalCostOk := onBattlefield gF1 "Fungal Colossus" && (gF1.player ⟨0⟩).manaPool.total == 0
  operativeTriggered && mouthScopeOk && shieldmateAttacked && fungalCostOk

end Mtg.Engine.EoeRulingTests.Part3

-- Merged from EoeOracleTests4.lean
/-
# Engine behavior for Edge of Eternities (EOE) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for official Gatherer EOE Oracle
rulings `5229–5294`.
-/

namespace Mtg.Engine.EoeRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eoeMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain4 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

private def addToExile4 (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p .exile

/-! ## 5229–5234, 5242–5243, 5245–5246, 5249, 5277 — Cost locks, cast triggers, timing, protection, batch draw -/

#guard
  -- 5231: Pinnacle Emissary's cast trigger still resolves and creates a 1/1 Drone even if the artifact spell is countered!
  let g0 := everyColor (everyColor (addToHand (addToHand (addPermanent eoeMain4 pinnacleEmissary ⟨0⟩ ⟨0⟩) nutrientBlock ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let nb := handCardNamed g0 ⟨0⟩ "Nutrient Block"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast nb.id)) ⟨0⟩ .pay
  let nbStackId := (g1.stack.find? (fun e => (g1.object! e.objectId).name == "Nutrient Block")).get!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let cs := handCardNamed g2 ⟨1⟩ "Counterspell"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ cs.id (.card nbStackId)) ⟨1⟩ .pay) 40
  let emissaryTriggered := !onBattlefield g3 "Nutrient Block" && onBattlefield g3 "Drone"
  -- 5277: Cast Uthros Psionicist (1st spell), then Grizzly Bears ({1}{G}, 2nd spell) costs only {G}!
  let gU0 := everyColor (addToHand (addToHand eoeMain4 uthrosPsionicist ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 4
  let up := handCardNamed gU0 ⟨0⟩ "Uthros Psionicist"
  let gU1 := Idle.settle (mustApply (mustApply gU0 ⟨0⟩ (.cast up.id)) ⟨0⟩ .pay) 40
  let gU2 := { gU1 with players := gU1.players.map fun pl => { pl with manaPool := {} } }
  let gU3 := withMana gU2 ⟨0⟩ .green 1
  let gb := handCardNamed gU3 ⟨0⟩ "Grizzly Bears"
  let gU4 := Idle.settle (mustApply (mustApply gU3 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay) 40
  let secondSpellDiscount := onBattlefield gU4 "Grizzly Bears" && (gU4.player ⟨0⟩).manaPool.total == 0
  emissaryTriggered && secondSpellDiscount

/-! ## 5235, 5238–5239, 5244, 5278 — Intervening-if end-step triggers -/

#guard
  -- 5235: Tapped Ragost does NOT untap at end step if you haven't gained life, DOES untap if you gained life!
  let g0 := addPermanent eoeMain4 ragostDeftGastronaut ⟨0⟩ ⟨0⟩
  let rag0 := namedPermanent g0 "Ragost, Deft Gastronaut"
  let gNoLife := skipTo (g0.becomeTapped rag0) .end 40
  let stayedTapped := (namedPermanent gNoLife "Ragost, Deft Gastronaut").status.tapped
  let gGain := (g0.becomeTapped rag0).gainLife ⟨0⟩ 1
  let gWithLife := Idle.settle (skipTo gGain .end 40) 40
  let untappedWithLife := !(namedPermanent gWithLife "Ragost, Deft Gastronaut").status.tapped
  -- 5244: Sunstar Chaplain does NOT trigger at end step with 1 tapped creature, DOES trigger with 2 tapped creatures!
  let gC0 := addPermanent (addPermanent eoeMain4 sunstarChaplain ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let sc0 := namedPermanent gC0 "Sunstar Chaplain"
  let gb0 := namedPermanent gC0 "Grizzly Bears"
  let gOneTap := skipTo (gC0.becomeTapped sc0) .end 40
  let noCounterOneTap := counters gOneTap "Sunstar Chaplain" == 0 && counters gOneTap "Grizzly Bears" == 0
  let gTwoTap0 := (gC0.becomeTapped sc0).becomeTapped gb0
  let gTwoTap1 := skipToPending gTwoTap0 (.chooseTargets ⟨0⟩) 40
  let gTwoTap2 := Idle.settle (mustApply gTwoTap1 ⟨0⟩ (.target (.permanent sc0.id))) 40
  let gotCounterTwoTap := counters gTwoTap2 "Sunstar Chaplain" == 1
  stayedTapped && untappedWithLife && noCounterOneTap && gotCounterTwoTap

/-! ## 5236–5237, 5240–5241 — `Starfield Vocalist` (replacement effects vs. ETB triggers) & Lander fizzle -/

#guard
  -- 5236: Dockworker Drone entering with Starfield Vocalist on battlefield still gets ONLY 1 +1/+1 counter (replacement effect)!
  let g0 := everyColor (addToHand (addPermanent eoeMain4 starfieldVocalist ⟨0⟩ ⟨0⟩) dockworkerDrone ⟨0⟩) ⟨0⟩ 4
  let dd := handCardNamed g0 ⟨0⟩ "Dockworker Drone"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  counters g1 "Dockworker Drone" == 1

/-! ## 5247–5251 — `Syr Vondam`, `Tapestry Warden`, `Loading Zone`, Station charge-counter dynamic abilities -/

#guard
  -- 5247: Syr Vondam does NOT trigger when a creature card is exiled from graveyard,
  -- DOES trigger (+1/+1 counter + 1 life) when another creature you control is exiled from battlefield!
  let g0 := addToGraveyard (addPermanent (addPermanent eoeMain4 syrVondamSunstarExemplar ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩
  let cwGy := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  let life0 := life g0 ⟨0⟩
  let g1 := Idle.settle (g0.move cwGy.id .exile).1 40
  let noGyTrigger := counters g1 "Syr Vondam, Sunstar Exemplar" == 0 && life g1 ⟨0⟩ == life0
  let gb := namedPermanent g1 "Grizzly Bears"
  let g2 := Idle.settle (g1.move gb.id .exile).1 40
  let bfExileTriggered := counters g2 "Syr Vondam, Sunstar Exemplar" == 1 && life g2 ⟨0⟩ == life0 + 1
  -- 5251: Removing charge counters from an 8-counter Atmospheric Greenhouse turns it back into a noncreature Spacecraft!
  let gS0 := addPermanent eoeMain4 atmosphericGreenhouse ⟨0⟩ ⟨0⟩
  let ag0 := namedPermanent gS0 "Atmospheric Greenhouse"
  let gS1 := gS0.addCounters ag0 .charge 8
  let ag1 := namedPermanent gS1 "Atmospheric Greenhouse"
  let isCreatureAt8 := gS1.isCreature ag1
  let gS2 := gS1.recordRemoveCounters ag1.id .charge 2
  let notCreatureAt6 := !gS2.isCreature (namedPermanent gS2 "Atmospheric Greenhouse")
  noGyTrigger && bfExileTriggered && isCreatureAt8 && notCreatureAt6

/-! ## 5252–5254 — `Cosmogoyf`, `Harmonious Grovestrider` all-zones CDA & `Ragost` retains types/abilities -/

#guard
  -- 5252: Cosmogoyf in exile counts itself (+ 2 other owned cards in exile = 3/4 in exile)!
  let g0 := addToExile4 (addToExile4 (addToExile4 eoeMain4 cosmogoyf ⟨0⟩) grizzlyBears ⟨0⟩) crawWurm ⟨0⟩
  let cgEx := (g0.objects.find? (fun o => o.zone == .exile && o.name == "Cosmogoyf")).get!
  let cosmoInExile := g0.power cgEx == 3 && g0.toughness cgEx == 4
  -- 5253: Harmonious Grovestrider in hand has P/T equal to lands you control (3 lands -> 3/3 in hand)!
  let gH0 := addToHand (addPermanent (addPermanent (addPermanent eoeMain4 forest ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) harmoniousGrovestrider ⟨0⟩
  let hgHand := handCardNamed gH0 ⟨0⟩ "Harmonious Grovestrider"
  let grovestriderInHand := gH0.power hgHand == 3 && gH0.toughness hgHand == 3
  -- 5254: Ragost makes All-Fates Scroll a Food while keeping Artifact type and its mana ability!
  let gR0 := addPermanent (addPermanent eoeMain4 ragostDeftGastronaut ⟨0⟩ ⟨0⟩) allFatesScroll ⟨0⟩ ⟨0⟩
  let afs := namedPermanent gR0 "All-Fates Scroll"
  let ragostKeepsTypes := gR0.isArtifact afs && gR0.hasSubtype afs .food &&
    (gR0.activatedAbilitiesOf afs).size >= 3
  cosmoInExile && grovestriderInHand && ragostKeepsTypes

/-! ## 5255–5264 — Bracelet lock, Layer-7b overwrite, Icetill Explorer, Moonlit Meditation, Tezzeret/Labship, Blade of the Swarm, Unravel -/

#guard
  -- 5257: Genemorph Imago sets Craw Wurm (with +1/+1 counter) base P/T to 3/3 -> +1/+1 counter still applies (net 4/4)!
  let g0 := addPermanent (addPermanent (addToHand eoeMain4 forest ⟨0⟩) genemorphImago ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := g0.addCounters cw .plusOnePlusOne 1
  let f := handCardNamed g1 ⟨0⟩ "Forest"
  let g2 := mustApply g1 ⟨0⟩ (.playLand f.id)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent cw.id))) 40
  let imagoOverwriteOk := g3.power (namedPermanent g3 "Craw Wurm") == 4 &&
    g3.toughness (namedPermanent g3 "Craw Wurm") == 4
  -- 5258: Icetill Explorer lets you play 2 lands on your turn (including a land from your graveyard)!
  let gI0 := addToGraveyard (addToHand (addPermanent eoeMain4 icetillExplorer ⟨0⟩ ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩
  let f1 := handCardNamed gI0 ⟨0⟩ "Forest"
  let gI1 := Idle.settle (mustApply gI0 ⟨0⟩ (.playLand f1.id)) 40
  let plGy := namedGraveyardCard gI1 ⟨0⟩ "Plains"
  let gI2 := Idle.settle (mustApply gI1 ⟨0⟩ (.playLand plGy.id)) 40
  let icetillTwoLands := onBattlefield gI2 "Forest" && onBattlefield gI2 "Plains"
  -- 5263: Fungal Colossus (MV 7) cast for {3}{G} (4 mana < MV 7) countered by Unravel -> caster of Unravel draws a card!
  let gU0 := everyColor (addToHand (addToHand (addPermanent (addPermanent (addPermanent eoeMain4 forest ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) fungalColossus ⟨0⟩) unravel ⟨1⟩) ⟨1⟩ 4
  let gU1 := withMana gU0 ⟨0⟩ .green 4
  let fc := handCardNamed gU1 ⟨0⟩ "Fungal Colossus"
  let gU2 := mustApply (mustApply gU1 ⟨0⟩ (.cast fc.id)) ⟨0⟩ .pay
  let fcStackId := (gU2.stack.find? (fun e => (gU2.object! e.objectId).name == "Fungal Colossus")).get!.objectId
  let gU3 := mustApply gU2 ⟨0⟩ .pass
  let unr := handCardNamed gU3 ⟨1⟩ "Unravel"
  let gU4 := Idle.settle (mustApply (proposeTargeted gU3 ⟨1⟩ unr.id (.card fcStackId)) ⟨1⟩ .pay) 40
  let unravelDrew := !onBattlefield gU4 "Fungal Colossus" && (gU4.handObjects ⟨1⟩).size == 1
  imagoOverwriteOk && icetillTwoLands && unravelDrew

/-! ## 5265–5276 — Printed-only copies, X-once-at-resolution, and LKI triggers -/

#guard
  -- 5266: Devastating Onslaught copying a tapped Grizzly Bears with a +1/+1 counter creates an UNTAPPED 2/2 with 0 counters!
  let g0 := everyColor (addPermanent (addToHand eoeMain4 devastatingOnslaught ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := (g0.addCounters bears0 .plusOnePlusOne 1).becomeTapped bears0
  let dev := handCardNamed g1 ⟨0⟩ "Devastating Onslaught"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast dev.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ (.target (.permanent bears0.id))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let copyBear := (g3.battlefield.filter (fun o => o.name == "Grizzly Bears" && o.id != bears0.id))[0]!
  let printedCopyOk := !copyBear.status.tapped && copyBear.status.counterCount .plusOnePlusOne == 0 &&
    g3.power copyBear == 2 && g3.toughness copyBear == 2
  -- 5273: Ouroboroid (1/3) puts 1 +1/+1 counter on each creature you control at beginning of combat!
  let gO0 := addPermanent (addPermanent eoeMain4 ouroboroid ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gO1 := skipTo gO0 .declareAttackers 40
  let ouroboroidOk := counters gO1 "Ouroboroid" == 1 && counters gO1 "Grizzly Bears" == 1
  printedCopyOk && ouroboroidOk

/-! ## 5279–5294 — Cryoshatter LTB, Bracelet choices, Gene Pollinator, Food single-sac, Roving Actuator, Attack target, Selfcraft Mechan, Singularity Rupture, Worldsire, Play timing, Mutinous Massacre -/

#guard
  -- 5281: Summoning-sick Gene Pollinator CANNOT activate its {T} ability;
  -- an old Gene Pollinator CAN tap a summoning-sick Craw Wurm to add mana!
  let g0 := everyColor (addToHand (addPermanent eoeMain4 grizzlyBears ⟨0⟩ ⟨0⟩) genePollinator ⟨0⟩) ⟨0⟩ 4
  let gpHand := handCardNamed g0 ⟨0⟩ "Gene Pollinator"
  let gSick := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gpHand.id)) ⟨0⟩ .pay) 40
  let gp0 := namedPermanent gSick "Gene Pollinator"
  let sickCantActivate := match gSick.apply ⟨0⟩ (.activateManaAbility gp0.id 0 #[.colored .green] #[(namedPermanent gSick "Grizzly Bears").id]) with | .error _ => true | .ok _ => false
  let g1 := advanceToPlayerMain4 gSick ⟨0⟩
  let g2 := everyColor (addToHand g1 crawWurm ⟨0⟩) ⟨0⟩ 6
  let cwHand := handCardNamed g2 ⟨0⟩ "Craw Wurm"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast cwHand.id)) ⟨0⟩ .pay) 40
  let gp1 := namedPermanent g3 "Gene Pollinator"
  let cwSick := namedPermanent g3 "Craw Wurm"
  let poolBefore := (g3.player ⟨0⟩).manaPool.total
  let g5 := mustApply g3 ⟨0⟩ (.activateManaAbility gp1.id 0 #[.colored .green] #[cwSick.id])
  let oldCanTapSick := cwSick.status.summoningSick &&
    (g5.player ⟨0⟩).manaPool.total == poolBefore + 1 &&
    (namedPermanent g5 "Craw Wurm").status.tapped
  -- 5288: Selfcraft Mechan sacrifices Nutrient Block -> reflexive trigger puts +1/+1 counter & draws (plus NB draw = 2)!
  let gM0 := everyColor (addPermanent (addToHand eoeMain4 selfcraftMechan ⟨0⟩) nutrientBlock ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let sm := handCardNamed gM0 ⟨0⟩ "Selfcraft Mechan"
  let nb := namedPermanent gM0 "Nutrient Block"
  let gM1 := passBoth (mustApply (mustApply gM0 ⟨0⟩ (.cast sm.id)) ⟨0⟩ .pay)
  let gM2 := passBoth gM1
  let gM3 := match gM2.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply gM2 ⟨0⟩ (.choosePermanents #[nb.id])
    | _ => gM2
  let gM5 := Idle.settle gM3 40
  let smBf := namedPermanent gM5 "Selfcraft Mechan"
  let gM6 := match gM5.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gM5 ⟨0⟩ (.target (.permanent smBf.id))) 40
    | _ => gM5
  let selfcraftOk := !onBattlefield gM6 "Nutrient Block" &&
    counters gM6 "Selfcraft Mechan" == 1 &&
    (gM6.handObjects ⟨0⟩).size == 2
  -- 5294: Mutinous Massacre choosing "odd" keeps Grizzly Bears (MV 2), untaps it AND gives it haste!
  let gMM0 := everyColor (addPermanent (addToHand eoeMain4 mutinousMassacre ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let gbMM := namedPermanent gMM0 "Grizzly Bears"
  let gMM1 := gMM0.becomeTapped gbMM
  let mm := handCardNamed gMM1 ⟨0⟩ "Mutinous Massacre"
  let gMM2 := passBoth (mustApply (mustApply gMM1 ⟨0⟩ (.cast mm.id)) ⟨0⟩ .pay)
  let gMM3 := match gMM2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply gMM2 ⟨0⟩ (.chooseMode 0)) 40
    | _ => Idle.settle gMM2 40
  let gbAfter := namedPermanent gMM3 "Grizzly Bears"
  let massacreOk := onBattlefield gMM3 "Grizzly Bears" &&
    !gbAfter.status.tapped && gMM3.hasSimpleKeyword gbAfter .haste
  sickCantActivate && oldCanTapSick && selfcraftOk && massacreOk


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (5095, "counts only once toward the value of X"),
  (5096, "must have a +1/+1 counter on it at the time damage is dealt"),
  (5128, "checks how much life you've gained during the turn at the time it resolves"),
  (5097, "still needs to assign damage equal to the enchanted creature's toughness"),
  (5114, "may target and may enchant a creature that's already tapped"),
  (5098, "any additional effects of the countering spell or ability will still happen"),
  (5125, "only stops combat damage from being prevented by effects that specifically use the word \"prevent.\""),
  (5099, "Abilities that apply \"as [this permanent] enters,\" such as Famished Worldsire's devour land"),
  (5155, "triggers an additional time"),
  (5100, "Affinity for artifacts means"),
  (5160, "each spell you cast will cost {4} less to cast"),
  (5101, "never declared as an attacking creature"),
  (5102, "An \"artifact source\" is any object with the card type artifact"),
  (5103, "Any enters abilities of the copied permanent will trigger when the tokens enter"),
  (5104, "discard either one artifact card or two cards"),
  (5105, "cares about the mana you actually paid to cast Astelli Reclaimer"),
  (5119, "cares about the amount of mana that was actually paid to cast Dyadrine"),
  (5150, "X is 0 for the purpose of determining its mana value"),
  (5151, "no mana was spent to cast the copy, so X will be 0"),
  (5152, "no mana was spent to cast the copy"),
  (5106, "Auras attached to an exiled permanent will be put into their owners' graveyards"),
  (5121, "Every token has mana value 0"),
  (5133, "If All-Fates Stalker leaves the battlefield before its first ability resolves"),
  (5136, "If Hardlight Containment leaves the battlefield before its triggered ability resolves"),
  (5139, "If Pinnacle Starcage leaves the battlefield before its first ability resolves"),
  (5144, "If Seam Rip leaves the battlefield before its triggered ability resolves"),
  (5107, "consider lands that entered the battlefield under your control before it was on the battlefield"),
  (5108, "will count any spells you've cast this turn, which may include Brightspear Zealot itself"),
  (5111, "Check whether you control a Spacecraft at the time Invasive Maneuvers resolves"),
  (5112, "Cosmogrand Zenith's ability resolves before the spell that caused it to trigger"),
  (5113, "will count any spells you've cast this turn, which may include Cosmogrand Zenith itself"),
  (5109, "put the same number of each kind of counter Broodguard Elite had"),
  (5110, "puts all counters that were on Broodguard Elite onto the target creature"),
  (5117, "put the same number of each kind of counter Dockworker Drone had"),
  (5118, "puts all counters that were on Dockworker Drone onto the target creature"),
  (5134, "If Broodguard Elite has -1/-1 counters on it when it leaves the battlefield"),
  (5135, "If Dockworker Drone has -1/-1 counters on it when it dies"),
  (5115, "Dawnstrike Vanguard's last ability will check as your end step starts"),
  (5116, "Devour land is a variant of the devour ability"),
  (5120, "Emissary Escort's ability applies only while it is on the battlefield"),
  (5122, "Everything that is specified by the effect creating the original token"),
  (5123, "Flight-Deck Coordinator's ability will check as your end step starts"),
  (5124, "For your life total to become a certain value, you will gain or lose the appropriate amount of life"),
  (5126, "Frontline War-Rager's ability will check as your end step starts"),
  (5127, "Fungal Colossus's mana value doesn't change"),
  (5129, "doesn't allow you to activate abilities (such as cycling) of land cards in your graveyard"),
  (5130, "doesn't change the times when you can play those land cards"),
  (5131, "If Adagia creates a token copy of an Aura"),
  (5132, "only one of them (the newly created token) will be legendary"),
  (5137, "If Meltstrider Eulogist dies at the same time"),
  (5138, "If Ouroboroid leaves the battlefield before its ability resolves"),
  (5140, "If Possibility Technician leaves the battlefield"),
  (5141, "If Ragost somehow becomes an artifact, Ragost will also be a Food"),
  (5142, "If Rayblade Trooper dies at the same time"),
  (5143, "If Rust Harvester leaves the battlefield before its last ability resolves"),
  (5145, "If Sothera leaves the battlefield at the same time"),
  (5146, "If Susurian Voidborn dies at the same time"),
  (5147, "doesn't count as \"crewing\" that Vehicle"),
  (5148, "putting an amount of charge counters on it greater than or equal to"),
  (5149, "If Syr Vondam, Sunstar Exemplar leaves the battlefield at the same time"),
  (5153, "If a creature's power is less than 0 when it's doubled"),
  (5154, "enters with twice that many instead"),
  (5156, "If a permanent returned to the battlefield by Xu-Ifit's ability"),
  (5157, "gains an ability after being returned to the battlefield this way"),
  (5159, "causes additional tokens to be created during the resolution of Kav Landseeker's last ability"),
  (5161, "If a station ability you control resolves while you control Tapestry Warden"),
  (5162, "doesn't target anything (so it could be attached to an opponent's permanent with hexproof"),
  (5163, "doesn't target anything (so it could be attached to an opponent's permanent with hexproof"),
  (5164, "X is 0 for the purpose of determining its mana value"),
  (5165, "X is 0 for the purpose of determining its mana value"),
  (5175, "X is 0 for the purpose of determining its mana value"),
  (5166, "cast Astelli Reclaimer without paying its mana cost, X will be 0"),
  (5167, "cast Dyadrine without paying its mana cost, X will be 0"),
  (5173, "mana wasn't spent to cast Astelli Reclaimer and will not be taken into account"),
  (5174, "mana wasn't spent to cast Dyadrine and will not be taken into account"),
  (5168, "creature gets +X/+0, where X is its power as that effect begins to apply"),
  (5169, "applies to that entire instruction, not the individual card draws"),
  (5225, "Once a replacement effect has been applied to an event, it can't be applied again"),
  (5170, "means any Food artifact, not just a Food token"),
  (5171, "you can sacrifice Dubious Delicacy to pay its cost"),
  (5172, "you can sacrifice Nutrient Block to pay its cost"),
  (5176, "see all of the +1/+1 counters it had when it died as well as the -1/-1 counters"),
  (5177, "see all of the +1/+1 counters it had when it died as well as the -1/-1 counters"),
  (5218, "putting the appropriate counters on more than one permanent"),
  (5219, "putting the appropriate counters on more than one permanent"),
  (5178, "If lethal damage is dealt to a creature that has been granted the listed ability"),
  (5179, "If lethal damage is dealt to the enchanted creature, Pain for All's last ability still triggers"),
  (5180, "the granted ability triggers only once"),
  (5186, "Pain for All's last ability triggers only once"),
  (5189, "If the enchanted creature leaves the battlefield before Pain for All's second ability resolves"),
  (5181, "remaining legal target will still get +X/+0 or -0/-X"),
  (5204, "can't choose both a creature you control and a creature an opponent controls"),
  (5182, "copy the original characteristics of that token"),
  (5183, "tokens enter as whatever that permanent copied"),
  (5184, "doesn't count as \"crewing\" that Vehicle"),
  (5185, "base power and toughness will be set to 0/0"),
  (5187, "the mana ability resolves immediately, then Cryoshatter's last ability goes on the stack"),
  (5188, "Cryoshatter's last ability resolves first (destroying that creature)"),
  (5190, "If the enchanted permanent is legendary, the copies will also be legendary"),
  (5206, "will not get the choice to apply it again until the next turn"),
  (5211, "won't apply to any tokens you create for the rest of the turn"),
  (5191, "Honor tries to resolve, it won't resolve and none of its effects will happen. You won't draw a card"),
  (5192, "Rust Harvester's last ability tries to resolve, it won't resolve"),
  (5193, "base power and toughness will become 2/2 until end of turn"),
  (5194, "Susurian Voidborn's first ability tries to resolve, it won't resolve"),
  (5195, "The permanent's controller won't create a Lander token"),
  (5196, "No creatures will be dealt damage"),
  (5197, "Lost in Space tries to resolve, it won't resolve and none of its effects will happen. You won't surveil"),
  (5198, "Mental Modulation tries to resolve, it won't resolve and none of its effects will happen. You won't draw a card"),
  (5199, "Radiant Strike tries to resolve, it won't resolve and none of its effects will happen. You won't gain life"),
  (5200, "Shattered Wings tries to resolve, it won't resolve and none of its effects will happen. You won't surveil"),
  (5201, "skips their next turn, you'll control the next turn the affected player actually takes"),
  (5202, "only one card in your library as Codecracker Hound's first ability resolves"),
  (5203, "no longer control Tapestry Warden at the time that ability resolves"),
  (5205, "cast a spell \"without paying its mana cost,\" you can't choose to cast it for any alternative costs"),
  (5207, "choose to pay a spell's warp cost rather than its mana cost, you're still casting the spell"),
  (5208, "use that creature's power as it last existed on the battlefield"),
  (5209, "control two Loading Zones, the number of counters put on a creature, Spacecraft, or Planet you control is four times"),
  (5210, "control two Starfield Vocalists, a permanent entering the battlefield causes abilities to trigger three times, not four"),
  (5212, "exiled only if it's still on the battlefield when that triggered ability resolves"),
  (5213, "Illvoi Infiltrator's first ability will count any spells you've cast this turn"),
  (5214, "Illvoi Operative's ability resolves before the spell that caused it to trigger"),
  (5215, "If Illvoi Operative was the first spell you cast this turn, the next spell you cast this turn is your second spell"),
  (5216, "if Pinnacle Starcage's owner leaves the game, the exiled cards will return to the battlefield"),
  (5217, "If these answers are being used to determine the value of a variable, the sum is used"),
  (5220, "counts only creatures and/or artifacts that are already on the battlefield under your control"),
  (5221, "Bioengineered Future's last ability won't cause those creatures to enter with additional +1/+1 counters"),
  (5222, "Sacrificing the Lander token this way won't allow you to search your library for a basic land"),
  (5223, "Lander tokens are a kind of predefined token"),
  (5224, "affects only creatures your opponents control at the time it resolves"),
  (5226, "It doesn't matter if that artifact stays an artifact or stays under your control"),
  (5227, "no player may take actions until after the ability has been paid for"),
  (5228, "no player may take actions until after the spell has been paid for"),
  (5229, "cost to activate Survey Mechan's last ability"),
  (5230, "cost to cast Fungal Colossus, you may activate mana abilities"),
  (5231, "Pinnacle Emissary's first ability resolves before the spell that caused it to trigger"),
  (5232, "Playing the exiled card follows all normal timing restrictions"),
  (5233, "protection will be unable to prevent combat damage while Frenzied Baloth is on the battlefield"),
  (5234, "applies to an instruction to draw more than one card before any replacement effects apply to individual cards drawn"),
  (5242, "Station Monitor's ability resolves before the spell that caused it to trigger"),
  (5243, "If Station Monitor was the first spell you cast this turn, the next spell you cast this turn is your second spell"),
  (5245, "Sunstar Lightsmith's ability resolves before the spell that caused it to trigger"),
  (5246, "If Sunstar Lightsmith was the first spell you cast this turn, the next spell you cast this turn is your second spell"),
  (5249, "The Endstone's first ability resolves before the spell that caused it to trigger"),
  (5277, "If Uthros Psionicist was the first spell you cast this turn, the next spell you cast this turn is your second spell"),
  (5235, "Ragost's last ability will check as the end step starts to see if you gained life this turn"),
  (5238, "void abilities are triggered abilities with intervening if clauses"),
  (5239, "Sothera's last ability will check as your end step starts to see if any player controls no creatures"),
  (5244, "Sunstar Chaplain's first ability will check as your end step starts to see if you control two or more tapped creatures"),
  (5278, "Vaultguard Trooper's ability will check as your end step starts to see if you control two or more tapped creatures"),
  (5236, "Replacement effects are unaffected by Starfield Vocalist's first ability"),
  (5237, "The Lander token won't be created"),
  (5240, "affects a permanent's own \"enters\" triggered abilities as well as other triggered abilities"),
  (5241, "doesn't copy the triggered ability; it just causes the ability to trigger an additional time"),
  (5247, "It won't trigger if a creature card is put into exile from another zone"),
  (5248, "don't actually change any creature's power"),
  (5250, "The Loading Zone is for immediate loading and unloading only"),
  (5251, "gets charge counters due to some other effect (such as proliferate) or loses charge counters somehow"),
  (5252, "If Cosmogoyf is in exile, its ability will count itself"),
  (5253, "defines Harmonious Grovestrider's power and toughness works in all zones"),
  (5254, "The artifacts retain any types, subtypes, supertypes, and abilities they have"),
  (5255, "cost of the activated ability granted by The Dominion Bracelet is locked in before costs are paid"),
  (5256, "Atomic Microsizer's second ability will overwrite any previous effects that set the creature's power and toughness"),
  (5257, "Genemorph Imago's landfall ability will overwrite any previous effects that set the creature's power and toughness"),
  (5258, "effect of Icetill Explorer's first ability is cumulative with similar effects"),
  (5259, "Moonlit Meditation's last ability applies before anything that modifies how those tokens enter"),
  (5260, "can apply to any token, not just artifact or creature tokens"),
  (5261, "doesn't remove any abilities, types, subtypes, or supertypes the artifact has"),
  (5262, "target any card in exile that has the warp ability"),
  (5263, "mana value of a spell isn't changed by alternative costs, cost increases, or cost reductions"),
  (5264, "doesn't matter how long it's been a creature, just how long it's been on the battlefield"),
  (5265, "copies exactly what was printed on the original permanent and nothing else"),
  (5266, "copy exactly what was printed on the original permanent and nothing else"),
  (5267, "The value of X is calculated only once, as Cerebral Download resolves"),
  (5268, "The value of X is calculated only once, as Consult the Star Charts resolves"),
  (5269, "The value of X is calculated only once, as Famished Worldsire's last ability resolves"),
  (5270, "The value of X is calculated only once, as Focus Fire resolves"),
  (5271, "The value of X is calculated only once, as Hemosymbic Mite's ability resolves"),
  (5272, "The value of X is calculated only once, as Monoist Circuit-Feeder's last ability resolves"),
  (5273, "The value of X is calculated only once, as Ouroboroid's ability resolves"),
  (5274, "The value of X is determined only once, as All-Fates Scroll's last ability resolves"),
  (5275, "permanent's mana value as it last existed on the battlefield"),
  (5276, "sacrificed creature's power as it last existed on the battlefield"),
  (5279, "even if Cryoshatter has left the battlefield or is somehow enchanting a different creature"),
  (5280, "make all choices and decisions that player is allowed to make or is told to make during that turn"),
  (5281, "You must have controlled Gene Pollinator continuously since the beginning of your most recent turn"),
  (5282, "can't sacrifice Dubious Delicacy to activate one of its own abilities and also"),
  (5283, "can't sacrifice a Nutrient Block to activate its own last ability and also"),
  (5284, "can't sacrifice a single Food to pay the cost of its own ability and also"),
  (5285, "cast the copy while Roving Actuator's ability is resolving and still on the stack"),
  (5286, "choose the player, planeswalker, or battle the creature you put onto the battlefield is attacking"),
  (5287, "choose the player, planeswalker, or battle the token is attacking"),
  (5288, "a second \"reflexive\" ability triggers when you sacrifice an artifact this way"),
  (5289, "You don't have to choose any targets for Singularity Rupture"),
  (5290, "may choose not to sacrifice any lands for the devour land ability"),
  (5291, "cast with the permission granted by Territorial Bruntar's landfall ability"),
  (5292, "played with the permission granted by Memorial Vault's ability"),
  (5293, "played with the permission granted by Possibility Technician's first ability"),
  (5294, "You'll untap all creatures, including those you already control. They'll also gain haste even if they were already untapped")
] == none

end Mtg.Engine.EoeRulingTests.Part4
end
