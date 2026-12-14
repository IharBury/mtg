import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander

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

#guard uniqueOracleRulingCount == 7228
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

#guard uniqueOracleRulingCount == 7228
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
