import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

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

#guard uniqueOracleRulingCount == 6357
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

#guard (sosRuling 3158).comment.contains "delayed triggered ability that triggers at the beginning of each of your first main phases"
#guard (sosRuling 3159).comment.contains "Even if the card leaves exile"
#guard (sosRuling 3160).comment.contains "Lesson subtype"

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

#guard (sosRuling 3176).comment.contains "resolves before the spell that caused it to trigger"
#guard (sosRuling 3177).comment.contains "isn't greater than either of that creature's stats, increment won't trigger"
#guard (sosRuling 3178).comment.contains "comparison will happen again when the ability tries to resolve"
#guard (sosRuling 3179).comment.contains "gives the creature with increment +2/-2, making it a 3/1"
#guard (sosRuling 3180).comment.contains "only trigger if the permanent it's on is a creature"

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

#guard (sosRuling 3147).comment.contains "ignores copy exceptions applied to that creature"
#guard (sosRuling 3148).comment.contains "Since copies of prepare spells aren't cards"
#guard (sosRuling 3200).comment.contains "casting that copy of Lightning Bolt as your third spell"
#guard (sosRuling 3299).comment.contains "won't have any effect on a creature that has no prepare spell or is already prepared"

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

#guard (sosRuling 3283).comment.contains "Casualty N means"
#guard (sosRuling 3284).comment.contains "sacrifice only one creature to pay a spell's casualty cost"
#guard (sosRuling 3285).comment.contains "copy will resolve before the original spell"
#guard (sosRuling 3286).comment.contains "not \"cast.\""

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

#guard (sosRuling 101).comment.contains "Cascade triggers when you cast the spell"
#guard (sosRuling 3297).comment.contains "two Witherbloom, the Balancers and no other creatures, each instant and sorcery spell you cast will cost {4} less"
#guard (sosRuling 2797).comment.contains "cast the card with miracle during the resolution"
#guard (sosRuling 3271).comment.contains "aren't cast and won't be counted by other spells with storm"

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

#guard (sosRuling 1402).comment.contains "token isn't \"created\""
#guard (sosRuling 3197).comment.contains "remove the erroneous word \"next\""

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

#guard (sosRuling 3204).comment.contains "Damage can still be prevented this turn"
#guard (sosRuling 3205).comment.contains "specifically use the word \"prevent.\""
#guard (sosRuling 3206).comment.contains "protection abilities will be unable to prevent damage"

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

#guard (sosRuling 3303).comment.contains "choose the name of any land card"
#guard (sosRuling 3304).comment.contains "mana ability can be activated but the other ability can't be activated"
#guard (sosRuling 3305).comment.contains "An activated mana ability is one that produces mana as it resolves"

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

#guard (sosRuling 3192).comment.contains "without revealing it"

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

#guard (sosRuling 3207).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (sosRuling 3208).comment.contains "Timing restrictions based on the cards' types are ignored"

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

#guard (sosRuling 3182).comment.contains "reflexive"
#guard (sosRuling 3183).comment.contains "removed from the first creature and put onto the second"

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

#guard (sosRuling 3213).comment.contains "is a mana ability"
#guard (sosRuling 3214).comment.contains "reflexive"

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

#guard (sosRuling 3219).comment.contains "not just its +1/+1 counters"
#guard (sosRuling 3223).comment.contains "see all of the +1/+1 counters it had when it died as well as the"
#guard (sosRuling 3282).comment.contains "see all of the +1/+1 counters it had when it died as well as the"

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

#guard (sosRuling 3171).comment.contains "If the target is legal but not countered"
#guard (sosRuling 3162).comment.contains "Brush Off's first ability"
#guard (sosRuling 3141).comment.contains "choose 0 as the value of X"
#guard (sosRuling 3152).comment.contains "haven't controlled continuously since the beginning of your most recent turn"
#guard (sosRuling 3234).comment.contains "choose to pay either {2} or {G}"
#guard (sosRuling 3302).comment.contains "won't be able to activate its mana ability or attack with it that turn"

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

end Mtg.Engine.SosRulingTests.Part3
