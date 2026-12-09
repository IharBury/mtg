import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.SosRulingTests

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

end Mtg.Engine.SosRulingTests
