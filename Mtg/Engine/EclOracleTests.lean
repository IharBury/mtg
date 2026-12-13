import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from EclOracleTests.lean
/-!
# Lorwyn Eclipsed (ECL) Oracle rulings table invariants

Every official Gatherer judge ruling for *Lorwyn Eclipsed* (ECL) is recorded in
`uniqueOracleRulings`. Full ECL catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for ECL rulings live in `Mtg.Engine.EclOracleTests2`,
`Mtg.Engine.EclOracleTests3`, `Mtg.Engine.EclOracleTests4`, and
`Mtg.Engine.Tests.LorwynEclipsed`.
-/

namespace Mtg.Engine.EclRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueEclOracleRulingCount == 300
#guard uniqueEclOracleRulings.all (fun r => (eclRuling r.id).id == r.id)
#guard uniqueEclOracleRulings.all (fun r => r.sets.any (· == "ecl"))
#guard (uniqueEclOracleRulings.filter (fun r => r.id ≥ 4171)).size == 231

end Mtg.Engine.EclRulingTests.Part1

-- Merged from EclOracleTests2.lean
/-
# Engine behavior for Lorwyn Eclipsed (ECL) judge rulings (part 2)

Live `Game` checks for official Gatherer ECL Oracle rulings (`4171–4265` and
shared rulings):
- `Abigale, Eloquent First-Year` (`4171–4172`): indefinite loss of all abilities
  (persists past cleanup and after Abigale leaves), flying/first strike/lifelink
  counters, and retaining abilities gained afterward.
- `Adept Watershaper` (`4173`): marked nonlethal damage on a tapped creature
  becomes lethal when it untaps or when Adept Watershaper leaves the battlefield.
- `Ashling's Command` (`4174–4178`, `2215`): Kindred card type; token copy
  ignores counters/tapped/non-copy pumps; partial-legal resolution vs. all-illegal
  fizzle.
- **Transforming double-faced cards** (`4179–4187`, `4211`): `Ashling, Rekindled //
  Ashling, Rimebound`, `Brigid, Clachan's Heart // Brigid, Doun's Mind`,
  `Oko, Lorwyn Liege // Oko, Shadowmoor Scion`, and `Eirdu, Carrier of Dawn //
  Isilu, Carrier of Twilight` — front face default, front↔back transforming,
  back-face color indicator (`4186`), front-face mana value while transformed
  (`4187`), Commander color identity across both faces (`4185`), CR 701.27g
  double-transform guard (`4184`), double-faced token copy of a back-face-up
  DFC (`4180`), and `Brigid, Doun's Mind` stackless mana ability (`4211`).
- `Assert Perfection` (`4188`), `Barbed Bloodletter` (`4190`, wither combat and
  noncombat damage), and `Bark of Doran` (`4191`, toughness combat damage without
  changing real power).
- **Blight** (`4192–4197`): all `−1/−1` counters on a single creature (`4192`),
  blighting onto a 1/1 (`4197`), unblightable board prevention (`4195`),
  `+1/+1` and `−1/−1` SBA cancellation (`4193`), and simultaneous lethal death LKI
  retaining both counter kinds (`4194`).
- `Blossombind` (`4199–4202`): wither damage deals 0 counters and marks 0 damage
  while still triggering lifelink (`4199`), existing counters remain (`4202`),
  and enchanted creature cannot pay blight cost (`4201`).
- `Boggart Cursecrafter` (`4203`) & `Boggart Mischief` (`4204`): simultaneous
  Goblin death triggers.
- `Bre of Clan Stoutarm` (`4206–4208`): end-step intervening-if life-gain check
  and free cast during resolution.
- **Evoke Incarnations** (`4214–4217`, `4250–4251`, `4263–4264`, `4396–4397`,
  `4400–4401`, `2073`): `Catharsis`, `Deceit`, `Emptiness`, `Vibrance`,
  `Wistfulness` — hybrid/total colored mana spent check (not multiplied for 3+),
  evoke trigger ordering, and MV unchanged.
- **Behold & Champion** (`4218–4228`): `Celestial Reunion` creatures-only behold
  rejecting Kindred cards/permanents (`4220`) and mixed hand+battlefield behold
  (`4221`); `Champion of the Clachan` / `Champion of the Path` leaving exiled
  card exiled if countered (`4222–4223`), returning it on LTB, and noncreature
  Kindred Elemental triggering `Champion of the Path` for 0 damage (`4224`).
- **Changeling** (`4230–4233`, `4240–4242`): all zones, overwrite by set-type,
  keeps all creature types after losing all abilities, and Kindred card type.
- `Chronicle of Victory` (`4234–4236`), `Collective Inferno` (`4237–4239`),
  `Curious Colossus` (`4243–4247`), `Dawnhand Dissident` (`4248–4249`), and
  `Doran, Besieged by Time` (`4252–4254`).
- **Persist** (`4258–4262`, `4353`): `Isilu, Carrier of Twilight` and
  `Rhys, the Evermore` — returns with `−1/−1` counter, leaves graveyard before
  resolve fails (`4258`), counter cancellation restores persist (`4259`),
  simultaneous `+1/+1` + `−1/−1` lethal death does NOT trigger persist (`4260`),
  and returned creature is a new object (`4262`).
-/

namespace Mtg.Engine.EclRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eclMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToNextPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def minusOnes (g : Game) (name : String) : Nat :=
  (namedPermanent g name).status.minusOneMinusOne

/-! ## 4171–4172 — `Abigale, Eloquent First-Year` (indefinite ability loss + gained abilities) -/

#guard (eclRuling 4171).comment.contains "gains an ability after Abigale's last ability resolves"
#guard (eclRuling 4172).comment.contains "lasts indefinitely"

#guard
  let g0 := addPermanent (everyColor (addToHand eclMain abigaleEloquentFirstYear ⟨0⟩) ⟨0⟩ 4)
    giantSpider ⟨0⟩ ⟨0⟩
  let ab := handCardNamed g0 ⟨0⟩ "Abigale, Eloquent First-Year"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ab.id)) ⟨0⟩ .pay)
  let spider := namedPermanent g1 "Giant Spider"
  let g2 := match g1.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent spider.id))) 40
    | _ => Idle.settle g1 40
  let s2 := namedPermanent g2 "Giant Spider"
  let lostReachGotCounters :=
    !g2.hasSimpleKeyword s2 .reach &&
    g2.hasSimpleKeyword s2 .flying &&
    g2.hasSimpleKeyword s2 .firstStrike &&
    g2.hasSimpleKeyword s2 .lifelink
  -- 4171: ability gained afterward (haste) is kept!
  let g3 := g2.createEffect (.keywordsUntilEot s2.id #[Keyword.haste])
  let keptHaste := g3.hasSimpleKeyword (namedPermanent g3 "Giant Spider") .haste
  -- 4172: destroy Abigale and pass to next turn — Spider STILL has no reach!
  let g4 := g3.destroyPermanent (namedPermanent g3 "Abigale, Eloquent First-Year")
  let g5 := advanceToNextPlayerMain g4 ⟨0⟩
  let s5 := namedPermanent g5 "Giant Spider"
  let persistsAfterCleanupAndLeave := !g5.hasSimpleKeyword s5 .reach && g5.hasSimpleKeyword s5 .flying
  lostReachGotCounters && keptHaste && persistsAfterCleanupAndLeave

/-! ## 4173 — `Adept Watershaper` (marked damage becomes lethal when losing indestructible) -/

#guard (eclRuling 4173).comment.contains "damage remains marked on creatures"

#guard
  let g0 := addPermanent (addPermanent (withRedMana (addToHand eclMain shock ⟨0⟩) ⟨0⟩ 2)
    adeptWatershaper ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := tapped g0 "Grizzly Bears"
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh.id (perm g1 "Grizzly Bears")) ⟨0⟩ .pay) 40
  -- Tapped Bears survived 2 damage because Adept Watershaper gives it indestructible
  let survivedTapped := onBattlefield g2 "Grizzly Bears" && (namedPermanent g2 "Grizzly Bears").status.damage == 2
  -- Destroy Adept Watershaper -> Bears loses indestructible -> SBA kills it from marked 2 damage!
  let g3 := Idle.settle (g2.destroyPermanent (namedPermanent g2 "Adept Watershaper")).checkSBA 40
  survivedTapped && !onBattlefield g3 "Grizzly Bears" && inGraveyard g3 ⟨0⟩ "Grizzly Bears"

/-! ## 4174–4178, 2215 — `Ashling's Command` (Kindred, token copy, partial resolution) -/

#guard (eclRuling 4174).comment.contains "at least one target is still legal"
#guard (eclRuling 4178).comment.contains "copies exactly what was printed"
#guard (eclRuling 2215).comment.contains "kindred is a card type"

#guard
  let g0 := addPermanent (everyColor (addToHand eclMain ashlingsCommand ⟨0⟩) ⟨0⟩ 6)
    flaringCinder ⟨0⟩ ⟨0⟩
  let g1 := tapped (plusOnes g0 "Flaring Cinder" 2) "Flaring Cinder"
  let cmd := handCardNamed g1 ⟨0⟩ "Ashling's Command"
  -- Kindred is a card type on Ashling's Command
  let isKindred := g1.hasType cmd .kindred && g1.hasSubtype cmd .elemental
  -- Choose mode 0 (create copy of target Elemental) and mode 1 (target player draws 2 cards)
  let g2 := mustApply g1 ⟨0⟩ (.cast cmd.id)
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)
  let g4 := mustApply (mustApply g3 ⟨0⟩ (.target (perm g3 "Flaring Cinder"))) ⟨0⟩ (.target (.player ⟨0⟩))
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .pay) 60
  -- Token copy of Flaring Cinder is untapped and has 0 +1/+1 counters (4178)
  let cinders := g5.battlefield.filter (·.name == "Flaring Cinder")
  let tok? := cinders.find? (·.printed.isToken)
  let tokOk := tok?.any fun t => !t.status.tapped && t.status.plusOnePlusOne == 0
  isKindred && cinders.size == 2 && tokOk

/-! ## 4179–4187, 4211 — Transforming Double-Faced Cards (`Ashling`, `Brigid`, `Oko`) -/

#guard (eclRuling 4179).comment.contains "enters with its front face up by default"
#guard (eclRuling 4180).comment.contains "double-faced token"
#guard (eclRuling 4184).comment.contains "won't transform because it already transformed"
#guard (eclRuling 4185).comment.contains "Oko, Lorwyn Liege's color identity is green and blue"
#guard (eclRuling 4186).comment.contains "color indicator that defines its color"
#guard (eclRuling 4187).comment.contains "mana value of its front face, no matter which face is up"
#guard (eclRuling 4211).comment.contains "first ability of Brigid, Doun's Mind is a mana ability"

#guard
  -- 4185: Oko, Lorwyn Liege // Oko, Shadowmoor Scion color identity is {U, G}
  let okoCi := okoLorwynLiege.colorIdentity
  let okoCiOk := okoCi.contains .blue && okoCi.contains .green && !okoCi.contains .red &&
    !okoCi.contains .white && !okoCi.contains .black
  -- 4179, 4181, 4186, 4187: Ashling enters front-face up (Red, MV 2), transforms to Ashling, Rimebound
  -- (Blue via color indicator, STILL MV 2!), then transforms BACK to Ashling, Rekindled!
  let g0 := enterPermanent (everyColor eclMain ⟨0⟩ 6) ashlingRekindled ⟨0⟩
  let front := namedPermanent g0 "Ashling, Rekindled"
  let frontOk := g0.colors front == ColorSet.singleton .red && g0.objectManaValue front == 2 &&
    !front.status.transformed
  let g1 := g0.transformPermanent ⟨0⟩ (some front.id)
  let back := namedPermanent g1 "Ashling, Rimebound"
  let backOk := back.status.transformed &&
    g1.colors back == ColorSet.singleton .blue &&
    g1.objectManaValue back == 2 &&
    !onBattlefield g1 "Ashling, Rekindled"
  -- 4180: Token copy of back-face-up Ashling, Rimebound enters back-face-up, has MV 2, and can transform!
  let cv := g1.copiableValues back
  let (g2, tok) := g1.createToken ⟨0⟩ cv
  let tokBackOk := tok.name == "Ashling, Rimebound" && tok.printed.isToken &&
    g2.objectManaValue tok == 2 && tok.printed.otherFace.isSome
  let g3 := g2.transformPermanent ⟨0⟩ (some tok.id)
  let tokFlipped := (g3.findObject? tok.id).any (fun t => t.name == "Ashling, Rekindled")
  -- Transform original Ashling BACK from Rimebound to Rekindled!
  let g4 := g3.transformPermanent ⟨0⟩ (some back.id)
  let flippedBack := (g4.findObject? back.id).any (fun a => a.name == "Ashling, Rekindled" && !a.status.transformed)
  -- 4211: Brigid, Doun's Mind first ability is a mana ability (doesn't use stack)
  let gB0 := enterPermanent eclMain brigidClachansHeart ⟨0⟩
  let gB1 := gB0.transformPermanent ⟨0⟩ (some (namedPermanent gB0 "Brigid, Clachan's Heart").id)
  let doun := namedPermanent gB1 "Brigid, Doun's Mind"
  let brigidManaAb := doun.printed.activatedAbilities.any (·.isManaAbility)
  okoCiOk && frontOk && backOk && tokBackOk && tokFlipped && flippedBack && brigidManaAb

#guard
  -- 4184 (CR 701.27g): Two transform triggers stacked for the same Brigid ->
  -- first resolves and transforms Brigid; second resolves, pays, and does NOT transform it back!
  let g0 := enterPermanent (everyColor eclMain ⟨0⟩ 6) brigidClachansHeart ⟨0⟩
  let brig := namedPermanent g0 "Brigid, Clachan's Heart"
  let trigAb := brig.printed.triggeredAbilities[1]!
  let g1 := g0.putTriggeredAbilityOnStack ⟨0⟩ brig trigAb "first main transform 1"
  let g2 := g1.putTriggeredAbilityOnStack ⟨0⟩ brig trigAb "first main transform 2"
  -- Resolve first trigger: accept paying {G} -> transforms to Brigid, Doun's Mind
  let g3 := passBoth g2
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply g3 ⟨0⟩ .accept
    | _ => g3
  -- Second trigger resolves: even if accepting payment, CR 701.27g prevents transforming back!
  let g5 := passBoth g4
  let g6 := match g5.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g5 ⟨0⟩ .accept) 40
    | _ => Idle.settle g5 40
  onBattlefield g6 "Brigid, Doun's Mind" && !onBattlefield g6 "Brigid, Clachan's Heart" &&
    logContains g6 "CR 701.27g"

#guard
  -- CR 701.27g (delayed trigger creation-time clock): Delayed trigger created while Brigid
  -- has transformCount 0; Brigid transforms BEFORE the delayed trigger triggers and goes on
  -- the stack -> when the delayed trigger resolves at end step, Brigid does NOT transform back!
  let g0 := enterPermanent eclMain brigidClachansHeart ⟨0⟩
  let brig := namedPermanent g0 "Brigid, Clachan's Heart"
  let dtEff : Effect := { body := .permanent (.transform .this) }
  let g1 := g0.registerDelayedTrigger {
    controller := ⟨0⟩
    source := some brig
    kind := .atNextStep .end dtEff
    cause := .oneShotEffect none (some brig.id) (some ⟨0⟩)
  }
  -- Transform Brigid between delayed trigger creation and end step (stack entry).
  let g2 := g1.transformPermanent ⟨0⟩ (some brig.id)
  let gEnd := Idle.settle (g2.beginStep .end) 40
  onBattlefield gEnd "Brigid, Doun's Mind" && !onBattlefield gEnd "Brigid, Clachan's Heart" &&
    logContains gEnd "already transformed since this ability was created (CR 701.27g)"

#guard
  -- CR 202.3b / 712.6d: Real transformed nonmodal DFC and CR 707.8a double-faced token use
  -- front face MV (2), whereas a copy of a back face has MV 0 — even if the copying permanent
  -- is itself a transformed double-faced permanent or a token!
  let g0 := enterPermanent (enterPermanent eclMain ashlingRekindled ⟨0⟩) brigidClachansHeart ⟨0⟩
  let ashId := (namedPermanent g0 "Ashling, Rekindled").id
  let brigId := (namedPermanent g0 "Brigid, Clachan's Heart").id
  let g1 := (g0.transformPermanent ⟨0⟩ (some ashId)).transformPermanent ⟨0⟩ (some brigId)
  let (g2, bearTok) := g1.createToken ⟨0⟩ { grizzlyBears with isToken := true }
  let ashBack := g2.object! ashId
  -- Real back face Ashling, Rimebound: MV 2
  let realBackMv2 := g2.objectManaValue ashBack == 2 && (g2.snapshot ashBack).manaValue == 2
  -- Direct CR 707.8a double-faced token copy of Ashling, Rimebound: MV 2
  let (g2Tok, dfTok) := g2.createToken ⟨0⟩ (g2.copiableValues ashBack)
  let dfTokMv2 := g2Tok.objectManaValue dfTok == 2 && (g2Tok.snapshot dfTok).manaValue == 2
  -- Make transformed Brigid (status.transformed = true) AND bearTok (isToken = true) become copies of Ashling, Rimebound!
  let becomeCopyEff : Effect := {
    targets := { slots := #[{ domain := .permanent }, { domain := .permanent }] }
    body := .installEffect (.applyContinuous .indefinite (.target 0) (.becomeCopyOf (.target 1) #[]))
  }
  let g3 := g2.applyEffect ⟨0⟩ becomeCopyEff #[.permanent brigId, .permanent ashId]
  let g4 := g3.applyEffect ⟨0⟩ becomeCopyEff #[.permanent bearTok.id, .permanent ashId]
  let brigCopy := g4.object! brigId
  let tokCopy := g4.object! bearTok.id
  let brigCopyMv0 := brigCopy.status.transformed &&
    g4.objectManaValue brigCopy == 0 && (g4.snapshot brigCopy).manaValue == 0
  let tokCopyMv0 := tokCopy.printed.isToken &&
    g4.objectManaValue tokCopy == 0 && (g4.snapshot tokCopy).manaValue == 0
  -- A token created as a copy of the permanent copying Ashling, Rimebound also has MV 0!
  let (g5, tokOfCopy) := g4.createToken ⟨0⟩ (g4.copiableValues brigCopy)
  let tokOfCopyMv0 := tokOfCopy.printed.otherFace.isNone &&
    g5.objectManaValue tokOfCopy == 0 && (g5.snapshot tokOfCopy).manaValue == 0
  realBackMv2 && dfTokMv2 && brigCopyMv0 && tokCopyMv0 && tokOfCopyMv0

/-! ## 4188, 4190 — `Assert Perfection` & `Barbed Bloodletter` (Wither combat & noncombat) -/

#guard (eclRuling 4188).comment.contains "won't deal damage"
#guard (eclRuling 4190).comment.contains "noncombat damage, such as the effect of Assert Perfection"

#guard
  -- 4190: Barbed Bloodletter flashes onto Bears (giving it wither), then Assert Perfection
  -- causes Bears to deal noncombat damage equal to its power -> puts -1/-1 counters on Hill Giant!
  let g0 := addPermanent (addPermanent (everyColor (addToHand (addToHand eclMain barbedBloodletter ⟨0⟩)
    assertPerfection ⟨0⟩) ⟨0⟩ 8) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let eq := handCardNamed g0 ⟨0⟩ "Barbed Bloodletter"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast eq.id)) ⟨0⟩ .pay)
  let g2 := match g1.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply g1 ⟨0⟩ (.target (perm g1 "Grizzly Bears"))) 40
    | _ => Idle.settle g1 40
  let ap := handCardNamed g2 ⟨0⟩ "Assert Perfection"
  let g3 := mustApply g2 ⟨0⟩ (.cast ap.id)
  let g4 := mustApply (mustApply g3 ⟨0⟩ (.target (perm g3 "Grizzly Bears"))) ⟨0⟩ (.target (perm g3 "Hill Giant"))
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .pay) 40
  -- Bears got +1/+0 from Assert Perfection -> power 3 with wither -> Hill Giant (3/3) gets 3 -1/-1 counters and dies!
  !onBattlefield g5 "Hill Giant" && inGraveyard g5 ⟨1⟩ "Hill Giant"

/-! ## 4191 — `Bark of Doran` (toughness combat damage without changing real power) -/

#guard (eclRuling 4191).comment.contains "doesn't actually change any creature's power"

#guard
  -- 0/4 creature with Bark of Doran (+0/+1 -> 0/5): power is still 0, assigns 5 combat damage!
  let wall04 := creature "Test Wall" ManaCost.empty #[.treefolk] 0 4
  let g0 := addPermanent (addPermanent eclMain wall04 ⟨0⟩ ⟨0⟩) barkOfDoran ⟨0⟩ ⟨0⟩
  let g1 := g0.attachSourceTo (namedPermanent g0 "Bark of Doran") (namedPermanent g0 "Test Wall")
  let w := namedPermanent g1 "Test Wall"
  let realPowerZero := g1.power w == 0 && g1.toughness w == 5
  let g2 := attackThen g1 #["Test Wall"]
  -- Assigns 5 combat damage (toughness 5) -> opponent life 20 -> 15!
  realPowerZero && life g2 ⟨1⟩ == 15

/-! ## 4192–4197 — Blight mechanics & `Blossombind` (`4199–4202`) -/

#guard (eclRuling 4192).comment.contains "All of the -1/-1 counters must be put on a single creature"
#guard (eclRuling 4193).comment.contains "state-based actions remove the same number of each"
#guard (eclRuling 4194).comment.contains "see all of those +1/+1 and -1/-1 counters"
#guard (eclRuling 4195).comment.contains "can't choose to blight"
#guard (eclRuling 4197).comment.contains "put the counters on a 1/1 creature you control"
#guard (eclRuling 4199).comment.contains "No -1/-1 counters are put on it, and no damage is marked on it"
#guard (eclRuling 4201).comment.contains "cost can't be paid"
#guard (eclRuling 4202).comment.contains "doesn't remove counters that are already on the enchanted creature"

#guard
  -- 4192 & 4197: Blight 2 puts BOTH -1/-1 counters on a single 1/1 creature (kills it via SBA)
  let g0 := addPermanent (addPermanent (addPermanent eclMain gutsplitterGang ⟨0⟩ ⟨0⟩)
    ragingGoblin ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gang := namedPermanent g0 "Gutsplitter Gang"
  let trigAb := gang.printed.triggeredAbilities[0]!
  let g1 := passBoth (g0.putTriggeredAbilityOnStack ⟨0⟩ gang trigAb "first main blight 2")
  let gob := namedPermanent g1 "Raging Goblin"
  let g3 := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) =>
      Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[gob.id])) 40
    | .resolutionChoice ⟨0⟩ _ =>
      let g2 := mustApply g1 ⟨0⟩ .accept
      match g2.pending with
      | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[gob.id])) 40
      | _ => Idle.settle g2 40
    | _ => Idle.settle g1 40
  -- Raging Goblin (1/1) received both -1/-1 counters and died; Bears untouched (0 -1/-1 counters) and p0 kept 20 life!
  !onBattlefield g3 "Raging Goblin" && inGraveyard g3 ⟨0⟩ "Raging Goblin" &&
    minusOnes g3 "Grizzly Bears" == 0 && life g3 ⟨0⟩ == 20

#guard
  -- 4193: Creature with 3 +1/+1 counters gets 2 -1/-1 counters -> SBA cancels 2 pairs, leaves 1 +1/+1 counter!
  let g0 := plusOnes (addPermanent eclMain grizzlyBears ⟨0⟩ ⟨0⟩) "Grizzly Bears" 3
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := (g0.recordPutCounters bears.id .minusOneMinusOne 2).checkSBA
  let b1 := namedPermanent g1 "Grizzly Bears"
  b1.status.plusOnePlusOne == 1 && b1.status.minusOneMinusOne == 0

#guard
  -- 4195 & 4201 & 4202: Blossombind keeps existing counters (4202), prevents blighting enchanted
  -- creature as an additional cost (4195, 4201) when it's your only creature!
  let g0 := plusOnes (addPermanent (everyColor (addToHand eclMain bogslithersEmbrace ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩) "Grizzly Bears" 1
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := addAttachedAura g0 blossombind bears ⟨1⟩ ⟨1⟩
  -- 4202: existing +1/+1 counter stays!
  let keptExisting := counters g1 "Grizzly Bears" == 1
  -- 4195 / 4201: cannot choose blight 1 on Bogslither's Embrace (can only pay {2} alternative)
  let be := handCardNamed g1 ⟨0⟩ "Bogslither's Embrace"
  let g2 := mustApply g1 ⟨0⟩ (.cast be.id)
  let cantChooseBlight := isErr (g2.apply ⟨0⟩ (.chooseAdditionalCost false))
  keptExisting && cantChooseBlight

#guard
  -- 4199: Creature enchanted with Blossombind takes wither + lifelink combat damage ->
  -- 0 -1/-1 counters, 0 marked damage, attacker's controller STILL gains life!
  let g0 := addPermanent (addPermanent eclMain hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.createEffect (.keywordsUntilEot bears.id #[.simple (.mechanic .wither), Keyword.lifelink])
  let g2 := addAttachedAura g1 blossombind (namedPermanent g1 "Hill Giant") ⟨0⟩ ⟨0⟩
  let g3 := attackThen g2 #["Grizzly Bears"] #[("Hill Giant", "Grizzly Bears")]
  let hg := namedPermanent g3 "Hill Giant"
  hg.status.minusOneMinusOne == 0 && hg.status.damage == 0 && life g3 ⟨0⟩ == 22

/-! ## 4203–4204 — `Boggart Cursecrafter` & `Boggart Mischief` (simultaneous Goblin dies) -/

#guard (eclRuling 4203).comment.contains "dies at the same time as one or more other Goblins"
#guard (eclRuling 4204).comment.contains "put into a graveyard from the battlefield at the same time"

#guard
  let g0 := addPermanent (addPermanent eclMain boggartCursecrafter ⟨0⟩ ⟨0⟩) ragingGoblin ⟨0⟩ ⟨0⟩
  let ids := #[(namedPermanent g0 "Boggart Cursecrafter").id, (namedPermanent g0 "Raging Goblin").id]
  let g1 := Idle.settle (g0.moveSimultaneousToGraveyard ids) 40
  -- Cursecrafter saw Raging Goblin die simultaneously -> triggered once -> opponent loses 1 life (20 -> 19)
  life g1 ⟨1⟩ == 19

/-! ## 4214–4217, 2073 — Evoke Incarnations (`Catharsis`, `Deceit`, `Emptiness`, `Vibrance`, `Wistfulness`) -/

#guard (eclRuling 4214).comment.contains "what mana was spent to pay its total cost"
#guard (eclRuling 4215).comment.contains "at least two mana of the appropriate colors"
#guard (eclRuling 4217).comment.contains "evoke triggered ability"
#guard (eclRuling 2073).comment.contains "mana value of the spell is determined by only its mana cost"

#guard
  -- Evoke Catharsis for {R}{R}: enters (MV still 6!), only {R}{R} trigger fires (+1/+1 & haste, NOT 2 tokens),
  -- then evoke sacrifices it!
  let g0 := withRedMana (addPermanent (addToHand eclMain catharsis ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let cath := handCardNamed g0 ⟨0⟩ "Catharsis"
  let g1 := mustApply g0 ⟨0⟩ (.cast cath.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ .pay
  let stackCath := g3.stack.back!.objectId
  let mvStill6 := g3.objectManaValue (g3.object! stackCath) == 6
  let g4 := Idle.settle g3 60
  -- Evoked & sacrificed; Bears got +1/+1 (3/3) and haste; NO Kithkin tokens created because {W}{W} wasn't spent!
  let bears := namedPermanent g4 "Grizzly Bears"
  mvStill6 && !onBattlefield g4 "Catharsis" && inGraveyard g4 ⟨0⟩ "Catharsis" &&
    g4.power bears == 3 && g4.hasSimpleKeyword bears .haste && creaturesNamed g4 "Kithkin" == 0

/-! ## 4220–4228 — Behold (`Celestial Reunion` & `Champion` cycle) -/

#guard (eclRuling 4220).comment.contains "doesn't allow you to behold kindred cards or kindred permanents"
#guard (eclRuling 4221).comment.contains "reveal one card and choose one creature on the battlefield"
#guard (eclRuling 4222).comment.contains "remain in exile indefinitely"
#guard (eclRuling 4224).comment.contains "won't deal any damage"

#guard
  -- 4220: Celestial Reunion cannot behold Kindred cards (only creatures!)
  let g0 := everyColor (addToHand (addToHand (addToHand eclMain celestialReunion ⟨0⟩)
    ashlingsCommand ⟨0⟩) kindleTheInnerFlame ⟨0⟩) ⟨0⟩ 6
  let cr := handCardNamed g0 ⟨0⟩ "Celestial Reunion"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ (.chooseX 4)
  -- Choosing Elemental as creature type fails to behold because Ashling's Command & Kindle are Kindred, not Creatures!
  let g3 := match g1.pending with
    | .resolutionChoice ⟨0⟩ _ =>
      match g1.apply ⟨0⟩ (.chooseName "Elemental") with
      | .ok g' => g'
      | .error _ => g1
    | _ => g1
  -- Cannot behold 2 creatures of type Elemental -> choice rejected / cannot complete behold
  let kindredRejected := !onBattlefield g3 "Ashling's Command" &&
    (match g1.apply ⟨0⟩ (.chooseName "Elemental") with
      | .error _ => true
      | .ok g' =>
        match g'.pending with
        | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => spec.candidates.size < 2
        | _ => true)
  -- 4221: With 1 Goblin on battlefield + 2 Goblin creature cards in hand, can behold 1 battlefield + 1 hand -> searched Goblin enters battlefield!
  let gB0 := addToLibraryTop (addPermanent (everyColor (addToHand (addToHand (addToHand eclMain celestialReunion ⟨0⟩)
    ragingGoblin ⟨0⟩) boggartCursecrafter ⟨0⟩) ⟨0⟩ 6) boggartPrankster ⟨0⟩ ⟨0⟩) gutsplitterGang ⟨0⟩
  let crB := handCardNamed gB0 ⟨0⟩ "Celestial Reunion"
  let gB1 := mustApply (mustApply gB0 ⟨0⟩ (.cast crB.id)) ⟨0⟩ (.chooseX 4)
  let gB3 := mustApply gB1 ⟨0⟩ (.chooseName "Goblin")
  let gB4 := mustApply gB3 ⟨0⟩ .pay
  let gobBf := namedPermanent gB4 "Boggart Prankster"
  let gobHand := handCardNamed gB4 ⟨0⟩ "Raging Goblin"
  let gB5 := mustApply gB4 ⟨0⟩ (.choosePermanents #[gobBf.id])
  let gB6 := match gB5.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply gB5 ⟨0⟩ (.choosePermanents #[gobHand.id])
    | _ => gB5
  let gB7 := passBoth gB6
  let gangLib := (gB7.player ⟨0⟩).library.find? (fun id => (gB7.object! id).name == "Gutsplitter Gang")
  let gB8 := match gB7.pending, gangLib with
    | .resolutionChoice ⟨0⟩ _, some gid => Idle.settle (mustApply gB7 ⟨0⟩ (.choosePermanents #[gid])) 40
    | _, _ => Idle.settle gB7 40
  kindredRejected && onBattlefield gB8 "Gutsplitter Gang"

#guard
  -- 4222: Champion of the Clachan exiles beheld Kithkin as additional cost;
  -- if Champion resolves and later leaves, Kithkin returns to hand; if countered, Kithkin stays exiled!
  let g0 := addPermanent (addPermanent (everyColor (addToHand eclMain championOfTheClachan ⟨0⟩) ⟨0⟩ 6)
    kinsbaileAspirant ⟨0⟩ ⟨0⟩) brigidClachansHeart ⟨0⟩ ⟨0⟩
  let champ := handCardNamed g0 ⟨0⟩ "Champion of the Clachan"
  let kith := namedPermanent g0 "Kinsbaile Aspirant"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast champ.id)) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[kith.id])
  let exiledOnCast := inExile g2 "Kinsbaile Aspirant"
  -- Branch A: Counter Champion on the stack -> Kinsbaile Aspirant stays in exile!
  let stackId := g2.stack.back!.objectId
  let gCounter := Idle.settle (g2.counterStackSpell stackId) 40
  let staysExiledWhenCountered := inExile gCounter "Kinsbaile Aspirant" && !inHand gCounter ⟨0⟩ "Kinsbaile Aspirant"
  -- Branch B: Resolve Champion, then destroy Champion -> Kinsbaile Aspirant returns to its owner's hand!
  let gRes := Idle.settle g2 40
  let gLtb := Idle.settle (gRes.destroyPermanent (namedPermanent gRes "Champion of the Clachan")) 40
  let returnedOnLtb := inHand gLtb ⟨0⟩ "Kinsbaile Aspirant" && !inExile gLtb "Kinsbaile Aspirant"
  exiledOnCast && staysExiledWhenCountered && returnedOnLtb

/-! ## 4230–4233 — Changeling (all zones, Layer 4 overwrite, Layer 6 ability loss) -/

#guard (eclRuling 4230).comment.contains "functions in all zones"
#guard (eclRuling 4231).comment.contains "overwritten"
#guard (eclRuling 4232).comment.contains "remain all creature types, even though it will no longer have changeling"

#guard
  let g0 := addToGraveyard (addPermanent eclMain changelingWayfinder ⟨0⟩ ⟨0⟩) chompingChangeling ⟨0⟩
  -- 4230: Changeling works in graveyard as well as battlefield
  let gyCh := graveyardCard g0 ⟨0⟩ "Chomping Changeling"
  let goatSub := (CardSubtype.ofOracle? "Goat").get!
  let gyAllTypes := g0.hasSubtype gyCh .goblin && g0.hasSubtype gyCh .elf && g0.hasSubtype gyCh goatSub
  -- 4232: Losing all abilities in Layer 6 leaves all creature types intact (Layer 4 CDA applied first!)
  let wf := namedPermanent g0 "Changeling Wayfinder"
  let g1 := g0.createEffect (.layered (.objects #[wf.id]) (.abilities {} .all) .indefinite)
  let wf1 := namedPermanent g1 "Changeling Wayfinder"
  let keepsTypesWithoutChangeling := !g1.hasChangeling wf1 && g1.hasSubtype wf1 .elf && g1.hasSubtype wf1 .merfolk
  gyAllTypes && keepsTypesWithoutChangeling

/-! ## 4248–4249 — `Dawnhand Dissident` (cast from exile with blight 1; leaves play OK) -/

#guard (eclRuling 4248).comment.contains "doesn't need to stay under your control throughout that process"
#guard (eclRuling 4249).comment.contains "follow any timing restrictions"

#guard
  let g0 := plusOnes (addPermanent (addPermanent (everyColor eclMain ⟨0⟩ 6) dawnhandDissident ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) "Grizzly Bears" 3
  let (g1, exBear) := g0.allocObject hillGiant ⟨0⟩ .exile none
  let dd := namedPermanent g1 "Dawnhand Dissident"
  let g2 := g1.change (.object exBear.id (.exiledBy (some dd.id)))
  -- Cast Hill Giant from exile using Dawnhand Dissident's permission (pays {3}{R} + removes 3 counters from Bears)
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.cast exBear.id)) ⟨0⟩ .pay
  let bears := namedPermanent g3 "Grizzly Bears"
  let g5 := mustApply g3 ⟨0⟩ (.choosePermanents #[bears.id, bears.id, bears.id])
  -- 4248: Destroy Dawnhand Dissident while Hill Giant is on the stack -> Hill Giant still resolves!
  let g6 := g5.destroyPermanent (namedPermanent g5 "Dawnhand Dissident")
  let g7 := Idle.settle g6 40
  onBattlefield g7 "Hill Giant" && counters g7 "Grizzly Bears" == 0

/-! ## 4252–4254 — `Doran, Besieged by Time` (cost reduction for toughness > power) -/

#guard (eclRuling 4252).comment.contains "only to generic mana in the total cost of creature spells you cast with toughness greater than their power"
#guard (eclRuling 4254).comment.contains "difference between the power and toughness"

#guard
  -- Giant Spider ({3}{G}, 2/4: toughness > power) costs {2}{G} with Doran; Hill Giant ({3}{R}, 3/3) stays {3}{R}!
  let g0 := addPermanent (addToHand (addToHand eclMain giantSpider ⟨0⟩) hillGiant ⟨0⟩)
    doranBesiegedByTime ⟨0⟩ ⟨0⟩
  let spider := handCardNamed g0 ⟨0⟩ "Giant Spider"
  let giant := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let spiderCost := g0.playManaCost spider spider.printed
  let giantCost := g0.playManaCost giant giant.printed
  spiderCost.manaValue == 3 && giantCost.manaValue == 4

/-! ## 4258–4262 — Persist (`Isilu, Carrier of Twilight` & `Rhys, the Evermore`) -/

#guard (eclRuling 4258).comment.contains "removed from the graveyard after it dies"
#guard (eclRuling 4259).comment.contains "persist ability can bring it back again if its -1/-1 counters are removed"
#guard (eclRuling 4260).comment.contains "persist won't trigger and the card won't return to the battlefield"
#guard (eclRuling 4262).comment.contains "considered a new object"

#guard
  -- Setup Isilu (back face of Eirdu, grants persist to other nontoken creatures you control) + Grizzly Bears (2/2)
  let g0 := addPermanent (enterPermanent eclMain eirduCarrierOfDawn ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := g0.transformPermanent ⟨0⟩ (some (namedPermanent g0 "Eirdu, Carrier of Dawn").id)
  -- 1. Bears with no -1/-1 counters dies -> Persist returns it with one -1/-1 counter!
  let g2 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Grizzly Bears")) 40
  let returnedWithMinus := onBattlefield g2 "Grizzly Bears" && minusOnes g2 "Grizzly Bears" == 1
  -- 2. 4259: Put a +1/+1 counter on Bears -> SBA annihilates the pair (0 -1/-1 counters) ->
  --    now dying triggers Persist AGAIN!
  let g3 := (g2.recordPutCounters (namedPermanent g2 "Grizzly Bears").id .plusOnePlusOne 1).checkSBA
  let cancelledClean := minusOnes g3 "Grizzly Bears" == 0 && counters g3 "Grizzly Bears" == 0
  let g4 := Idle.settle (g3.destroyPermanent (namedPermanent g3 "Grizzly Bears")) 40
  let returnedAgain := onBattlefield g4 "Grizzly Bears" && minusOnes g4 "Grizzly Bears" == 1
  -- 3. 4260: Creature with 1 +1/+1 counter receives 3 -1/-1 counters (3/3 -> 0/0 lethal in ONE SBA pass):
  --    simultaneous SBA death LKI sees BOTH +1/+1 and -1/-1 counters -> Persist does NOT trigger!
  let gL0 := addPermanent g1 hillGiant ⟨0⟩ ⟨0⟩ -- 3/3 with Persist from Isilu
  let gL1 := plusOnes gL0 "Hill Giant" 1 -- now 4/4 with 1 +1/+1 counter
  let hg := namedPermanent gL1 "Hill Giant"
  let gL2 := Idle.settle ((gL1.recordPutCounters hg.id .minusOneMinusOne 4).checkSBA) 40
  let noPersistOnSimultaneousLethal := !onBattlefield gL2 "Hill Giant" && inGraveyard gL2 ⟨0⟩ "Hill Giant"
  returnedWithMinus && cancelledClean && returnedAgain && noPersistOnSimultaneousLethal

end Mtg.Engine.EclRulingTests.Part2

-- Merged from EclOracleTests3.lean
/-
# Engine behavior for Lorwyn Eclipsed (ECL) judge rulings (part 3)

Live `Game` checks for official Gatherer ECL Oracle rulings (`4266–4348` and
shared rulings):
- `Figure of Fable` (`4268–4271`): indefinite subtype/PT overwrite, can activate
  regardless of current type (`4271`), checks type at resolution.
- `Flamebraider` (`4273`) & `Eclipsed Realms` (`4257`): restricted mana for
  Elemental / chosen-type sources.
- `Gathering Stone` (`4274–4275`): generic cost reduction for chosen type and
  optional reveal / optional graveyard placement (`4275`).
- `Glen Elendra's Answer` (`4279–4283`): uncounterable (`4279`), counters
  opponents' spells AND abilities on stack (`4282`), creates 1/1 Faerie only
  for each actually countered spell/ability (skipping uncounterable ones).
- `Goatnap` (`4286–4289`): changeling is a Goat (`4286`), can target own
  untapped creature (`4288`), checks Goat on resolution (`4289`).
- `Goliath Daydreamer` (`4290–4292`): exiles resolving instant/sorcery with
  dream counter (`4292`), does NOT exile countered spell (`4291`), free cast
  during attack trigger resolution ignores sorcery timing with `X = 0` (`4290`).
- `Grub, Notorious Auntie` (`4295–4296`): blight during resolution doesn't kill
  1/1 until ability finishes resolving (`4295`).
- `Hexing Squelcher` (`4299`), `High Perfect Morcant` (`4300`, `879`,
  `3356–3357`): counterspell resolves secondary effects on uncounterable spell;
  simultaneous Elf triggers + proliferate.
- `Kindle the Inner Flame` (`4303–4304`, `31–33`): flashback with behold 3
  Elementals (cannot behold the same object twice `4304`), exiled on leave stack.
- `Kinscaer Sentry` (`4305–4307`): enters attacking without firing attack
  triggers (`4305`).
- `Lasting Tarfire` (`4315`), `Lavaleaper` (`4316`), `Liminal Hold` (`4317`):
  intervening-if put-counter check; mana ability; LTB before resolve still gains
  life without exiling.
- `Maralen, Fae Ascendant` (`4318–4319`, `49`, `4208`): simultaneous Elf/Faerie
  ETB triggers and once-each-turn free cast of exiled opponent card.
- `Mirrormind Crown` (`4325–4328`): first-time-each-turn optional token
  replacement creates copies of equipped creature and does NOT trigger on a
  second token creation that turn.
- `Mornsong Aria` (`4331–4332`): prevents drawing cards, prevents gaining life,
  and prevents setting life higher while spells still resolve other effects.
- `Mutable Explorer` (`4333`): creates a token copy of `Mutavault` with `{T}:
  Add {C}` and `{1}: ... becomes a 2/2 creature with all creature types until
  end of turn. It's still a land.`
- `Nameless Inversion` (`4334`), `Oko, Lorwyn Liege` (`4337`),
  `Omni-Changeling` (`4338–4342`), `Prismabasher` (`4343`),
  `Prismatic Undercurrents` (`4344–4345`).
- `Raiding Schemes` (`4347–4348`, `403–405`, `560`, `1402`, `1769`): Conspire
  taps two creatures sharing a color, copies spell on stack (not cast, doesn't
  re-trigger conspire `4348`), two `Raiding Schemes` allow paying each conspire
  individually (`4347`), and a permanent spell copy enters as a token (`1402`).
-/

namespace Mtg.Engine.EclRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eclMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToNextPlayerMain3 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 4268–4271 — `Figure of Fable` (indefinite overwrite; activates regardless of type) -/

#guard (eclRuling 4268).comment.contains "overwrite its existing creature types"
#guard (eclRuling 4269).comment.contains "None of these abilities have durations"
#guard (eclRuling 4271).comment.contains "regardless of what creature types it currently has"

#guard
  let g0 := everyColor (addPermanent eclMain3 figureOfFable ⟨0⟩ ⟨0⟩) ⟨0⟩ 10
  let fig := namedPermanent g0 "Figure of Fable"
  -- 4271: Activate 2nd ability while Figure is only a Kithkin (NOT a Scout) -> legal to activate, does nothing!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate fig.id 1)) ⟨0⟩ .pay) 40
  let still11 := g1.power (namedPermanent g1 "Figure of Fable") == 1 &&
    !g1.hasSubtype (namedPermanent g1 "Figure of Fable") .soldier
  -- Now activate 1st ability (becomes 2/3 Kithkin Scout), then 2nd ability (becomes 4/5 Kithkin Soldier, loses Scout 4268)!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate fig.id 0)) ⟨0⟩ .pay) 40
  let isScout23 := g2.power (namedPermanent g2 "Figure of Fable") == 2 &&
    g2.toughness (namedPermanent g2 "Figure of Fable") == 3 &&
    g2.hasSubtype (namedPermanent g2 "Figure of Fable") .scout
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate fig.id 1)) ⟨0⟩ .pay) 40
  let f3 := namedPermanent g3 "Figure of Fable"
  let isSoldier45NoScout := g3.power f3 == 4 && g3.toughness f3 == 5 &&
    g3.hasSubtype f3 .soldier && !g3.hasSubtype f3 .scout
  -- 4269: Persists past cleanup into next turn!
  let g4 := advanceToNextPlayerMain3 g3 ⟨0⟩
  let persists := g4.power (namedPermanent g4 "Figure of Fable") == 4 &&
    g4.hasSubtype (namedPermanent g4 "Figure of Fable") .soldier
  still11 && isScout23 && isSoldier45NoScout && persists

/-! ## 4274–4275 — `Gathering Stone` (generic cost reduction + optional reveal/graveyard) -/

#guard (eclRuling 4274).comment.contains "only to generic mana in the total cost of spells you cast of the chosen type"
#guard (eclRuling 4275).comment.contains "If you choose not to reveal it this way, you can still put it into your graveyard"

#guard
  -- Gathering Stone enters choosing Goblin: Gutsplitter Gang ({3}{B}) costs {2}{B} (MV 3)
  let g0 := enterPermanent (addToHand eclMain3 gutsplitterGang ⟨0⟩) gatheringStone ⟨0⟩
  let g1 := match g0.pending with
    | .chooseReplacement ⟨0⟩ _ => Idle.settle (mustApply g0 ⟨0⟩ (.chooseName "Goblin")) 40
    | _ => Idle.settle g0 40
  let gang := handCardNamed g1 ⟨0⟩ "Gutsplitter Gang"
  let reduced := (g1.playManaCost gang gang.printed).manaValue == 3
  -- 4275: Trigger Gathering Stone's upkeep look-at-top with non-Goblin Grizzly Bears on top ->
  -- decline reveal, choose to put into graveyard!
  let g2 := addToLibraryTop g1 grizzlyBears ⟨0⟩
  let gs := namedPermanent g2 "Gathering Stone"
  let trigAb := gs.printed.triggeredAbilities[0]!
  let g3 := passBoth (g2.putTriggeredAbilityOnStack ⟨0⟩ gs trigAb "upkeep")
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
    | _ => Idle.settle g3 40
  reduced && inGraveyard g4 ⟨0⟩ "Grizzly Bears"

/-! ## 4279–4283 — `Glen Elendra's Answer` (uncounterable; counters spells + abilities -> Faerie tokens) -/

#guard (eclRuling 4279).comment.contains "Glen Elendra's Answer won't be countered"
#guard (eclRuling 4281).comment.contains "can't target mana abilities"
#guard (eclRuling 4282).comment.contains "spells, activated abilities, and triggered abilities your opponents control"

#guard
  -- Opponent casts Shock (counterable) + activates Figure of Fable (ability on stack) + casts
  -- an uncounterable Glen Elendra's Answer; player 0 casts Glen Elendra's Answer:
  -- counters opponent's Shock + Figure ability (2 countered -> 2 Faerie tokens!), does NOT counter
  -- opponent's uncounterable Glen Elendra's Answer!
  let g0 := everyColor (everyColor (addPermanent (addToHand (addToHand (addToHand eclMain3
    glenElendrasAnswer ⟨0⟩) shock ⟨1⟩) glenElendrasAnswer ⟨1⟩) figureOfFable ⟨1⟩ ⟨1⟩) ⟨0⟩ 10) ⟨1⟩ 10
  -- Pass priority to player 1 in main phase? Better: cast opponent's spells/abilities while p1 has priority!
  let g1 := mustApply g0 ⟨0⟩ .pass
  let oppShock := handCardNamed g1 ⟨1⟩ "Shock"
  let g2 := mustApply (proposeTargeted g1 ⟨1⟩ oppShock.id (.player ⟨0⟩)) ⟨1⟩ .pay
  let oppFig := namedPermanent g2 "Figure of Fable"
  let g3 := mustApply (mustApply g2 ⟨1⟩ (.activate oppFig.id 0)) ⟨1⟩ .pay
  let oppGea := handCardNamed g3 ⟨1⟩ "Glen Elendra's Answer"
  let g4 := mustApply (mustApply g3 ⟨1⟩ (.cast oppGea.id)) ⟨1⟩ .pay
  -- Player 1 passes -> Player 0 responds with Glen Elendra's Answer!
  let g5 := mustApply g4 ⟨1⟩ .pass
  let myGea := handCardNamed g5 ⟨0⟩ "Glen Elendra's Answer"
  let g6 := mustApply (mustApply g5 ⟨0⟩ (.cast myGea.id)) ⟨0⟩ .pay
  -- Resolve player 0's Glen Elendra's Answer first (top of stack):
  -- counters opp's Shock (1) and opp's Figure ability (2), fails to counter opp's uncounterable GEA -> 2 Faeries!
  let g7 := passBoth g6
  let p0Faeries := (g7.permanentsOf ⟨0⟩).filter (fun o => o.name == "Faerie" && o.printed.isToken)
  p0Faeries.size == 2 && inGraveyard g7 ⟨1⟩ "Shock" && g7.stack.size == 1

/-! ## 4286–4289 — `Goatnap` (changeling is a Goat; can target own untapped creature) -/

#guard (eclRuling 4286).comment.contains "creatures with the changeling ability are Goats"
#guard (eclRuling 4288).comment.contains "even one that's untapped or one you already control"

#guard
  let g0 := addPermanent (everyColor (addToHand eclMain3 goatnap ⟨0⟩) ⟨0⟩ 6)
    changelingWayfinder ⟨0⟩ ⟨0⟩
  let gn := handCardNamed g0 ⟨0⟩ "Goatnap"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ gn.id (perm g0 "Changeling Wayfinder")) ⟨0⟩ .pay) 40
  let wf := namedPermanent g1 "Changeling Wayfinder"
  -- 1/2 Changeling Wayfinder IS a Goat -> got +3/+0 (4/2) and haste!
  g1.power wf == 4 && g1.toughness wf == 2 && g1.hasSimpleKeyword wf .haste

/-! ## 4290–4292 — `Goliath Daydreamer` (exile resolving spell with dream counter; not countered; free cast) -/

#guard (eclRuling 4290).comment.contains "Timing restrictions based on the card's type are ignored"
#guard (eclRuling 4291).comment.contains "If a spell is countered or otherwise fails to resolve"
#guard (eclRuling 4292).comment.contains "normal effects before being exiled"

#guard
  let g0 := addPermanent (everyColor (addToHand (addToHand eclMain3 shock ⟨0⟩)
    lightningBolt ⟨0⟩) ⟨0⟩ 6) goliathDaydreamer ⟨0⟩ ⟨0⟩
  -- 1. Cast Shock and let it resolve -> opponent takes 2 damage (4292) AND Shock is exiled with a dream counter!
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let shEx? := g1.objects.find? (fun o => o.zone == .exile && o.name == "Shock")
  let shockExiledWithDream := life g1 ⟨1⟩ == 18 &&
    shEx?.any (fun o => o.status.counterCount .dream == 1)
  -- 2. 4291: Cast Lightning Bolt and counter it -> goes to graveyard, NOT exiled with dream counter!
  let lb := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let g2 := mustApply (proposeTargeted g1 ⟨0⟩ lb.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let lbStackId := g2.stack.back!.objectId
  let g3 := Idle.settle (g2.counterStackSpell lbStackId) 40
  let boltNotExiled := inGraveyard g3 ⟨0⟩ "Lightning Bolt" && !inExile g3 "Lightning Bolt"
  shockExiledWithDream && boltNotExiled

/-! ## 4295 — `Grub, Notorious Auntie` (blight during resolution doesn't kill before copy) -/

#guard (eclRuling 4295).comment.contains "won't die until after the ability finishes resolving"

#guard
  -- Grub, Notorious Auntie (back face of Grub, Storied Matriarch) + Raging Goblin (1/1):
  -- Attack with Grub -> accept blight 1 on Raging Goblin itself ->
  -- Goblin survives long enough to be copied (token created!) and then dies via SBA!
  let g0 := addPermanent (enterPermanent eclMain3 grubStoriedMatriarch ⟨0⟩)
    ragingGoblin ⟨0⟩ ⟨0⟩
  let g1 := g0.transformPermanent ⟨0⟩ (some (namedPermanent g0 "Grub, Storied Matriarch").id)
  let gC := skipToPending g1 .declareAttackers 80
  let grub := namedPermanent gC "Grub, Notorious Auntie"
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[grub.id])
  let g2 := passBoth gAtt
  let gob := namedPermanent g2 "Raging Goblin"
  let g4 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[gob.id])) 40
    | _ => Idle.settle g2 40
  -- Original Raging Goblin died to SBA, tapped & attacking token copy of Raging Goblin is on the battlefield!
  inGraveyard g4 ⟨0⟩ "Raging Goblin" && onBattlefield g4 "Raging Goblin" &&
    (namedPermanent g4 "Raging Goblin").printed.isToken

/-! ## 4303–4304, 32 — `Kindle the Inner Flame` (flashback behold 3 Elementals, distinct objects) -/

#guard (eclRuling 4304).comment.contains "can't behold the same object more than once"
#guard (eclRuling 32).comment.contains "always be exiled afterward"

#guard
  -- Cast Kindle the Inner Flame via flashback from graveyard with 2 Elementals on battlefield + 2 in hand!
  let g0 := addPermanent (addPermanent (everyColor (addToHand (addToHand (addToGraveyard eclMain3
    kindleTheInnerFlame ⟨0⟩) sizzlingChangeling ⟨0⟩) ashlingRekindled ⟨0⟩) ⟨0⟩ 6) flaringCinder ⟨0⟩ ⟨0⟩)
    soulbrightSeeker ⟨0⟩ ⟨0⟩
  let kf := graveyardCard g0 ⟨0⟩ "Kindle the Inner Flame"
  let fc := namedPermanent g0 "Flaring Cinder"
  let ss := namedPermanent g0 "Soulbright Seeker"
  let sc := handCardNamed g0 ⟨0⟩ "Sizzling Changeling"
  -- Propose flashback cast, target Flaring Cinder, pay mana, then behold all 3 distinct Elementals (2 bf + 1 hand)!
  let g1 := mustApply g0 ⟨0⟩ (.cast kf.id)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.target (.permanent fc.id))) ⟨0⟩ .pay
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[fc.id])
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[ss.id])
  let g6 := Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[sc.id])) 40
  -- Created token copy of Flaring Cinder AND Kindle the Inner Flame is exiled (32)!
  creaturesNamed g6 "Flaring Cinder" == 2 && inExile g6 "Kindle the Inner Flame" &&
    !inGraveyard g6 ⟨0⟩ "Kindle the Inner Flame"

/-! ## 4316–4317 — `Lavaleaper` (mana ability) & `Liminal Hold` (LTB before resolve) -/

#guard (eclRuling 4316).comment.contains "Lavaleaper's last ability is a mana ability"
#guard (eclRuling 4317).comment.contains "won't be exiled. You'll still gain life"

#guard
  -- 4317: Liminal Hold ETB triggers targeting opponent's Bears; destroy Liminal Hold in response ->
  -- Bears is NOT exiled, controller STILL gains 2 life (20 -> 22)!
  let g0 := addPermanent (everyColor (addToHand eclMain3 liminalHold ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let lh := handCardNamed g0 ⟨0⟩ "Liminal Hold"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast lh.id)) ⟨0⟩ .pay)
  let g2 := match g1.pending with
    | .chooseTargets ⟨0⟩ => mustApply g1 ⟨0⟩ (.target (perm g1 "Grizzly Bears"))
    | _ => g1
  -- Destroy Liminal Hold while its ETB trigger is still on the stack
  let g3 := Idle.settle (g2.destroyPermanent (namedPermanent g2 "Liminal Hold")) 40
  onBattlefield g3 "Grizzly Bears" && !inExile g3 "Grizzly Bears" && life g3 ⟨0⟩ == 22

/-! ## 4325–4328 — `Mirrormind Crown` (first-time-each-turn optional token copy replacement) -/

#guard (eclRuling 4325).comment.contains "enters abilities of the copied creature will trigger"
#guard (eclRuling 4328).comment.contains "copy exactly what was printed on the equipped creature"

#guard
  -- Equip Mirrormind Crown to Grizzly Bears (with a +1/+1 counter), create 1 Food token ->
  -- Accept Mirrormind Crown replacement -> creates an untapped Grizzly Bears token with 0 counters!
  -- Then create a 2nd Food token the same turn -> Mirrormind Crown does NOT apply a second time!
  let g0 := plusOnes (addPermanent (addPermanent eclMain3 mirrormindCrown ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) "Grizzly Bears" 2
  let g1 := g0.attachSourceTo (namedPermanent g0 "Mirrormind Crown") (namedPermanent g0 "Grizzly Bears")
  let (g2, _) := g1.createToken ⟨0⟩ foodToken
  let g3 := match g2.pending with
    | .chooseReplacement ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
    | _ => Idle.settle g2 40
  let bearsAfterFirst := g3.battlefield.filter (·.name == "Grizzly Bears")
  let tokOk := bearsAfterFirst.size == 2 &&
    bearsAfterFirst.any (fun o => o.printed.isToken && o.status.plusOnePlusOne == 0)
  -- Second token creation this turn: creates a normal Food token (no replacement prompt!)
  let (g4, tok2) := g3.createToken ⟨0⟩ foodToken
  tokOk && g4.pending == .none && tok2.name == "Food" && creaturesNamed g4 "Grizzly Bears" == 2

/-! ## 4331–4332 — `Mornsong Aria` (can't draw cards, can't gain life, can't set life higher) -/

#guard (eclRuling 4331).comment.contains "life total doesn't change"
#guard (eclRuling 4332).comment.contains "No player will draw cards or gain life, but any other effects"

#guard
  let g0 := addPermanent eclMain3 mornsongAria ⟨0⟩ ⟨0⟩
  -- 4332: Drawing a card does nothing while Mornsong Aria is on the battlefield
  let hBefore := handSize g0 ⟨0⟩
  let g1 := g0.draw ⟨0⟩ 2
  let noDraw := handSize g1 ⟨0⟩ == hBefore
  -- 4332: Gaining life does nothing
  let g2 := g1.gainLife ⟨0⟩ 5
  let noGain := life g2 ⟨0⟩ == 20
  -- 4331: Setting life total higher (20 -> 25) does nothing, while setting lower (20 -> 15) works!
  let g3 := g2.setLife ⟨0⟩ 25 "set life higher"
  let noSetHigher := life g3 ⟨0⟩ == 20
  let g4 := g3.setLife ⟨0⟩ 15 "set life lower"
  let setLowerWorks := life g4 ⟨0⟩ == 15
  noDraw && noGain && noSetHigher && setLowerWorks

/-! ## 4333 — `Mutable Explorer` (creates token copy of `Mutavault`) -/

#guard (eclRuling 4333).comment.contains "copy of the card Mutavault"

#guard
  let g0 := everyColor (addToHand eclMain3 mutableExplorer ⟨0⟩) ⟨0⟩ 6
  let meCard := handCardNamed g0 ⟨0⟩ "Mutable Explorer"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast meCard.id)) ⟨0⟩ .pay) 40
  let mv := namedPermanent g1 "Mutavault"
  let isLandTok := mv.printed.isToken && g1.isLand mv && !g1.isCreature mv
  -- Activate Mutavault's {1} ability -> becomes a 2/2 creature with all creature types, still a land!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate mv.id 1)) ⟨0⟩ .pay) 40
  let mv2 := namedPermanent g2 "Mutavault"
  let goatSub := (CardSubtype.ofOracle? "Goat").get!
  isLandTok && g2.isLand mv2 && g2.isCreature mv2 && g2.power mv2 == 2 && g2.toughness mv2 == 2 &&
    g2.hasSubtype mv2 .goblin && g2.hasSubtype mv2 .elf && g2.hasSubtype mv2 goatSub

/-! ## 4334 — `Nameless Inversion` (loses all creature types; gains new type later) -/

#guard (eclRuling 4334).comment.contains "loses all creature types"

#guard
  let g0 := addPermanent (everyColor (addToHand eclMain3 namelessInversion ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let ni := handCardNamed g0 ⟨0⟩ "Nameless Inversion"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ ni.id (perm g0 "Grizzly Bears")) ⟨0⟩ .pay) 40
  let b1 := namedPermanent g1 "Grizzly Bears"
  -- 2/2 Bears gets +3/-3 -> 5/-1 dies! Use Hill Giant (3/3 -> 6/0 dies)! Use Craw Wurm (6/4 -> 9/1 survives!)
  let _ := b1
  let gA0 := addPermanent (everyColor (addToHand eclMain3 namelessInversion ⟨0⟩) ⟨0⟩ 4)
    crawWurm ⟨0⟩ ⟨0⟩
  let niA := handCardNamed gA0 ⟨0⟩ "Nameless Inversion"
  let gA1 := Idle.settle (mustApply (proposeTargeted gA0 ⟨0⟩ niA.id (perm gA0 "Craw Wurm")) ⟨0⟩ .pay) 40
  let w1 := namedPermanent gA1 "Craw Wurm"
  gA1.power w1 == 9 && gA1.toughness w1 == 1 && !gA1.hasSubtype w1 .wurm &&
    ((gA1.subtypes w1).filter CardSubtype.isCreatureType).isEmpty

/-! ## 4343 — `Prismabasher` (Vivid X computed on trigger for max targets, re-evaluated on resolve for pump) -/

#guard (eclRuling 4343).comment.contains "defining the maximum number of target creatures"

#guard
  -- Control only green Prismabasher (1 color = X=1 on trigger) + Bears; cast Prismabasher (enters -> 1 color -> max 1 target).
  -- Before ETB trigger resolves, put a red permanent on battlefield (now 2 colors = X=2 on resolution!) ->
  -- targeted Bears gets +2/+2 (4/4)!
  let g0 := addPermanent (everyColor (addToHand eclMain3 prismabasher ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let pb := handCardNamed g0 ⟨0⟩ "Prismabasher"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast pb.id)) ⟨0⟩ .pay)
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := match g1.pending with
    | .chooseTargets ⟨0⟩ => mustApply g1 ⟨0⟩ (.target (.permanent bears.id))
    | _ => g1
  -- Add red Raging Goblin before trigger resolves -> now 2 colors (Green + Red)!
  let g3 := Idle.settle (addPermanent g2 ragingGoblin ⟨0⟩ ⟨0⟩) 40
  let b3 := namedPermanent g3 "Grizzly Bears"
  g3.power b3 == 4 && g3.toughness b3 == 4

/-! ## 4347–4348, 1402 — `Raiding Schemes` (Conspire single & double; copy isn't cast) -/

#guard (eclRuling 4347).comment.contains "pay for each of those abilities individually"
#guard (eclRuling 4348).comment.contains "won't trigger"
#guard (eclRuling 1402).comment.contains "copy of a permanent spell becomes a token"

#guard
  -- Raiding Schemes + 2 red creatures (Raging Goblin, Hill Giant) + Shock in hand:
  -- Cast Shock at opponent, announce Conspire tapping both red creatures -> copies Shock ->
  -- opponent takes 2 + 2 = 4 damage (20 -> 16), and copy does NOT trigger Conspire again (4348)!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (addToHand eclMain3 shock ⟨0⟩) ⟨0⟩ 6)
    raidingSchemes ⟨0⟩ ⟨0⟩) ragingGoblin ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gob := namedPermanent g0 "Raging Goblin"
  let hg := namedPermanent g0 "Hill Giant"
  let g1 := mustApply g0 ⟨0⟩ (.cast sh.id)
  -- Announce Conspire (choose 2 red creatures to tap) -> target opp -> pay!
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[gob.id, hg.id])
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g5 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 60
  life g5 ⟨1⟩ == 16 && (namedPermanent g5 "Raging Goblin").status.tapped &&
    (namedPermanent g5 "Hill Giant").status.tapped

end Mtg.Engine.EclRulingTests.Part3

-- Merged from EclOracleTests4.lean
/-
# Engine behavior for Lorwyn Eclipsed (ECL) judge rulings (part 4)

Live `Game` checks for official Gatherer ECL Oracle rulings (`4349–4401` and
shared rulings):
- `Reluctant Dounguard` (`4350`), `Requiting Hex` (`4351`), `Retched Wretch`
  (`4352`), `Rime Chill` (`4354`), `Rooftop Percher` (`4355`).
- `Run Away Together` (`4356–4357`): both controlled by same player at
  resolution → both illegal, spell fizzles (`4356`); one leaves battlefield
  with different LKI controller → other returns (`4357`); one stolen by the
  other's controller and then leaves battlefield (same LKI controller) → both
  illegal, spell fizzles (`4357`).
- `Safewright Cavalry` (`4358`): menace + "can't be blocked by more than one
  creature" makes it unblockable.
- `Sanar, Innovative First-Year` (`4359–4360`, `2145–2146`): Vivid exiles up to
  one card per color controlled (lands are colorless), timing rules enforced.
- `Shimmerwilds Growth` (`4363–4364`), `Slumbering Walker` (`4365`),
  `Soulbright Seeker` (`4366–4367`): targeted non-mana ability (`4366`) adds
  `{R}{R}{R}{R}` ONLY on its third resolution in a turn (`4367`).
- `Spinerock Tyrant` (`4368–4369`, `404–405`, `1769`): copies single-target
  instant/sorcery and grants wither to BOTH original and copy, dealing `−1/−1`
  counters.
- `Springleaf Drum` (`4370`): taps summoning-sick creature for mana.
- `Spry and Mighty` (`4371–4372`): chooses two controlled creatures and computes
  their power difference; does nothing with fewer than two creatures (`4371`).
- `Squawkroaster` (`4373`), `Sunderflock` (`4374–4377`),
  `Tam, Mindful First-Year` (`4380`), `Twinflame Travelers` (`4391–4393`).
- `Unbury` (`4394–4395`): mode 2 requires shared creature type (not artifact or
  legendary `4395`); if one card leaves graveyard, the other still returns if
  it shares a creature type with the departed card's LKI (`4394`).
- `Warren Torchmaster` (`4398`) & `Wary Farmer` (`4399`): reflexive blight
  trigger & end-step intervening-if.
-/

namespace Mtg.Engine.EclRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eclMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def minusOnes4 (g : Game) (name : String) : Nat :=
  (namedPermanent g name).status.minusOneMinusOne

/-! ## 4351, 4354–4355 — `Requiting Hex`, `Rime Chill`, `Rooftop Percher` -/

#guard (eclRuling 4351).comment.contains "won't gain life even if the additional cost was paid"
#guard (eclRuling 4354).comment.contains "You won't draw a card"
#guard (eclRuling 4355).comment.contains "You don't have to choose any targets"

#guard
  -- 4351: Requiting Hex with blight 1 paid, target destroyed before resolve -> fizzles, no life gained!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (addToHand eclMain4 requitingHex ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) ragingGoblin ⟨1⟩ ⟨1⟩
  let rh := handCardNamed g0 ⟨0⟩ "Requiting Hex"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gob := namedPermanent g0 "Raging Goblin"
  let g1 := mustApply g0 ⟨0⟩ (.cast rh.id)
  let g2 := mustApply g1 ⟨0⟩ .accept -- choose to blight 1
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.permanent gob.id))) ⟨0⟩ .pay
  let g5 := mustApply g3 ⟨0⟩ (.choosePermanents #[bears.id])
  -- Destroy target Raging Goblin before Requiting Hex resolves
  let g6 := Idle.settle (g5.destroyPermanent (namedPermanent g5 "Raging Goblin")) 40
  life g6 ⟨0⟩ == 20 && minusOnes4 g6 "Grizzly Bears" == 1

/-! ## 4356–4357 — `Run Away Together` (same controller fizzle + LKI controller check) -/

#guard (eclRuling 4356).comment.contains "both targets are illegal. The spell doesn't resolve"
#guard (eclRuling 4357).comment.contains "use its last known information"

#guard
  let g0 := addPermanent (addPermanent (everyColor (addToHand eclMain4 runAwayTogether ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let rat := handCardNamed g0 ⟨0⟩ "Run Away Together"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rat.id)) ⟨0⟩
    (.targets #[.permanent bears.id, .permanent giant.id])) ⟨0⟩ .pay
  -- Case 1 (4356): Player 1 steals Grizzly Bears before resolution -> both controlled by player 1 -> fizzles!
  let gSame := Idle.settle (gCast.createEffect (.control bears.id ⟨1⟩ true)) 40
  let fizzledSameCtrl := onBattlefield gSame "Grizzly Bears" && onBattlefield gSame "Hill Giant"
  -- Case 2 (4357a): Grizzly Bears (controlled by player 0) dies before resolution ->
  -- LKI controller of Bears is player 0 != player 1 -> Hill Giant STILL returns to player 1's hand!
  let gDiffLki := Idle.settle (gCast.destroyPermanent (namedPermanent gCast "Grizzly Bears")) 40
  let returnedWithDiffLki := !onBattlefield gDiffLki "Hill Giant" && inHand gDiffLki ⟨1⟩ "Hill Giant"
  -- Case 3 (4357b): Player 1 steals Grizzly Bears AND THEN Bears dies before resolution ->
  -- LKI controller of Bears is player 1 == Hill Giant's controller -> BOTH targets illegal -> Hill Giant stays!
  let gSteal := gCast.createEffect (.control bears.id ⟨1⟩ true)
  let gSameLki := Idle.settle (gSteal.destroyPermanent (namedPermanent gSteal "Grizzly Bears")) 40
  let fizzledSameLki := onBattlefield gSameLki "Hill Giant" && !inHand gSameLki ⟨1⟩ "Hill Giant"
  fizzledSameCtrl && returnedWithDiffLki && fizzledSameLki

/-! ## 4358 — `Safewright Cavalry` (menace + max 1 blocker = unblockable) -/

#guard (eclRuling 4358).comment.contains "can't be blocked at all"

#guard
  let g0 := addPermanent (addPermanent (addPermanent eclMain4 safewrightCavalry ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let cav := namedPermanent g0 "Safewright Cavalry"
  let g1 := g0.createEffect (.keywordsUntilEot cav.id #[Keyword.menace])
  let gC := passBoth (skipTo g1 .beginningOfCombat 80)
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[(namedPermanent gC "Safewright Cavalry").id])
  let gDB := skipToPending gAtt .declareBlockers 80
  let cid := (namedPermanent gDB "Safewright Cavalry").id
  let b1 := (namedPermanent gDB "Grizzly Bears").id
  let b2 := (namedPermanent gDB "Hill Giant").id
  -- Blocking with 1 creature violates Menace; blocking with 2 violates "can't be blocked by more than one"!
  isErr4 (gDB.apply ⟨1⟩ (.declareBlockers #[(b1, cid)])) &&
    isErr4 (gDB.apply ⟨1⟩ (.declareBlockers #[(b1, cid), (b2, cid)]))

/-! ## 4366–4367 — `Soulbright Seeker` (non-mana targeted ability; adds {R}{R}{R}{R} ONLY on 3rd resolution) -/

#guard (eclRuling 4366).comment.contains "not a mana ability"
#guard (eclRuling 4367).comment.contains "only the third time Soulbright Seeker's last ability resolves in a turn"

#guard
  let g0 := withRedMana (addPermanent eclMain4 soulbrightSeeker ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let ss := namedPermanent g0 "Soulbright Seeker"
  -- 4366: Not a mana ability (has a target)
  let notManaAb := !ss.printed.activatedAbilities[0]!.isManaAbility
  let actOnce (g : Game) : Game :=
    let s := namedPermanent g "Soulbright Seeker"
    Idle.settle (mustApply (mustApply (mustApply g ⟨0⟩ (.activate s.id 0)) ⟨0⟩ (.target (.permanent s.id))) ⟨0⟩ .pay) 40
  -- 1st resolution: 4 -> 3 red mana (no bonus)
  let g1 := actOnce g0
  let r1 := (g1.player ⟨0⟩).manaPool.get (.colored .red) == 3
  -- 2nd resolution: 3 -> 2 red mana (no bonus)
  let g2 := actOnce g1
  let r2 := (g2.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- 3rd resolution: 2 - 1 + 4 = 5 red mana!
  let g3 := actOnce g2
  let r3 := (g3.player ⟨0⟩).manaPool.get (.colored .red) == 5
  -- 4th resolution: 5 - 1 = 4 red mana (NO bonus on 4th!)
  let g4 := actOnce g3
  let r4 := (g4.player ⟨0⟩).manaPool.get (.colored .red) == 4
  notManaAb && r1 && r2 && r3 && r4

/-! ## 4368–4369 — `Spinerock Tyrant` (copies single-target spell & grants wither to both!) -/

#guard (eclRuling 4368).comment.contains "combat damage or noncombat damage, is dealt in the form of -1/-1 counters"

#guard
  -- Control Spinerock Tyrant; cast Shock targeting opponent's 6/4 Craw Wurm ->
  -- accept copy -> BOTH original Shock and copy gain wither -> Craw Wurm receives 2 + 2 = 4 -1/-1 counters and dies!
  let g0 := addPermanent (addPermanent (everyColor (addToHand eclMain4 shock ⟨0⟩) ⟨0⟩ 6)
    spinerockTyrant ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (perm g0 "Craw Wurm")) ⟨0⟩ .pay
  -- Spinerock Tyrant trigger resolves: accept copying Shock (keeping target Craw Wurm)
  let g2 := passBoth g1
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ .accept) 60
    | _ => Idle.settle g2 60
  -- Craw Wurm (6/4) took 4 wither damage (4 -1/-1 counters -> 2/0) and died!
  !onBattlefield g3 "Craw Wurm" && inGraveyard g3 ⟨1⟩ "Craw Wurm"

/-! ## 4370 — `Springleaf Drum` (can tap summoning-sick creature) -/

#guard (eclRuling 4370).comment.contains "hasn't been under your control since your most recent turn began"

#guard
  let g0 := insertObject (addPermanent eclMain4 springleafDrum ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩) { summoningSick := true }
  let drum := namedPermanent g0 "Springleaf Drum"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility drum.id 0 #[.colored .blue] #[bears.id])
  (g1.player ⟨0⟩).manaPool.get (.colored .blue) == 1 && (namedPermanent g1 "Grizzly Bears").status.tapped

/-! ## 4371–4372 — `Spry and Mighty` (chooses 2 creatures, power difference; < 2 does nothing) -/

#guard (eclRuling 4371).comment.contains "don't control two creatures as Spry and Mighty resolves"
#guard (eclRuling 4372).comment.contains "subtract the smaller of those two numbers from the larger one"

#guard
  -- Control Craw Wurm (6/4) + Raging Goblin (1/1) -> power diff = 6 - 1 = 5 -> both get +5/+5!
  let g0 := addPermanent (addPermanent (everyColor (addToHand eclMain4 spryAndMighty ⟨0⟩) ⟨0⟩ 6)
    crawWurm ⟨0⟩ ⟨0⟩) ragingGoblin ⟨0⟩ ⟨0⟩
  let sm := handCardNamed g0 ⟨0⟩ "Spry and Mighty"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sm.id)) ⟨0⟩ .pay)
  let cw := namedPermanent g1 "Craw Wurm"
  let rg := namedPermanent g1 "Raging Goblin"
  let g2 := match g1.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[cw.id, rg.id])) 40
    | _ => Idle.settle g1 40
  let bothPumped := g2.power (namedPermanent g2 "Craw Wurm") == 11 &&
    g2.power (namedPermanent g2 "Raging Goblin") == 6
  -- 4371: With only 1 creature, Spry and Mighty does nothing!
  let gB0 := addPermanent (everyColor (addToHand eclMain4 spryAndMighty ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let smB := handCardNamed gB0 ⟨0⟩ "Spry and Mighty"
  let gB1 := Idle.settle (mustApply (mustApply gB0 ⟨0⟩ (.cast smB.id)) ⟨0⟩ .pay) 40
  bothPumped && gB1.power (namedPermanent gB1 "Grizzly Bears") == 2

/-! ## 4380 — `Tam, Mindful First-Year` ("hexproof from each color" excludes colorless) -/

#guard (eclRuling 4380).comment.contains "Colorless is not a color"

#guard
  -- Tam grants each other creature you control hexproof from each of its colors;
  -- activate Tam's {T} ability targeting Bears so Bears becomes all 5 colors ->
  -- opponent's red Shock CANNOT target Bears, but colorless Colorless Ping CAN target Bears!
  let colorlessPing := instant "Colorless Ping" (ManaCost.ofGeneric 1)
    "Colorless Ping deals 1 damage to any target." (some (Effect.dealDamage 1))
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (everyColor (addToHand (addToHand eclMain4
    shock ⟨1⟩) colorlessPing ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6) tamMindfulFirstYear ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩
  let tam := namedPermanent g0 "Tam, Mindful First-Year"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate tam.id 0)) ⟨0⟩ (.target (.permanent bears.id))) 40
  let g3 := mustApply g1 ⟨0⟩ .pass
  let oppShock := handCardNamed g3 ⟨1⟩ "Shock"
  let oppPing := handCardNamed g3 ⟨1⟩ "Colorless Ping"
  let bearsId := (namedPermanent g3 "Grizzly Bears").id
  let shockBlocked := isErr4 ((g3.apply ⟨1⟩ (.cast oppShock.id)).bind fun g => g.apply ⟨1⟩ (.target (.permanent bearsId)))
  let pingAllowed := !isErr4 ((g3.apply ⟨1⟩ (.cast oppPing.id)).bind fun g => g.apply ⟨1⟩ (.target (.permanent bearsId)))
  shockBlocked && pingAllowed

/-! ## 4394–4395 — `Unbury` (mode 2 shared creature type + LKI when one leaves graveyard) -/

#guard (eclRuling 4394).comment.contains "shares a creature type" || (eclRuling 4394).comment.contains "has a creature type that the other card had as it left your graveyard"
#guard (eclRuling 4395).comment.contains "must share at least one creature type"

#guard
  -- Mode 2 with two Elves (Llanowar Elves + Lys Alana Dignitary) and one Goblin (Raging Goblin):
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (everyColor (addToHand eclMain4 unbury ⟨0⟩) ⟨0⟩ 6)
    llanowarElves ⟨0⟩) lysAlanaDignitary ⟨0⟩) ragingGoblin ⟨0⟩
  let unb := handCardNamed g0 ⟨0⟩ "Unbury"
  let elf1 := graveyardCard g0 ⟨0⟩ "Llanowar Elves"
  let elf2 := graveyardCard g0 ⟨0⟩ "Lys Alana Dignitary"
  let gob := graveyardCard g0 ⟨0⟩ "Raging Goblin"
  -- 4395: Elf + Goblin cannot be chosen for mode 2 (don't share a creature type)
  let gM := mustApply (mustApply g0 ⟨0⟩ (.cast unb.id)) ⟨0⟩ (.chooseMode 1)
  let mismatchRejected := isErr4 (gM.apply ⟨0⟩ (.targets #[.card elf1.id, .card gob.id]))
  -- 4394: Target both Elves; exile elf1 before Unbury resolves -> elf2 STILL returns to hand
  -- because it shares creature type Elf with elf1's LKI!
  let gCast := mustApply (mustApply gM ⟨0⟩ (.targets #[.card elf1.id, .card elf2.id])) ⟨0⟩ .pay
  let (gEx, _) := gCast.move elf1.id .exile none
  let gDone := Idle.settle gEx 40
  mismatchRejected && inHand gDone ⟨0⟩ "Lys Alana Dignitary" && inExile gDone "Llanowar Elves"

end Mtg.Engine.EclRulingTests.Part4
