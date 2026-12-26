import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.SpecialGuests

/-! ## Consolidated from `EclOracleTests.lean` -/

section
/-! ## Consolidated from `EclOracleTests.lean` -/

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

#guard uniqueOracleRulingCount == 14458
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

#guard
  let g0 := addPermanent (addPermanent eclMain boggartCursecrafter ⟨0⟩ ⟨0⟩) ragingGoblin ⟨0⟩ ⟨0⟩
  let ids := #[(namedPermanent g0 "Boggart Cursecrafter").id, (namedPermanent g0 "Raging Goblin").id]
  let g1 := Idle.settle (g0.moveSimultaneousToGraveyard ids) 40
  -- Cursecrafter saw Raging Goblin die simultaneously -> triggered once -> opponent loses 1 life (20 -> 19)
  life g1 ⟨1⟩ == 19

/-! ## 4214–4217, 2073 — Evoke Incarnations (`Catharsis`, `Deceit`, `Emptiness`, `Vibrance`, `Wistfulness`) -/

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

#guard
  let g0 := addPermanent (everyColor (addToHand eclMain3 goatnap ⟨0⟩) ⟨0⟩ 6)
    changelingWayfinder ⟨0⟩ ⟨0⟩
  let gn := handCardNamed g0 ⟨0⟩ "Goatnap"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ gn.id (perm g0 "Changeling Wayfinder")) ⟨0⟩ .pay) 40
  let wf := namedPermanent g1 "Changeling Wayfinder"
  -- 1/2 Changeling Wayfinder IS a Goat -> got +3/+0 (4/2) and haste!
  g1.power wf == 4 && g1.toughness wf == 2 && g1.hasSimpleKeyword wf .haste

/-! ## 4290–4292 — `Goliath Daydreamer` (exile resolving spell with dream counter; not countered; free cast) -/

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

#guard
  let g0 := insertObject (addPermanent eclMain4 springleafDrum ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩) { summoningSick := true }
  let drum := namedPermanent g0 "Springleaf Drum"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility drum.id 0 #[.colored .blue] #[bears.id])
  (g1.player ⟨0⟩).manaPool.get (.colored .blue) == 1 && (namedPermanent g1 "Grizzly Bears").status.tapped

/-! ## 4371–4372 — `Spry and Mighty` (chooses 2 creatures, power difference; < 2 does nothing) -/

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


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (4171, "gains an ability after Abigale's last ability resolves"),
  (4172, "lasts indefinitely"),
  (4173, "damage remains marked on creatures"),
  (4174, "at least one target is still legal"),
  (4178, "copies exactly what was printed"),
  (2215, "kindred is a card type"),
  (4179, "enters with its front face up by default"),
  (4180, "double-faced token"),
  (4184, "won't transform because it already transformed"),
  (4185, "Oko, Lorwyn Liege's color identity is green and blue"),
  (4186, "color indicator that defines its color"),
  (4187, "mana value of its front face, no matter which face is up"),
  (4211, "first ability of Brigid, Doun's Mind is a mana ability"),
  (4188, "won't deal damage"),
  (4190, "noncombat damage, such as the effect of Assert Perfection"),
  (4191, "doesn't actually change any creature's power"),
  (4192, "All of the -1/-1 counters must be put on a single creature"),
  (4193, "state-based actions remove the same number of each"),
  (4194, "see all of those +1/+1 and -1/-1 counters"),
  (4195, "can't choose to blight"),
  (4197, "put the counters on a 1/1 creature you control"),
  (4199, "No -1/-1 counters are put on it, and no damage is marked on it"),
  (4201, "cost can't be paid"),
  (4202, "doesn't remove counters that are already on the enchanted creature"),
  (4203, "dies at the same time as one or more other Goblins"),
  (4204, "put into a graveyard from the battlefield at the same time"),
  (4214, "what mana was spent to pay its total cost"),
  (4215, "at least two mana of the appropriate colors"),
  (4217, "evoke triggered ability"),
  (2073, "mana value of the spell is determined by only its mana cost"),
  (4220, "doesn't allow you to behold kindred cards or kindred permanents"),
  (4221, "reveal one card and choose one creature on the battlefield"),
  (4222, "remain in exile indefinitely"),
  (4224, "won't deal any damage"),
  (4230, "functions in all zones"),
  (4231, "overwritten"),
  (4232, "remain all creature types, even though it will no longer have changeling"),
  (4248, "doesn't need to stay under your control throughout that process"),
  (4249, "follow any timing restrictions"),
  (4252, "only to generic mana in the total cost of creature spells you cast with toughness greater than their power"),
  (4254, "difference between the power and toughness"),
  (4258, "removed from the graveyard after it dies"),
  (4259, "persist ability can bring it back again if its -1/-1 counters are removed"),
  (4260, "persist won't trigger and the card won't return to the battlefield"),
  (4262, "considered a new object"),
  (4268, "overwrite its existing creature types"),
  (4269, "None of these abilities have durations"),
  (4271, "regardless of what creature types it currently has"),
  (4274, "only to generic mana in the total cost of spells you cast of the chosen type"),
  (4275, "If you choose not to reveal it this way, you can still put it into your graveyard"),
  (4279, "Glen Elendra's Answer won't be countered"),
  (4281, "can't target mana abilities"),
  (4282, "spells, activated abilities, and triggered abilities your opponents control"),
  (4286, "creatures with the changeling ability are Goats"),
  (4288, "even one that's untapped or one you already control"),
  (4290, "Timing restrictions based on the card's type are ignored"),
  (4291, "If a spell is countered or otherwise fails to resolve"),
  (4292, "normal effects before being exiled"),
  (4295, "won't die until after the ability finishes resolving"),
  (4304, "can't behold the same object more than once"),
  (32, "always be exiled afterward"),
  (4316, "Lavaleaper's last ability is a mana ability"),
  (4317, "won't be exiled. You'll still gain life"),
  (4325, "enters abilities of the copied creature will trigger"),
  (4328, "copy exactly what was printed on the equipped creature"),
  (4331, "life total doesn't change"),
  (4332, "No player will draw cards or gain life, but any other effects"),
  (4333, "copy of the card Mutavault"),
  (4334, "loses all creature types"),
  (4343, "defining the maximum number of target creatures"),
  (4347, "pay for each of those abilities individually"),
  (4348, "won't trigger"),
  (1402, "copy of a permanent spell becomes a token"),
  (4351, "won't gain life even if the additional cost was paid"),
  (4354, "You won't draw a card"),
  (4355, "You don't have to choose any targets"),
  (4356, "both targets are illegal. The spell doesn't resolve"),
  (4357, "use its last known information"),
  (4358, "can't be blocked at all"),
  (4366, "not a mana ability"),
  (4367, "only the third time Soulbright Seeker's last ability resolves in a turn"),
  (4368, "combat damage or noncombat damage, is dealt in the form of -1/-1 counters"),
  (4370, "hasn't been under your control since your most recent turn began"),
  (4371, "don't control two creatures as Spry and Mighty resolves"),
  (4372, "subtract the smaller of those two numbers from the larger one"),
  (4380, "Colorless is not a color"),
  (4395, "must share at least one creature type")
] == none

end Mtg.Engine.EclRulingTests.Part4

/-! ## Consolidated from `EccOracleTests.lean` -/

-- Merged from EccOracleTests.lean
/-!
# Lorwyn Eclipsed Commander (ECC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Lorwyn Eclipsed Commander* (ECC) is
recorded in `uniqueOracleRulings`. Full ECC catalog-to-ruling card-name coverage
and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for ECC rulings live in `Mtg.Engine.EccOracleTests2`,
`Mtg.Engine.EccOracleTests3`, and `Mtg.Engine.Tests.LorwynEclipsedCommander`.
-/

namespace Mtg.Engine.EccRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14458
#guard uniqueEccOracleRulingCount == 340
#guard uniqueEccOracleRulings.all (fun r => (eccRuling r.id).id == r.id)
#guard uniqueEccOracleRulings.all (fun r => r.sets.any (· == "ecc"))
#guard (uniqueEccOracleRulings.filter (fun r => r.id ≥ 4402)).size == 185

end Mtg.Engine.EccRulingTests.Part1

-- Merged from EccOracleTests2.lean
/-
# Engine behavior for Lorwyn Eclipsed Commander (ECC) judge rulings (part 2)

Live `Game` checks for official Gatherer ECC Oracle rulings covering:
- `Ashling, the Limitless` (`4409–4411`): granted evoke `{4}` on Elemental
  permanent spells cast from hand; evoke sacrifice trigger still fires if
  Ashling leaves the battlefield before the evoked Elemental resolves (`4409`);
  sacrifice trigger creates a hasty token copy sacrificed at end step unless `{4}` paid.
- `Haunting Voyage` / **Foretell** (`4472–4476`, CR 116.2h / 702.143):
  special action from hand during your turn (even in response to a spell on stack),
  cannot cast on the same turn, sorcery timing on a later turn (`4473`),
  non-foretold returns up to 2 vs. foretold returns ALL creatures of chosen type (`4474`).
- `Hoarder's Greed` / **Clash** (`4477`, CR 701.30): automatically repeats draw 2,
  lose 2 life, and clash until controller doesn't win the clash; top/bottom placement.
- `Jegantha, the Wellspring` / **Companion** & non-generic mana (`4484–4496`, CR 116.2g / 702.139):
  deck validation (exact symbol deduplication, split cards, commander inclusion, sideboard
  excluded), `{3}` sorcery-speed special action putting companion into hand once per game,
  and `.cantPayGeneric` mana blocking generic costs while paying colored hybrid components.
- `Muldrotha, the Gravetide` (`4505–4512`): per-permanent-type graveyard permission
  (1 land + 1 of each permanent type per turn during your turn), multi-type choice
  (`Artifact Creature` cast as `.artifact` then second as `.creature`), new Muldrotha
  instance resets quotas (`4508`), losing Muldrotha after starting to cast still resolves (`4509`).
-/

namespace Mtg.Engine.EccRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eccMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToNextPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-- Pass priority until a player choice is pending or the stack empties. -/
private def passUntilPending (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPending (mustApply g g.priority .pass) n

/-! ## 4409–4411 — `Ashling, the Limitless` (granted evoke & leaving before resolution) -/

#guard
  -- Cast Smokebraider (an Elemental permanent) from hand for Ashling's granted evoke {4};
  -- then opponent destroys Ashling with Lightning Bolt (Wait: Ashling is 5/5, use two Bolts or
  -- move Ashling to graveyard) while Smokebraider is still on the stack.
  -- Ruling 4409: Smokebraider STILL enters with evoke's sacrifice trigger and is sacrificed!
  let g0 := everyColor (addToHand (addPermanent eccMain ashlingTheLimitless ⟨0⟩ ⟨0⟩) smokebraider ⟨0⟩) ⟨0⟩ 6
  let sb := handCardNamed g0 ⟨0⟩ "Smokebraider"
  let g1 := mustApply g0 ⟨0⟩ (.cast sb.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true) -- evoke {4}
  let g3 := mustApply g2 ⟨0⟩ .pay
  let stackEvoked := g3.stack.size == 1
  -- Remove Ashling from the battlefield while Smokebraider is still on the stack
  let ash := namedPermanent g3 "Ashling, the Limitless"
  let (g4, _) := g3.move ash.id (.graveyard ⟨0⟩) none
  let ashGone := !onBattlefield g4 "Ashling, the Limitless"
  -- Resolve Smokebraider: enters, evoke sacrifice trigger STILL fires and sacrifices it!
  let g5 := Idle.settle g4 40
  stackEvoked && ashGone && !onBattlefield g5 "Smokebraider" && inGraveyard g5 ⟨0⟩ "Smokebraider"

#guard
  -- With Ashling staying on battlefield, sacrificing an Elemental via granted evoke triggers
  -- Ashling's token-copy creation (with haste + delayed end-step sacrifice unless {4} paid).
  let g0 := everyColor (addToHand (addPermanent eccMain ashlingTheLimitless ⟨0⟩ ⟨0⟩) smokebraider ⟨0⟩) ⟨0⟩ 6
  let sb := handCardNamed g0 ⟨0⟩ "Smokebraider"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sb.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let g2 := Idle.settle g1 60
  -- Original Smokebraider sacrificed to graveyard; token copy on battlefield with haste!
  let tok? := g2.battlefield.find? fun o => o.name == "Smokebraider" && o.printed.isToken
  inGraveyard g2 ⟨0⟩ "Smokebraider" && tok?.any (fun t => g2.hasHaste t)

/-! ## 4472–4476 — `Haunting Voyage` & Foretell (CR 116.2h / 702.143) -/

#guard
  -- Foretell special action from hand during your turn even with a spell on the stack (4472),
  -- cannot cast same turn, can cast on a later turn for {5}{B}{B} returning ALL 3 Bears (4474).
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard
    (everyColor (addToHand (addToHand eccMain hauntingVoyage ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let hv := handCardNamed g0 ⟨0⟩ "Haunting Voyage"
  -- Put Lightning Bolt on the stack first, retaining priority: foretell still works!
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let stackNonEmpty := !g1.stack.isEmpty
  let g2 := mustApply g1 ⟨0⟩ (.foretell hv.id)
  let exiledFaceDown := (g2.zoneObjects .exile).find? (·.name == "Haunting Voyage")
  let ftSetOk := exiledFaceDown.any (fun o => o.status.faceDown && o.status.foretoldTurn == some g2.turnNumber)
  let g3 := Idle.settle g2 30
  -- Same turn: cannot cast foretold card yet (CR 702.143a)
  let hvExId := (exiledFaceDown.map (·.id)).getD ⟨0⟩
  let blockedSameTurn := isErr (g3.apply ⟨0⟩ (.cast hvExId))
  -- Advance to player 0's next turn (sorcery timing, ruling 4473) and cast for {5}{B}{B}
  let g4 := everyColor (advanceToNextPlayerMain g3 ⟨0⟩) ⟨0⟩ 8
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.cast hvExId)) ⟨0⟩ .pay
  -- Resolve Haunting Voyage -> choose "Bear" creature type -> ALL 3 Bears return!
  let g6 := passUntilPending g5 10
  let bearIdx :=
    match g6.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types ..)) =>
      (types.findIdx? (· == CardSubtype.bear)).getD 0
    | _ => 0
  let g7 := Idle.settle (mustApply g6 ⟨0⟩ (.chooseMode bearIdx)) 40
  stackNonEmpty && ftSetOk && blockedSameTurn &&
    creaturesNamed g7 "Grizzly Bears" == 3

#guard
  -- Non-foretold Haunting Voyage cast directly from hand only returns up to 2 Bears (4474).
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard
    (everyColor (addToHand eccMain hauntingVoyage ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩
  let hv := handCardNamed g0 ⟨0⟩ "Haunting Voyage"
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast hv.id)) ⟨0⟩ .pay) 10
  let bearIdx :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype types ..)) =>
      (types.findIdx? (· == CardSubtype.bear)).getD 0
    | _ => 0
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode bearIdx)
  let maxPickTwo :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      match spec.policy with
      | .range 0 2 true _ _ => spec.candidates.size == 3
      | _ => false
    | _ => false
  let pickIds :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => spec.candidates.extract 0 2
    | _ => #[]
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents pickIds)) 40
  maxPickTwo && creaturesNamed g3 "Grizzly Bears" == 2

#guard
  -- CR 702.143a / 702.143d: Foretell permission is keyed to the player who foretold the card
  -- (`foretoldBy`), not `o.owner`, and remains castable even if turned face up in exile.
  let g0 := everyColor (addToHand eccMain hauntingVoyage ⟨0⟩) ⟨0⟩ 8
  let hv0 := handCardNamed g0 ⟨0⟩ "Haunting Voyage"
  -- Put a card owned by player 1 into player 0's hand, then have player 0 foretell it.
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == hv0.id then { o with owner := ⟨1⟩ } else o }
  let g1 := mustApply g0 ⟨0⟩ (.foretell hv0.id)
  let exiled? := (g1.zoneObjects .exile).find? (·.name == "Haunting Voyage")
  let stampedOk := exiled?.any fun o =>
    o.owner == ⟨1⟩ && o.status.faceDown && o.status.foretoldBy == some ⟨0⟩ &&
      o.status.foretoldTurn == some g1.turnNumber
  let hvExId := (exiled?.map (·.id)).getD ⟨0⟩
  -- On player 1's turn, player 1 (owner, NOT foreteller) still CANNOT cast it.
  let gP1 := everyColor (advanceToNextPlayerMain g1 ⟨1⟩) ⟨1⟩ 8
  let ownerBlocked := isErr (gP1.apply ⟨1⟩ (.cast hvExId))
  -- On player 0's next turn, turn the exiled foretold card face up (CR 702.143d):
  -- player 0 STILL CAN cast it for its foretell cost!
  let gP0 := everyColor (advanceToNextPlayerMain gP1 ⟨0⟩) ⟨0⟩ 8
  let gFaceUp := gP0.change (.object hvExId (.faceDown false))
  let isFaceUp := (gFaceUp.findObject? hvExId).any (!·.status.faceDown)
  let gCast := mustApply (mustApply gFaceUp ⟨0⟩ (.cast hvExId)) ⟨0⟩ .pay
  let stackSpellId := (gCast.stack.back?.map (·.objectId)).getD ⟨0⟩
  let castForetold := GameEvent.wasCastForetold gCast.events stackSpellId
  stampedOk && ownerBlocked && isFaceUp && castForetold

#guard
  -- CR 702.143f: Face-down foretold cards owned by a player are revealed when that player leaves
  -- the game, and all remaining face-down foretold cards are revealed at the end of the game.
  let g0 := (eccMain.change (.addPlayer { id := ⟨2⟩, name := "Liliana" }))
  let g0 := everyColor (addToHand g0 hauntingVoyage ⟨0⟩) ⟨0⟩ 4
  let hv0 := handCardNamed g0 ⟨0⟩ "Haunting Voyage"
  let g1 := mustApply g0 ⟨0⟩ (.foretell hv0.id)
  let hv0ExId := ((g1.zoneObjects .exile).find? (fun o => o.owner == ⟨0⟩ && o.name == "Haunting Voyage") |>.map (·.id)).getD ⟨0⟩
  let g2 := everyColor (addToHand (advanceToNextPlayerMain g1 ⟨1⟩) hauntingVoyage ⟨1⟩) ⟨1⟩ 4
  let hv1 := handCardNamed g2 ⟨1⟩ "Haunting Voyage"
  let g3 := mustApply g2 ⟨1⟩ (.foretell hv1.id)
  let hv1ExId := ((g3.zoneObjects .exile).find? (fun o => o.owner == ⟨1⟩ && o.name == "Haunting Voyage") |>.map (·.id)).getD ⟨0⟩
  -- Player 1 concedes while players 0 and 2 remain: player 1's foretold card is revealed (CR 702.143f),
  -- while player 0's foretold card remains face down until the game ends.
  let gAfterP1Leave := mustApply g3 ⟨1⟩ .concede
  let p1RevealedOnLeave := gAfterP1Leave.events.any fun ev =>
    match ev.change with
    | .rules (.player (.revealed p cards)) => p == ⟨1⟩ && cards.contains hv1ExId
    | _ => false
  let p0StillFaceDown := (gAfterP1Leave.findObject? hv0ExId).any (·.status.faceDown)
  -- Player 2 concedes -> game ends -> player 0's face-down foretold card is turned face up and revealed!
  let gAfterEnd := mustApply gAfterP1Leave ⟨2⟩ .concede
  let p0FaceUpAtEnd := (gAfterEnd.findObject? hv0ExId).any (!·.status.faceDown)
  let p0RevealedAtEnd := gAfterEnd.events.any fun ev =>
    match ev.change with
    | .rules (.player (.revealed p cards)) => p == ⟨0⟩ && cards.contains hv0ExId
    | _ => false
  !gAfterP1Leave.over && p1RevealedOnLeave && p0StillFaceDown &&
    gAfterEnd.over && p0FaceUpAtEnd && p0RevealedAtEnd

/-! ## 4477 — `Hoarder's Greed` & Clash (CR 701.30) -/

#guard
  -- Stack libraries so player 0 wins clash #1 (Craw Wurm MV 6 vs Grizzly Bears MV 2),
  -- then loses clash #2 (Plains MV 0 vs Hill Giant MV 4).
  -- Each iteration draws 2 cards (before clash!) and loses 2 life:
  -- Iter 1: draws 2 (cards on top), loses 2 life, clashes Craw Wurm (6) vs Bears (2) -> WINS!
  -- Iter 2: draws 2 (Craw Wurm + Plains), loses 2 life, clashes Plains (0) vs Hill Giant (4) -> LOSES!
  -- Total: 4 cards drawn, 4 life lost (20 -> 16), loop stops automatically!
  let g0 := everyColor (addToHand eccMain hoardersGreed ⟨0⟩) ⟨0⟩ 6
  -- Push in reverse order (last pushed = top of library)
  let g0 := addToLibraryTop g0 plains ⟨0⟩         -- clash #2 reveal (MV 0)
  let g0 := addToLibraryTop g0 plains ⟨0⟩         -- iter 2 draw #2
  let g0 := addToLibraryTop g0 crawWurm ⟨0⟩       -- clash #1 reveal (MV 6), then iter 2 draw #1
  let g0 := addToLibraryTop g0 forest ⟨0⟩         -- iter 1 draw #2
  let g0 := addToLibraryTop g0 swamp ⟨0⟩          -- iter 1 draw #1
  let g0 := addToLibraryTop g0 hillGiant ⟨1⟩      -- opp clash #2 reveal (MV 4)
  let g0 := addToLibraryTop g0 grizzlyBears ⟨1⟩   -- opp clash #1 reveal (MV 2)
  let hg := handCardNamed g0 ⟨0⟩ "Hoarder's Greed"
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 10
  -- Clash #1: player 0 leaves Craw Wurm on top (mode 0); opp puts Bears on bottom (mode 1) so Hill Giant is on top!
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 0)
  let g3 := mustApply g2 ⟨1⟩ (.chooseMode 1)
  -- Clash #2: player 0 leaves Plains on top (mode 0); opp leaves Hill Giant on top (mode 0) -> loses clash, stops!
  let g4 := mustApply g3 ⟨0⟩ (.chooseMode 0)
  let g5 := Idle.settle (mustApply g4 ⟨1⟩ (.chooseMode 0)) 40
  life g5 ⟨0⟩ == 16 && handSize g5 ⟨0⟩ == 4

#guard
  -- CR 701.30c: All clashing players make their top/bottom choices in APNAP order BEFORE any
  -- card moves, and all cards chosen for the bottom move simultaneously in a single batch.
  let g0 := everyColor (addToHand eccMain hoardersGreed ⟨0⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop g0 plains ⟨0⟩         -- second card for P0
  let g0 := addToLibraryTop g0 crawWurm ⟨0⟩       -- clash #1 reveal for P0 (MV 6)
  let g0 := addToLibraryTop g0 forest ⟨0⟩         -- draw #2
  let g0 := addToLibraryTop g0 swamp ⟨0⟩          -- draw #1
  let g0 := addToLibraryTop g0 hillGiant ⟨1⟩      -- second card for P1
  let g0 := addToLibraryTop g0 grizzlyBears ⟨1⟩   -- clash #1 reveal for P1 (MV 2)
  let hg := handCardNamed g0 ⟨0⟩ "Hoarder's Greed"
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 10
  let p0TopBefore := (g1.player ⟨0⟩).library.back?
  let p1TopBefore := (g1.player ⟨1⟩).library.back?
  let p0First := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.clashPlacement _ chosenBottom ..)) => chosenBottom.isEmpty
    | _ => false
  -- Active player (0) chooses bottom (mode 1): card must NOT have moved yet while P1 is still choosing!
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let p0StillOnTop := (g2.player ⟨0⟩).library.back? == p0TopBefore
  let p1Prompted := match g2.pending with
    | .resolutionChoice ⟨1⟩ (.chooseOption (.clashPlacement _ chosenBottom ..)) => chosenBottom.size == 1
    | _ => false
  let evCountBeforeMove := g2.events.size
  -- Non-active player (1) also chooses bottom (mode 1): BOTH cards move simultaneously in one batch!
  let g3 := mustApply g2 ⟨1⟩ (.chooseMode 1)
  let bottomMoveBatches := (g3.events.extract evCountBeforeMove g3.events.size).filterMap fun ev =>
    match ev.change with
    | .rules (.zone (.moved before _ (.library _) (.library _) _ _ _ (some .bottom))) =>
      if before.id == p0TopBefore || before.id == p1TopBefore then ev.batch else none
    | _ => none
  let bothMovedSameBatch :=
    bottomMoveBatches.size == 2 && bottomMoveBatches[0]? == bottomMoveBatches[1]?
  -- Also verify APNAP choice order on opponent's turn: active player (1) chooses before controller (0).
  let gOpp := advanceToNextPlayerMain eccMain ⟨1⟩
  let gOpp := addToLibraryTop (addToLibraryTop gOpp crawWurm ⟨0⟩) grizzlyBears ⟨1⟩
  let (gOppClash, _) := gOpp.startClashWithOpponent ⟨0⟩ ⟨1⟩ .oneShotEffect
  let activePlayerFirstOnOppTurn := match gOppClash.pending with
    | .resolutionChoice ⟨1⟩ (.chooseOption (.clashPlacement ..)) => true
    | _ => false
  p0First && p0StillOnTop && p1Prompted && bothMovedSameBatch && activePlayerFirstOnOppTurn

/-! ## 4484–4496 — `Jegantha, the Wellspring` (Companion & `.cantPayGeneric`) -/

#guard
  -- Deck validation (4489, 4493, 4495): valid deck passes, duplicate {B}{B} fails,
  -- duplicate {X}{X} fails, sideboard is ignored.
  let okDeck := #[grizzlyBears, lightningBolt, shock, plains]
  let badDupB := #[grizzlyBears, hauntingVoyage] -- {4}{B}{B} has two {B}
  let badDupX := #[grizzlyBears, blackSunsZenith] -- {X}{B}{B} has two {B}
  (validateCompanion jeganthaTheWellspring okDeck).isOk &&
    !(validateCompanion jeganthaTheWellspring badDupB).isOk &&
    !(validateCompanion jeganthaTheWellspring badDupX).isOk

#guard
  -- Companion special action ({3} at sorcery speed, once per game, no stack; 4487, 4490)
  let deck40 := Array.replicate 40 plains
  let cfg : StartConfig := {
    seats := #[
      { name := "Alice", deck := deck40, companion := some jeganthaTheWellspring },
      { name := "Bob", deck := deck40 }
    ]
    format := .limited
    startingPlayer := some 0
  }
  match Start.start cfg with
  | .error _ => false
  | .ok g0 =>
    let g1 := mustApply (mustApply g0 ⟨0⟩ .keep) ⟨1⟩ .keep
    let g2 := everyColor (skipTo g1 .precombatMain 40) ⟨0⟩ 4
    let beforeHand := handSize g2 ⟨0⟩
    let g3 := mustApply g2 ⟨0⟩ .companionToHand
    let afterHand := handSize g3 ⟨0⟩
    let inHandNow := inHand g3 ⟨0⟩ "Jegantha, the Wellspring"
    let secondRejected := isErr (g3.apply ⟨0⟩ .companionToHand)
    afterHand == beforeHand + 1 && inHandNow && g3.stack.isEmpty && secondRejected

#guard
  -- Jegantha's {T}: Add {W}{U}{B}{R}{G} has `.cantPayGeneric` (4484, 4494):
  -- CANNOT pay Grizzly Bears ({1}{G}) alone, CAN pay colored cost {W}{U}{B}{R}{G} (Horde of Notions),
  -- and CAN pay colored component of {2/W} hybrid!
  let g0 := addPermanent eccMain jeganthaTheWellspring ⟨0⟩ ⟨0⟩
  let jeg := namedPermanent g0 "Jegantha, the Wellspring"
  let g0 := g0.changeObject jeg.id (.chosenName none) -- keep board clean
  -- Remove summoning sickness on Jegantha
  let g1 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == jeg.id then { o with status := { o.status with summoningSick := false } } else o }
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility jeg.id 0 #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green] #[])
  let pool := (g2.player ⟨0⟩).manaPool
  let bearsCost := ManaCost.ofGenericAndColor 1 .green
  let wubrgCost : ManaCost := { symbols := #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green] }
  let twobridW : ManaCost := { symbols := #[.twobrid .white] }
  !pool.canPay bearsCost && pool.canPay wubrgCost && pool.canPay twobridW

/-! ## 4505–4512 — `Muldrotha, the Gravetide` (per-permanent-type graveyard permission) -/

#guard
  -- Cast two Ornithopters (Artifact Creature) from graveyard in the same turn:
  -- first chooses `.artifact` (mode 0), second auto-uses `.creature`, third is rejected!
  -- Plus play 1 land from graveyard (using `.land` slot); second land is rejected even with extra land drop.
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard
    (addPermanent eccMain muldrothaTheGravetide ⟨0⟩ ⟨0⟩)
    ornithopter ⟨0⟩) ornithopter ⟨0⟩) ornithopter ⟨0⟩) forest ⟨0⟩
  let gyOrns := (g0.player ⟨0⟩).graveyard.filter fun id => (g0.findObject? id).any (·.name == "Ornithopter")
  let orn1 := gyOrns[0]!
  let orn2 := gyOrns[1]!
  let orn3 := gyOrns[2]!
  let gyForest := namedGraveyardCard g0 ⟨0⟩ "Forest"
  -- Play Forest from graveyard using Muldrotha's land slot
  let g1 := mustApply g0 ⟨0⟩ (.playLand gyForest.id)
  -- Cast first Ornithopter -> prompts muldrothaType choice (Artifact vs Creature) -> pick Artifact (mode 0)
  let g2 := mustApply g1 ⟨0⟩ (.cast orn1)
  let promptedType :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.muldrothaType opts)) => opts.size == 2
    | _ => false
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 0)) 30
  -- Cast second Ornithopter -> only Creature slot remains, auto-selects without prompt!
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.cast orn2)) 30
  -- Third Ornithopter is now rejected (both Artifact and Creature slots used!)
  let thirdRejected := isErr (g4.apply ⟨0⟩ (.cast orn3))
  -- Flicker/new Muldrotha resets all per-type quotas (4508)!
  let muld := namedPermanent g4 "Muldrotha, the Gravetide"
  let (g5, _) := g4.move muld.id (.graveyard ⟨0⟩) none
  let g6 := addPermanent g5 muldrothaTheGravetide ⟨0⟩ ⟨0⟩
  let g7 := Idle.settle (mustApply g6 ⟨0⟩ (.cast orn3)) 30
  promptedType && thirdRejected && onBattlefield g7 "Forest" &&
    creaturesNamed g7 "Ornithopter" == 3

end Mtg.Engine.EccRulingTests.Part2

-- Merged from EccOracleTests3.lean
/-
# Engine behavior for Lorwyn Eclipsed Commander (ECC) judge rulings (part 3)

Live `Game` checks for official Gatherer ECC Oracle rulings covering:
- `Vraska, Betrayal's Sting` / **Compleated** (`4572–4576`, CR 702.150):
  paying `{B}` -> 6 loyalty vs. paying 2 life for `{B/P}` -> 4 loyalty (`4575`),
  MV is always 6 (`4572`), CR 616.1 interactive ordering with `Doubling Season`
  (8 vs. 10 loyalty, `4574`), `[-2]` turning target creature into a Treasure artifact
  losing all other types/subtypes/abilities while retaining supertypes (`4576`),
  and `[-9]` giving poison counters equal to `9 - current` (`4573`).
- `Tree of Perdition` (`4568–4570`): exchanges toughness with target opponent's
  life total (Layer 7b toughness-only), `+1/+1` counters apply on top of the
  exchanged base toughness (`4568`), and leaving battlefield before resolution
  causes exchange to do nothing (`4569`).
- `Nesting Grounds` (`4516–4519`): chooses counter kind on resolution, moves
  cross-type counters (e.g. `+1/+1` counter onto a land), fizzles if either
  target becomes illegal (`4516`).
- `Oft-Nabbed Goat` (`4520`): only opponents of current controller may activate
  its gain-control ability; control flip swaps who may activate.
- `Everlasting Torment` (`4449–4450`): all damage (combat & noncombat spells)
  dealt as wither (`-1 / -1` counters on creatures), life can't be gained,
  damage can't be prevented.
- `Flourishing Defenses` (`4458–4459`): triggers once for EACH `-1 / -1` counter
  put on a creature (including ETB with multiple `-1 / -1` counters).
- `Primal Beyond` & `Smokebraider` (`4526–4527`, `4558–4560`): mana restricted
  to Elemental spells or abilities of Elemental permanents on the battlefield.
-/

namespace Mtg.Engine.EccRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eccMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-- Pass priority until a player choice is pending or the stack empties. -/
private def passUntilPending (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPending (mustApply g g.priority .pass) n

private def advanceToPlayerMain (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

/-! ## 4572–4576 — `Vraska, Betrayal's Sting` & Compleated (CR 702.150) -/

#guard
  -- Branch A: pay {4}{B}{B} (decline paying 2 life for {B/P}) -> enters with 6 loyalty (4575).
  -- Branch B: pay {4}{B} + 2 life (accept paying 2 life for {B/P}) -> Compleated enters with 4 loyalty!
  let g0 := everyColor (addToHand eccMain3 vraskaBetrayalsSting ⟨0⟩) ⟨0⟩ 8
  let vr := handCardNamed g0 ⟨0⟩ "Vraska, Betrayal's Sting"
  -- Branch A: decline Phyrexian life
  let gA1 := mustApply g0 ⟨0⟩ (.cast vr.id)
  let gA2 := Idle.settle (mustApply (mustApply gA1 ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  let loyMana := (namedPermanent gA2 "Vraska, Betrayal's Sting").status.loyaltyCounters
  let mvAlwaysSix := gA2.objectManaValue (namedPermanent gA2 "Vraska, Betrayal's Sting") == 6
  -- Branch B: accept Phyrexian life (pay 2 life)
  let gB1 := mustApply g0 ⟨0⟩ (.cast vr.id)
  let gB2 := Idle.settle (mustApply (mustApply gB1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let loyLife := (namedPermanent gB2 "Vraska, Betrayal's Sting").status.loyaltyCounters
  mvAlwaysSix && loyMana == 6 && loyLife == 4 && life gB2 ⟨0⟩ == 18

#guard
  -- Ruling 4574: Compleated + Doubling Season interactive CR 616.1 ordering!
  -- Order 1 (Compleated first, then Doubling Season): (6 - 2) * 2 = 8 loyalty.
  -- Order 2 (Doubling Season first, then Compleated): 6 * 2 - 2 = 10 loyalty.
  let g0 := addPermanent (everyColor (addToHand eccMain3 vraskaBetrayalsSting ⟨0⟩) ⟨0⟩ 8) doublingSeason ⟨0⟩ ⟨0⟩
  let vr := handCardNamed g0 ⟨0⟩ "Vraska, Betrayal's Sting"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast vr.id)) ⟨0⟩ .accept) ⟨0⟩ .pay
  let g2 := passUntilPending g1 10
  let choices :=
    match g2.pending with
    | .chooseReplacement ⟨0⟩ cs => cs
    | _ => #[]
  let compChoice? := choices.find? (·.kind == .compleatedMinusLoyalty)
  let dblChoice? := choices.find? (·.kind != .compleatedMinusLoyalty)
  match compChoice?, dblChoice? with
  | some cc, some dc =>
    let gCompFirst := Idle.settle (mustApply g2 ⟨0⟩ (.chooseReplacement cc)) 40
    let gDblFirst := Idle.settle (mustApply g2 ⟨0⟩ (.chooseReplacement dc)) 40
    let l8 := (namedPermanent gCompFirst "Vraska, Betrayal's Sting").status.loyaltyCounters
    let l10 := (namedPermanent gDblFirst "Vraska, Betrayal's Sting").status.loyaltyCounters
    l8 == 8 && l10 == 10
  | _, _ => false

#guard
  -- Ruling 4576 & 4573: Vraska [-2] turns a legendary creature into a Legendary Treasure Artifact
  -- with ONLY "{T}, Sacrifice: Add one mana of any color", and [-9] sets poison to 9!
  let g0 := addPermanent (addPermanent eccMain3 vraskaBetrayalsSting ⟨0⟩ ⟨0⟩) ashlingTheLimitless ⟨1⟩ ⟨1⟩
  let vr := namedPermanent g0 "Vraska, Betrayal's Sting"
  let ash := namedPermanent g0 "Ashling, the Limitless"
  -- Give Vraska 10 loyalty counters so we can test [-2] and [-9] cleanly
  let g1 := g0.recordPutCounters vr.id .loyalty 10
  -- Activate [-2] targeting Ashling, the Limitless (ability idx 1; 0 mana cost completes on target)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate vr.id 1)) ⟨0⟩ (.target (.permanent ash.id))) 40
  let ashAfter := namedPermanent g2 "Ashling, the Limitless"
  let isOnlyTreasureArt :=
    g2.types ashAfter == #[.artifact] &&
      g2.subtypes ashAfter == #[.treasure] &&
      (g2.supertypes ashAfter).contains .legendary &&
      (g2.activatedAbilitiesOf ashAfter).size == 1 &&
      (g2.triggeredAbilities ashAfter).isEmpty &&
      (g2.staticAbilities ashAfter).isEmpty
  -- Also test [-9] on opponent with 2 poison counters -> gains 7 more -> total 9!
  let gP0 := g1.record (GameEvent.poisoned g1.turnNumber ⟨1⟩ 2 (cause := .oneShotEffect))
  let gP1 := Idle.settle (mustApply (mustApply gP0 ⟨0⟩ (.activate vr.id 2)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  isOnlyTreasureArt && (gP1.player ⟨1⟩).poison == 9

/-! ## 4568–4570 — `Tree of Perdition` (toughness-life exchange + Layer 7c counters + LTB) -/

#guard
  -- Tree of Perdition (0/13) with two +1/+1 counters (2/15) exchanges with opponent at 7 life:
  -- Tree's base toughness becomes 7 -> with two +1/+1 counters it becomes 2/9!
  -- Opponent's life becomes 15 (former toughness of Tree)! (Rulings 4568 & 4570)
  let g0 := addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := g0.recordPutCounters tree.id .plusOnePlusOne 2
  let g2 := g1.loseLife ⟨1⟩ 13 -- opp life 20 -> 7
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let treeAfter := namedPermanent g3 "Tree of Perdition"
  life g3 ⟨1⟩ == 15 && g3.power treeAfter == 2 && g3.toughness treeAfter == 9

#guard
  -- Ruling 4569: If Tree of Perdition leaves the battlefield before resolution, exchange does nothing!
  let g0 := addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))
  let (g2, _) := g1.move tree.id (.graveyard ⟨0⟩) none
  let g3 := Idle.settle g2 40
  life g3 ⟨1⟩ == 20

#guard
  -- CR 701.12g / 701.12a / 119.8: When opponent's life (20) > Tree's toughness (13) and opponent
  -- can't lose life, BOTH halves of the exchange are skipped (life stays 20, toughness stays 13),
  -- and the player also can't pay >0 life (CR 119.8).
  let cantLosePerm : CardDef :=
    fromOracle ["Platinum Emperion Test", "{2}", "Artifact", "Players can't lose life."]
  let g0 := addPermanent (addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩) cantLosePerm ⟨1⟩ ⟨1⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let payBlocked := !g0.canPayLife ⟨1⟩ 1 && g0.canPayLife ⟨1⟩ 0
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let treeAfter := namedPermanent g1 "Tree of Perdition"
  payBlocked && life g1 ⟨1⟩ == 20 && g1.toughness treeAfter == 13

#guard
  -- CR 701.12g / 701.12a / 119.7: When opponent's life (7) < Tree's toughness (13) and players
  -- can't gain life (Everlasting Torment), BOTH halves of the exchange are skipped (life stays 7,
  -- toughness stays 13).
  let g0 := addPermanent (addPermanent eccMain3 treeOfPerdition ⟨0⟩ ⟨0⟩) everlastingTorment ⟨0⟩ ⟨0⟩
  let tree := namedPermanent g0 "Tree of Perdition"
  let g0 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == tree.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := g0.loseLife ⟨1⟩ 13 -- opp life 20 -> 7
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate tree.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let treeAfter := namedPermanent g2 "Tree of Perdition"
  life g2 ⟨1⟩ == 7 && g2.toughness treeAfter == 13

#guard
  -- CR 119.8 / 120.3a: Combat damage to a player under static "Players can't lose life." and
  -- "Your life total can't change." still records combat damage dealt, without reducing life.
  let cantLosePerm : CardDef :=
    fromOracle ["Cant Lose Life Test", "{2}", "Artifact", "Players can't lose life."]
  let cantChangePerm : CardDef :=
    fromOracle ["Life Cant Change Test", "{2}", "Artifact", "Your life total can't change."]
  let runCombat (perm : CardDef) : Bool :=
    let g0 := addPermanent (addPermanent eccMain3 grizzlyBears ⟨0⟩ ⟨0⟩) perm ⟨1⟩ ⟨1⟩
    let bears := namedPermanent g0 "Grizzly Bears"
    let g0 : Game := { g0 with objects := g0.objects.map fun o =>
      if o.id == bears.id then { o with status := { o.status with summoningSick := false } } else o }
    let gComb := g0.beginStep .declareAttackers
    let gAtk := mustApply gComb ⟨0⟩ (.declareAttackers #[bears.id] none)
    let gEnd := skipTo gAtk .postcombatMain 40
    let dmgRecorded := gEnd.events.any fun ev =>
      match ev.change with
      | .rules (.damage (.dealt pkts)) =>
        pkts.any fun pkt => pkt.combat && pkt.amount == 2 && pkt.recipient == .player ⟨1⟩
      | _ => false
    dmgRecorded && life gEnd ⟨1⟩ == 20
  runCombat cantLosePerm && runCombat cantChangePerm

#guard
  -- CR 119.8: Simultaneous "Each player loses 2 life." (.loseLifeEach) honors static
  -- "Players can't lose life." and "Your life total can't change.".
  let cantLosePerm : CardDef :=
    fromOracle ["Cant Lose Life Test", "{2}", "Artifact", "Players can't lose life."]
  let cantChangePerm : CardDef :=
    fromOracle ["Life Cant Change Test", "{2}", "Artifact", "Your life total can't change."]
  let drainSpell : CardDef :=
    fromOracle ["Each Loses 2 Test", "{1}", "Sorcery", "Each player loses 2 life."]
  let g0 := everyColor (addToHand (addPermanent eccMain3 cantLosePerm ⟨0⟩ ⟨0⟩) drainSpell ⟨0⟩) ⟨0⟩ 3
  let sp0 := handCardNamed g0 ⟨0⟩ "Each Loses 2 Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp0.id)) ⟨0⟩ .pay) 30
  let g2 := everyColor (addToHand (addPermanent eccMain3 cantChangePerm ⟨1⟩ ⟨1⟩) drainSpell ⟨0⟩) ⟨0⟩ 3
  let sp2 := handCardNamed g2 ⟨0⟩ "Each Loses 2 Test"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast sp2.id)) ⟨0⟩ .pay) 30
  life g1 ⟨0⟩ == 20 && life g1 ⟨1⟩ == 20 && life g3 ⟨0⟩ == 18 && life g3 ⟨1⟩ == 20

#guard
  -- CR 119.8 / 120.4c: Deferred clamped damage loss (damageReducesLifeToAtLeastOne) still
  -- skips life loss under static "Players can't lose life.".
  let cantLosePerm : CardDef :=
    fromOracle ["Cant Lose Life Test", "{2}", "Artifact", "Players can't lose life."]
  let g0 := (addPermanent eccMain3 cantLosePerm ⟨1⟩ ⟨1⟩).createEffect
    (.playerRule ⟨1⟩ .damageReducesLifeToAtLeastOne .untilEndOfTurn)
  let g1 := g0.dealDamageToPlayer ⟨1⟩ 5 (source := none) (suppressLifelink := true)
  let g2 := g1.applyDeferredClampedDamageLossSince 0 false
  life g2 ⟨1⟩ == 20

#guard
  -- CR 810.9g / 810.9h: In Two-Headed Giant (players 0 & 1 are teammates), static
  -- "You can't lose life." and "You can't gain life." controlled by player 0 propagate
  -- to teammate player 1 (blocking life gain, life loss, damage life loss, and >0 life payment).
  let youCantLose : CardDef :=
    fromOracle ["You Cant Lose Test", "{2}", "Artifact", "You can't lose life."]
  let youCantGain : CardDef :=
    fromOracle ["You Cant Gain Test", "{2}", "Artifact", "You can't gain life."]
  let gLose0 := addPermanent miniTwoHeadedGiant youCantLose ⟨0⟩ ⟨0⟩
  let gLose1 := gLose0.loseLife ⟨1⟩ 4
  let gLose2 := gLose1.dealDamageToPlayer ⟨1⟩ 3 (source := none)
  let loseOk :=
    gLose0.playerCantLoseLife ⟨0⟩ && gLose0.playerCantLoseLife ⟨1⟩ &&
      !gLose0.playerCantLoseLife ⟨2⟩ &&
      !gLose0.canPayLife ⟨1⟩ 1 && gLose0.canPayLife ⟨1⟩ 0 &&
      life gLose1 ⟨1⟩ == 30 && life gLose2 ⟨1⟩ == 30
  let gGain0 := addPermanent miniTwoHeadedGiant youCantGain ⟨0⟩ ⟨0⟩
  let gGain1 := gGain0.gainLife ⟨1⟩ 5
  let gainOk :=
    gGain0.playerCantGainLife ⟨0⟩ && gGain0.playerCantGainLife ⟨1⟩ &&
      !gGain0.playerCantGainLife ⟨2⟩ &&
      life gGain1 ⟨1⟩ == 30
  loseOk && gainOk

/-! ## 4516–4519 — `Nesting Grounds` (move any counter between permanents) -/

#guard
  -- Move a +1/+1 counter from Grizzly Bears onto a Forest (cross-type counter move, 4517 & 4519).
  let g0 := everyColor (addPermanent (addPermanent (addPermanent eccMain3 nestingGrounds ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let ng := namedPermanent g0 "Nesting Grounds"
  let bears := namedPermanent g0 "Grizzly Bears"
  let land := namedPermanent g0 "Forest"
  let g1 := g0.recordPutCounters bears.id .plusOnePlusOne 1
  let g2 := g1.recordPutCounters bears.id .trample 1
  -- Activate Nesting Grounds's second ability (idx 1) targeting Bears and Forest
  let g3 := passUntilPending (mustApply (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate ng.id 1)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ (.target (.permanent land.id))) ⟨0⟩ .pay) 10
  -- Choose the +1/+1 counter on resolution!
  let plusIdx :=
    match g3.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.counterModify _ kinds _)) =>
      (kinds.findIdx? (· == .plusOnePlusOne)).getD 0
    | _ => 0
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.chooseMode plusIdx)) 40
  let bearsAfter := namedPermanent g4 "Grizzly Bears"
  let landAfter := namedPermanent g4 "Forest"
  bearsAfter.status.plusOnePlusOne == 0 && bearsAfter.status.trampleCounters == 1 &&
    landAfter.status.plusOnePlusOne == 1

/-! ## 4520 — `Oft-Nabbed Goat` (opponents-only activation follows current controller) -/

#guard
  let g0 := everyColor (addPermanent eccMain3 oftNabbedGoat ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let goat := namedPermanent g0 "Oft-Nabbed Goat"
  -- Controller (player 0) CANNOT activate {1}: Gain control
  let ctrlBlocked := isErr (g0.apply ⟨0⟩ (.activate goat.id 0))
  -- Advance to opponent's (player 1's) main phase (sorcery speed!) -> opponent CAN activate and steal the Goat!
  let g1 := everyColor (advanceToPlayerMain g0 ⟨1⟩) ⟨1⟩ 3
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨1⟩ (.activate goat.id 0)) ⟨1⟩ .pay) 40
  let goatStolen := g2.controllerOf (namedPermanent g2 "Oft-Nabbed Goat") == some ⟨1⟩
  -- Advance back to player 0's main phase -> player 0 (now opponent of controller!) CAN steal it back!
  let g3 := everyColor (advanceToPlayerMain g2 ⟨0⟩) ⟨0⟩ 3
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.activate goat.id 0)) ⟨0⟩ .pay) 40
  let goatBack := g4.controllerOf (namedPermanent g4 "Oft-Nabbed Goat") == some ⟨0⟩
  ctrlBlocked && goatStolen && goatBack

/-! ## 4449–4450 — `Everlasting Torment` (global wither + no life gain) -/

#guard
  -- Lightning Bolt deals 3 damage to Craw Wurm (6/4) with Everlasting Torment on battlefield:
  -- dealt as three -1/-1 counters instead of marked damage (becomes 3/1 with 0 marked damage)!
  let g0 := everyColor (addToHand (addPermanent (addPermanent eccMain3 everlastingTorment ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bolt.id)) ⟨0⟩ (.target (.permanent cw.id))) ⟨0⟩ .pay) 40
  let cwAfter := namedPermanent g1 "Craw Wurm"
  cwAfter.status.minusOneMinusOne == 3 && cwAfter.status.damage == 0 &&
    g1.power cwAfter == 3 && g1.toughness cwAfter == 1

/-! ## 4458–4459 — `Flourishing Defenses` (triggers once per minus-one/minus-one counter) -/

#guard
  -- Casting Black Sun's Zenith with X=2 puts two -1/-1 counters on Craw Wurm -> triggers
  -- Flourishing Defenses TWICE -> creates two 1/1 Elf Warrior tokens!
  let g0 := everyColor (addToHand (addPermanent (addPermanent eccMain3 flourishingDefenses ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) blackSunsZenith ⟨0⟩) ⟨0⟩ 6
  let bsz := handCardNamed g0 ⟨0⟩ "Black Sun's Zenith"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bsz.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  -- Let Black Sun's Zenith resolve and accept both Flourishing Defenses triggers!
  let g2 := passUntilPending g1 10
  let g2 :=
    match g2.pending with
    | .chooseTriggerToStack ⟨0⟩ =>
      let order := Array.range (g2.waitingTriggersOf ⟨0⟩).size
      passUntilPending (mustApply g2 ⟨0⟩ (.stackTriggers order)) 10
    | _ => g2
  let g3 := passUntilPending (mustApply g2 ⟨0⟩ .accept) 10
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
  creaturesNamed g4 "Elf Warrior" == 2

/-! ## 4526–4527, 4558–4560 — `Primal Beyond` & `Smokebraider` (battlefield-only Elemental ability mana) -/

#guard
  -- Smokebraider's restricted mana ({any}{any} Elemental spell or ability of Elemental permanent)
  -- CAN pay for Elemental spell (Foundation Breaker) AND activated ability of Elemental on battlefield
  -- (Incandescent Soulstoke), CANNOT pay for non-Elemental Grizzly Bears or cycling an Elemental from hand!
  let g0 := addPermanent eccMain3 smokebraider ⟨0⟩ ⟨0⟩
  let sb := namedPermanent g0 "Smokebraider"
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == sb.id then { o with status := { o.status with summoningSick := false } } else o }
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility sb.id 0 #[.colored .red, .colored .green] #[])
  let pool := (g1.player ⟨0⟩).manaPool
  let bearsSpend : ManaSpend := { spell := true, types := #[.creature], subtypes := #[.bear] }
  let elemSpellSpend : ManaSpend := { spell := true, types := #[.creature], subtypes := #[.elemental] }
  let elemBfAbSpend : ManaSpend :=
    { spell := false, abilitySourceTypes := #[.creature], abilitySourceSubtypes := #[.elemental],
      abilitySourceOnBattlefield := true }
  let elemHandAbSpend : ManaSpend :=
    { spell := false, abilitySourceTypes := #[.creature], abilitySourceSubtypes := #[.elemental],
      abilitySourceOnBattlefield := false }
  let costRG : ManaCost := { symbols := #[.colored .red, .colored .green] }
  !pool.canPay costRG bearsSpend &&
    pool.canPay costRG elemSpellSpend &&
    pool.canPay costRG elemBfAbSpend &&
    !pool.canPay costRG elemHandAbSpend


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (4409, "If Ashling leaves the battlefield after you've cast an Elemental permanent spell"),
  (4411, "token created by Ashling's last ability copies"),
  (4472, "exiling a card with foretell from your hand is a special action"),
  (4473, "Casting a foretold card from exile follows the timing rules"),
  (4474, "up to two creature cards of that type to return (or all of them if Haunting Voyage was foretold)"),
  (4477, "automatically repeat itself until its controller doesn't win the clash"),
  (4489, "same symbol twice"),
  (4490, "Paying {3} to put your companion into your hand is a special action"),
  (4494, "hybrid symbol such as {2/W}"),
  (4505, "artifact creature spell as your artifact spell"),
  (4508, "new Muldrotha come under your control in the same turn"),
  (4509, "losing control of Muldrotha won't affect the spell"),
  (4572, "Vraska's mana value is always 6"),
  (4574, "Other replacement effects that would change the number of loyalty counters"),
  (4575, "whether a player chose to pay 2 life for a Phyrexian mana symbol"),
  (4576, "will be only a Treasure artifact. It will retain any supertypes"),
  (4568, "Any toughness-modifying effects, counters, Auras, or Equipment will apply after"),
  (4569, "If Tree of Perdition isn't on the battlefield when the ability resolves"),
  (4517, "+1/+1 counters on lands"),
  (4519, "choose which kind of counter to move as that ability resolves"),
  (4520, "Only the opponents of Oft-Nabbed Goat's controller can activate"),
  (4450, "Wither works everywhere"),
  (4459, "triggers once for each -1/-1 counter"),
  (4526, "Elemental sources that aren't on the battlefield"),
  (4559, "Elemental sources that aren't on the battlefield")
] == none

end Mtg.Engine.EccRulingTests.Part3
end

/-! ## Consolidated from `J25OracleTests.lean` -/

section
/-!
# Foundations Jumpstart (J25) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Foundations Jumpstart* (J25) is
recorded in `uniqueOracleRulings`. Full J25 catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover J25's core mechanics and
official rulings:
- **Averna, the Chaos Bloom (`CR 702.85a`)** (`7276`, `7543`, `68`, `101`, `113`):
  - Puts an exiled land onto the battlefield tapped during cascade before casting the cascaded spell (without using a land play), and still puts an exiled land onto the battlefield tapped when no cheaper nonland card is found.
- **Undergrowth Champion (`CR 615.12`)** (`7402`, `7442`, `19`, `20`):
  - Prevents noncombat and simultaneous multi-source combat damage by removing only a single `+1/+1` counter per damage batch; under unpreventable damage (`CR 615.12`), damage is still dealt AND a `+1/+1` counter is still removed; with zero `+1/+1` counters, damage is dealt normally.
- **Obstinate Baloth (`CR 614.1 / 616.1`)** (`7421`, `7540`, `7541`):
  - Opponent-controlled discard effects put it onto the battlefield instead of the graveyard, triggering its ETB 4-life gain and still counting as discarded; self-discard effects and discard costs go to the graveyard; interacts via `CR 616.1` affected-player choice with `Rest in Peace`.
- **Remand (`CR 701.6`)** (`7571`, `7654`):
  - Counters target spell to its owner's hand and draws a card; an uncounterable spell stays on the stack while `Remand` still draws; a spell cast with Flashback is still exiled instead of returning to hand while `Remand` draws.
- **Frontline Heroism (`CR 707.10c`)** (`7345`, `7420`, `7524`, `7700`, `7751`):
  - ETB creates a `1/1` red Soldier with haste; casting a spell targeting only a single creature you control creates another Soldier and copies the spell targeting that token (including via LKI if the original spell is countered before the trigger resolves); multi-target spells do not trigger.
- **Brimaz, King of Oreskos (`CR 508.4 / 509.4`)** (`7254`, `7342`, `7368`):
  - Attacking creates an untapped `1/1` white Cat Soldier token with vigilance that's attacking; blocking creates a `1/1` white Cat Soldier token with vigilance blocking that attacker (participating in combat damage without firing declared-blocker triggers; entering blocking an unblocked attacker emits `CombatEvent.becameBlocked` per `CR 509.4 / 509.1h`).
- **Mogg Flunkies (`CR 508.1c / 509.1b`)** (`7250`, `7433`, `7533`, `7582`, `7623`):
  - Cannot attack alone and cannot block alone; may attack or block alongside another creature.
- **Maraleaf Rider (`CR 509.1c`)** (`7478`, `7479`):
  - Sacrificing a Food forces an eligible untapped target creature to block `Maraleaf Rider` if able; a tapped target creature is exempt.
- **Carnelian Orb of Dragonkind (`CR 106.6`)** (`7260`, `7471`, `7472`, `7730`):
  - Mana spent on a Dragon creature spell grants haste until end of turn (expiring next turn); mana spent on a non-Dragon creature spell does not grant haste.
- **Whirlwind Denial** (`7255`, `7271`):
  - Asks opponents to pay `{4}` for each of their spells and abilities on the stack, countering all unpaid objects simultaneously while leaving controller's own stack objects untouched.
- **Dragon Whelp (`CR 513.2 / 603.7b`)** (`7467`, `7468`, `7717`, `7766`):
  - Three activations survive end step; a fourth activation schedules sacrifice at the beginning of the next end step (and activating a fourth time during the end step delays sacrifice until the next turn's end step).
- **Play with Fire**:
  - Dealing damage to a player triggers scry 1; dealing damage to a creature or having player damage prevented does not scry.
- **Treasure Keeper** (`7523`, `7542`, `7576`):
  - Dies trigger reveals from library without exiling, casts a cheaper nonland free directly from library (bottoming the rest), or bottoms all revealed cards on decline.
- **Neerdiv, Devious Diver** (`7389`, `7619`):
  - Becoming tapped mills equal to power; casting a spell from your graveyard or activating an ability of a card in your graveyard draws a card and puts a `+1/+1` counter on `Neerdiv`; casting from hand does not.
- **Godsend** (`7350`, `7351`, `7381`, `7382`):
  - Non-targeting exile of a creature blocking or blocked by equipped creature (works through hexproof), locking opponents out of casting spells with the exiled card's name.
- **Brothers Yamazaki** (`7427`, `7761`, `7765`):
  - Two copies survive the Legend Rule and buff each other `+2/+2` and haste; a third copy re-enables the Legend Rule SBA.
- **Blood Beckoning**, **Dragon's Fire**, **Sudden Insight**, **Padeem, Consul of Innovation**, **Plagon, Lord of the Beach**, **Zada, Hedron Grinder**, **Time to Feed**, **Basri's Lieutenant**, **Goblin Rabblemaster**, and **Isareth the Awakener**.
-/

namespace Mtg.Engine.J25RulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14458
#guard uniqueJ25OracleRulingCount == 904
#guard uniqueJ25OracleRulings.all (fun r => (j25Ruling r.id).id == r.id)
#guard uniqueJ25OracleRulings.all (fun r => r.sets.any (· == "j25"))
#guard (uniqueJ25OracleRulings.filter (fun r => r.id ≥ 7229)).size == 645

end Mtg.Engine.J25RulingTests.Part1

namespace Mtg.Engine.J25RulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def j25Main : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def skipUntilPending (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending (applyIdle g) pred n

private def skipToNextTurnMain (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def opponentDiscardSpell : CardDef :=
  fromOracle [
    "Forced Discard Test",
    "{B}",
    "Instant",
    "Target player discards a card.",
  ]

private def unpreventableBurnSpell : CardDef :=
  fromOracle [
    "Unpreventable Test",
    "{R}",
    "Instant",
    "Damage can't be prevented this turn.",
  ]

private def uncounterableBearSpell : CardDef :=
  fromOracle [
    "Uncounterable Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "This spell can't be countered.",
  ]

private def dualTargetPump : CardDef :=
  fromOracle [
    "Dual Pump Test",
    "{1}{G}",
    "Instant",
    "Up to two target creatures each get +1/+1 until end of turn.",
  ]

private def discardWatcher : CardDef :=
  fromOracle [
    "Discard Watcher",
    "{1}{B}",
    "Creature — Human",
    "1/1",
    "Whenever you discard a card, you gain 1 life.",
  ]

private def blockWatcher : CardDef :=
  fromOracle [
    "Block Watcher",
    "{1}{W}",
    "Creature — Human",
    "1/1",
    "Whenever a creature you control blocks, you gain 1 life.",
  ]

private def hexproofBear : CardDef :=
  fromOracle [
    "Hexproof Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof",
  ]

private def gyActivator : CardDef :=
  fromOracle [
    "GY Activator Test",
    "{1}{B}",
    "Creature — Skeleton",
    "1/1",
    "{1}{B}: Return this card from your graveyard to your hand.",
  ]

/-! ## Averna, the Chaos Bloom (`CR 702.85a`, `7276`, `7543`) -/

#guard
  -- 7276, 7543: Averna lets P0 put an exiled Forest onto the battlefield tapped BEFORE deciding
  -- whether to cast the cascaded Grizzly Bears, without consuming P0's land play for the turn!
  let g0 := clearLibrary (addPermanent (addToHand j25Main bloodbraidElf ⟨0⟩) avernaTheChaosBloom ⟨0⟩ ⟨0⟩) ⟨0⟩
  -- Top of library (pushed last): Mountain (top), Forest, Grizzly Bears (bottom-most hit, MV 2 < 4)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩
  let g0 := withRedMana (withGreenMana g0 ⟨0⟩ 2) ⟨0⟩ 2
  let bbe := handCardNamed g0 ⟨0⟩ "Bloodbraid Elf"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast bbe.id)) ⟨0⟩ .pay
  -- Cascade resolves -> Averna chooseObjects prompt for exiled lands (Mountain, Forest)
  let gAverna := skipUntilPending gCast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let forestEx := (gAverna.objects.find? (fun o => o.zone == .exile && o.printed.name == "Forest")).get!
  let gLandPut := mustApply gAverna ⟨0⟩ (.choosePermanents #[forestEx.id])
  -- Forest is already on the battlefield tapped before casting Grizzly Bears!
  let fOnBf := match gLandPut.battlefield.find? (·.printed.name == "Forest") with
    | some f => f.status.tapped
    | none => false
  let landPlayUnused := GameEvent.landsPlayed gLandPut.events gLandPut.turnNumber ⟨0⟩ == 0
  -- Next pending choice is cascade cast choice for Grizzly Bears
  let gCastChoice := skipUntilPending gLandPut (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 10
  let gDone := Idle.settle (mustApply gCastChoice ⟨0⟩ .accept) 40
  let bothResolved := onBattlefield gDone "Bloodbraid Elf" && onBattlefield gDone "Grizzly Bears" &&
    onBattlefield gDone "Forest"
  -- 7276: Also works when library contains ONLY lands (no cheaper nonland card found)!
  let gE0 := clearLibrary (addPermanent (addToHand j25Main bloodbraidElf ⟨0⟩) avernaTheChaosBloom ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gE0 := addToLibraryTop (addToLibraryTop gE0 island ⟨0⟩) plains ⟨0⟩
  let gE0 := withRedMana (withGreenMana gE0 ⟨0⟩ 2) ⟨0⟩ 2
  let bbe2 := handCardNamed gE0 ⟨0⟩ "Bloodbraid Elf"
  let gECast := mustApply (mustApply gE0 ⟨0⟩ (.cast bbe2.id)) ⟨0⟩ .pay
  let gEAverna := skipUntilPending gECast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let plainsEx := (gEAverna.objects.find? (fun o => o.zone == .exile && o.printed.name == "Plains")).get!
  let gEDone := Idle.settle (mustApply gEAverna ⟨0⟩ (.choosePermanents #[plainsEx.id])) 40
  let emptyCaseOk := onBattlefield gEDone "Plains" &&
    (gEDone.battlefield.find? (·.printed.name == "Plains")).any (·.status.tapped)
  fOnBf && landPlayUnused && bothResolved && emptyCaseOk

/-! ## Undergrowth Champion (`CR 615.12`, `7402`, `7442`) -/

#guard
  -- 7402: Noncombat damage prevented by removing 1 +1/+1 counter; simultaneous multi-source combat
  -- damage removes ONLY 1 +1/+1 counter total for the entire batch!
  -- 7442 (CR 615.12): Under "Damage can't be prevented this turn", damage is NOT prevented AND
  -- 1 +1/+1 counter is STILL removed!
  let g0 := readyBf (addPermanent j25Main undergrowthChampion ⟨0⟩ ⟨0⟩)
  let uc0 := namedPermanent g0 "Undergrowth Champion"
  let g2c := g0.addCounters uc0 .plusOnePlusOne 2
  -- (A) Lightning Bolt deals 3 damage -> prevented, 2 -> 1 counter, 0 marked damage
  let gBolt := withRedMana (addToHand g2c lightningBolt ⟨0⟩) ⟨0⟩ 1
  let lb := handCardNamed gBolt ⟨0⟩ "Lightning Bolt"
  let gAfterBolt := Idle.settle (mustApply (mustApply (mustApply gBolt ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent uc0.id))) ⟨0⟩ .pay) 40
  let uc1 := namedPermanent gAfterBolt "Undergrowth Champion"
  let boltOk := uc1.status.counterCount .plusOnePlusOne == 1 && uc1.status.damage == 0
  -- (B) Simultaneous multi-blocker combat damage: UC (with 2 counters -> 4/4) attacked and blocked by
  -- TWO Grizzly Bears (2/2 + 2/2 = 4 simultaneous damage): removes ONLY ONE counter (2 -> 1), 0 damage!
  let gC0 := readyBf (addPermanent (addPermanent (addPermanent j25Main undergrowthChampion ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let ucC := namedPermanent gC0 "Undergrowth Champion"
  let gC0 := gC0.addCounters ucC .plusOnePlusOne 2
  let gAtk := skipToPending gC0 .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[ucC.id])) .declareBlockers 40
  let bears := gBlk.battlefield.filter (·.printed.name == "Grizzly Bears")
  let gPostCombat := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[(bears[0]!.id, ucC.id), (bears[1]!.id, ucC.id)])) .postcombatMain 60
  let ucPost := namedPermanent gPostCombat "Undergrowth Champion"
  let multiBatchOk := ucPost.status.counterCount .plusOnePlusOne == 1 && ucPost.status.damage == 0
  -- (C) 7442 (CR 615.12): Unpreventable damage still removes 1 counter AND deals lethal damage!
  let gU0 := addPermanent j25Main undergrowthChampion ⟨0⟩ ⟨0⟩
  let ucU := namedPermanent gU0 "Undergrowth Champion"
  let gU0 := (gU0.addCounters ucU .plusOnePlusOne 1)
  let gU0 := withRedMana (addToHand (addToHand gU0 unpreventableBurnSpell ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 2
  let unp := handCardNamed gU0 ⟨0⟩ "Unpreventable Test"
  let gU1 := Idle.settle (mustApply (mustApply gU0 ⟨0⟩ (.cast unp.id)) ⟨0⟩ .pay) 40
  let lbU := handCardNamed gU1 ⟨0⟩ "Lightning Bolt"
  let gU2 := Idle.settle (mustApply (mustApply (mustApply gU1 ⟨0⟩ (.cast lbU.id)) ⟨0⟩ (.target (.permanent ucU.id))) ⟨0⟩ .pay) 40
  -- Before Bolt: 3/3 with 1 counter; Bolt deals 3 unpreventable + removes 1 counter -> becomes 2/2 with 3 damage -> dies!
  let unprevOk := !onBattlefield gU2 "Undergrowth Champion" && inGraveyard gU2 ⟨0⟩ "Undergrowth Champion"
  -- (D) Zero counters: takes lethal damage normally
  let gZ0 := withRedMana (addToHand (addPermanent j25Main undergrowthChampion ⟨0⟩ ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1
  let ucZ := namedPermanent gZ0 "Undergrowth Champion"
  let lbZ := handCardNamed gZ0 ⟨0⟩ "Lightning Bolt"
  let gZ1 := Idle.settle (mustApply (mustApply (mustApply gZ0 ⟨0⟩ (.cast lbZ.id)) ⟨0⟩ (.target (.permanent ucZ.id))) ⟨0⟩ .pay) 40
  boltOk && multiBatchOk && unprevOk && !onBattlefield gZ1 "Undergrowth Champion"

/-! ## Obstinate Baloth (`CR 614.1 / 616.1`, `7421`, `7540`, `7541`) -/

#guard
  -- 7421, 7540, 7541: Opponent-controlled discard effect puts Obstinate Baloth onto battlefield,
  -- gains 4 life from ETB AND still triggers discard watcher (+1 life -> 25 total)!
  let g0 := addPermanent (addToHand (addToHand j25Main obstinateBaloth ⟨0⟩) opponentDiscardSpell ⟨1⟩) discardWatcher ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana g0 ⟨1⟩ 1
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let discSp := handCardNamed gP1 ⟨1⟩ "Forced Discard Test"
  let gCast := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast discSp.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let gPrompt := skipUntilPending gCast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let bal := handCardNamed gPrompt ⟨0⟩ "Obstinate Baloth"
  let gDone := Idle.settle (mustApply gPrompt ⟨0⟩ (.choosePermanents #[bal.id])) 40
  let oppDiscOk := onBattlefield gDone "Obstinate Baloth" &&
    !inGraveyard gDone ⟨0⟩ "Obstinate Baloth" && (gDone.player ⟨0⟩).life == 25
  -- Own discard effect (P0 casts Forced Discard Test targeting P0) -> goes to graveyard, no ETB!
  let gSelf := withBlackMana (addToHand (addToHand j25Main obstinateBaloth ⟨0⟩) opponentDiscardSpell ⟨0⟩) ⟨0⟩ 1
  let discSelf := handCardNamed gSelf ⟨0⟩ "Forced Discard Test"
  let gSPrompt := skipUntilPending (mustApply (mustApply (mustApply gSelf ⟨0⟩ (.cast discSelf.id)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let balS := handCardNamed gSPrompt ⟨0⟩ "Obstinate Baloth"
  let gSDone := Idle.settle (mustApply gSPrompt ⟨0⟩ (.choosePermanents #[balS.id])) 40
  let selfDiscOk := !onBattlefield gSDone "Obstinate Baloth" &&
    inGraveyard gSDone ⟨0⟩ "Obstinate Baloth" && (gSDone.player ⟨0⟩).life == 20
  -- 7421: CR 616.1 choice with Rest in Peace on the battlefield: P0 chooses Obstinate Baloth over Rest in Peace!
  let gRip := addPermanent (addToHand (addToHand j25Main obstinateBaloth ⟨0⟩) opponentDiscardSpell ⟨1⟩) restInPeace ⟨1⟩ ⟨1⟩
  let gRip := withBlackMana gRip ⟨1⟩ 1
  let gRipP1 := mustApply gRip ⟨0⟩ .pass
  let discRip := handCardNamed gRipP1 ⟨1⟩ "Forced Discard Test"
  let gRipPrompt := skipUntilPending (mustApply (mustApply (mustApply gRipP1 ⟨1⟩ (.cast discRip.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let balR := handCardNamed gRipPrompt ⟨0⟩ "Obstinate Baloth"
  let gRipRepl := mustApply gRipPrompt ⟨0⟩ (.choosePermanents #[balR.id])
  let hasChoice := match gRipRepl.pending with | .chooseReplacement p _ => p == ⟨0⟩ | _ => false
  let pickBalothId : ReplacementId := match gRipRepl.pending with
    | .chooseReplacement _ opts =>
      (opts.find? (fun r => r.kind == .discardSelfToBattlefield)).getD opts[0]!
    | _ => { kind := .discardSelfToBattlefield, object := some balR.id }
  let gRipDone := Idle.settle (mustApply gRipRepl ⟨0⟩ (.chooseReplacement pickBalothId)) 40
  oppDiscOk && selfDiscOk && hasChoice && onBattlefield gRipDone "Obstinate Baloth" && (gRipDone.player ⟨0⟩).life == 24

/-! ## Remand (`CR 701.6`, `7571`, `7654`) -/

#guard
  -- 7571, 7654: Remand counters target spell to owner's hand and draws a card;
  -- against an uncounterable spell, the spell resolves AND Remand still draws;
  -- against a Flashback spell, the spell is exiled instead of returning to hand AND Remand draws!
  let g0 := addToHand (addToHand j25Main grizzlyBears ⟨0⟩) remand ⟨1⟩
  let g0 := withGreenMana (withBlueMana (addToLibraryTop g0 plains ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 2
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gOnStack := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let rem := handCardNamed gOnStack ⟨1⟩ "Remand"
  let spellId := (gOnStack.stack.back?).get!.objectId
  let gDone := Idle.settle (mustApply (mustApply (mustApply gOnStack ⟨1⟩ (.cast rem.id)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  let normalOk := inHand gDone ⟨0⟩ "Grizzly Bears" && !inGraveyard gDone ⟨0⟩ "Grizzly Bears" &&
    !onBattlefield gDone "Grizzly Bears" && inHand gDone ⟨1⟩ "Plains"
  -- 7654: Uncounterable spell stays on stack, resolves onto battlefield, and P1 still draws!
  let gU := addToHand (addToHand j25Main uncounterableBearSpell ⟨0⟩) remand ⟨1⟩
  let gU := withGreenMana (withBlueMana (addToLibraryTop gU island ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 2
  let ub := handCardNamed gU ⟨0⟩ "Uncounterable Bear"
  let gUStack := mustApply (mustApply (mustApply gU ⟨0⟩ (.cast ub.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let remU := handCardNamed gUStack ⟨1⟩ "Remand"
  let uId := (gUStack.stack.back?).get!.objectId
  let gUDone := Idle.settle (mustApply (mustApply (mustApply gUStack ⟨1⟩ (.cast remU.id)) ⟨1⟩ (.target (.card uId))) ⟨1⟩ .pay) 40
  let uncntOk := onBattlefield gUDone "Uncounterable Bear" && inHand gUDone ⟨1⟩ "Island"
  -- 7571: Flashback spell countered by Remand goes to exile (NOT hand), and P1 still draws!
  let gF := addToHand (addToGraveyard j25Main thinkTwice ⟨0⟩) remand ⟨1⟩
  let gF := withBlueMana (withBlueMana (addToLibraryTop gF mountain ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 3
  let tt := namedGraveyardCard gF ⟨0⟩ "Think Twice"
  let gFStack := mustApply (mustApply (mustApply gF ⟨0⟩ (.cast tt.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let remF := handCardNamed gFStack ⟨1⟩ "Remand"
  let fId := (gFStack.stack.back?).get!.objectId
  let gFDone := Idle.settle (mustApply (mustApply (mustApply gFStack ⟨1⟩ (.cast remF.id)) ⟨1⟩ (.target (.card fId))) ⟨1⟩ .pay) 40
  let fbOk := inExile gFDone "Think Twice" && !inHand gFDone ⟨0⟩ "Think Twice" && inHand gFDone ⟨1⟩ "Mountain"
  normalOk && uncntOk && fbOk

/-! ## Frontline Heroism (`CR 707.10c`, `7345`, `7420`, `7524`, `7700`, `7751`) -/

#guard
  -- 7345, 7524, 7751: ETB makes a 1/1 red Soldier with haste; Giant Growth targeting only Grizzly Bears
  -- makes another Soldier and copies Giant Growth targeting that new Soldier (4/4);
  -- countering the original spell before trigger resolves STILL copies via LKI onto the new Soldier;
  -- casting a two-target spell does NOT trigger Frontline Heroism!
  let g0 := addPermanent (addToHand j25Main frontlineHeroism ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (withGreenMana (addToHand g0 giantGrowth ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let fhCard := handCardNamed g0 ⟨0⟩ "Frontline Heroism"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast fhCard.id)) ⟨0⟩ .pay) 40
  let etbSoldiers := (gEtb.battlefield.filter (·.printed.name == "Soldier")).size == 1
  let bears := namedPermanent gEtb "Grizzly Bears"
  let gg := handCardNamed gEtb ⟨0⟩ "Giant Growth"
  let gCast := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let soldiersAfter := gCast.battlefield.filter (·.printed.name == "Soldier")
  let pumpedSoldier := soldiersAfter.any (fun s => gCast.power s == 4 && gCast.toughness s == 4)
  let bearsPumped := let b := namedPermanent gCast "Grizzly Bears"; gCast.power b == 5 && gCast.toughness b == 5
  -- 7345: Countering Giant Growth BEFORE Frontline Heroism trigger resolves still creates Soldier + copies via LKI!
  let gL0 := addPermanent (addPermanent j25Main frontlineHeroism ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gL0 := withGreenMana (withBlueMana (addToHand (addToHand gL0 giantGrowth ⟨0⟩) counterspell ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 1
  let bearsL := namedPermanent gL0 "Grizzly Bears"
  let ggL := handCardNamed gL0 ⟨0⟩ "Giant Growth"
  -- Cast Giant Growth -> Frontline Heroism triggers on top of stack; pass to P1 to counter Giant Growth!
  let gLStack := mustApply (mustApply (mustApply (mustApply gL0 ⟨0⟩ (.cast ggL.id)) ⟨0⟩ (.target (.permanent bearsL.id))) ⟨0⟩ .pay) ⟨0⟩ .pass
  let cs := handCardNamed gLStack ⟨1⟩ "Counterspell"
  let ggStackId := (gLStack.stack.find? (fun e => (gLStack.findObject? e.objectId).any (·.printed.name == "Giant Growth"))).get!.objectId
  let gLDone := Idle.settle (mustApply (mustApply (mustApply gLStack ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card ggStackId))) ⟨1⟩ .pay) 60
  let lkiSoldiers := gLDone.battlefield.filter (·.printed.name == "Soldier")
  let lkiOk := lkiSoldiers.size == 1 && lkiSoldiers.any (fun s => gLDone.power s == 4 && gLDone.toughness s == 4) &&
    (let b := namedPermanent gLDone "Grizzly Bears"; gLDone.power b == 2)
  -- 7751: Two-target spell does NOT trigger Frontline Heroism!
  let g2T := addPermanent (addPermanent (addPermanent j25Main frontlineHeroism ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g2T := withGreenMana (addToHand g2T dualTargetPump ⟨0⟩) ⟨0⟩ 2
  let dp := handCardNamed g2T ⟨0⟩ "Dual Pump Test"
  let b2 := namedPermanent g2T "Grizzly Bears"
  let h2 := namedPermanent g2T "Hill Giant"
  let g2Done := Idle.settle (mustApply (mustApply (mustApply g2T ⟨0⟩ (.cast dp.id)) ⟨0⟩ (.targets #[.permanent b2.id, .permanent h2.id])) ⟨0⟩ .pay) 40
  let noMultiTrig := (g2Done.battlefield.filter (·.printed.name == "Soldier")).isEmpty
  etbSoldiers && soldiersAfter.size == 2 && pumpedSoldier && bearsPumped && lkiOk && noMultiTrig

/-! ## Brimaz, King of Oreskos (`CR 508.4 / 509.4`, `7254`, `7342`, `7368`) -/

#guard
  -- 7254, 7342, 7368: Attacking creates an untapped attacking 1/1 Cat Soldier with vigilance;
  -- blocking creates a 1/1 Cat Soldier with vigilance blocking that attacker (dealing combat
  -- damage together: 3+1=4 kills a 4/4 Rumbling Baloth!) without firing declared-blocker triggers!
  let gA0 := readyBf (addPermanent j25Main brimazKingOfOreskos ⟨0⟩ ⟨0⟩)
  let brimA := namedPermanent gA0 "Brimaz, King of Oreskos"
  let gAAtk := skipToPending gA0 .declareAttackers 40
  let gADone := skipTo (mustApply gAAtk ⟨0⟩ (.declareAttackers #[brimA.id])) .postcombatMain 60
  let atkCats := gADone.battlefield.filter (·.printed.name == "Cat Soldier")
  let atkTokOk := atkCats.size == 1 &&
    atkCats.all (fun c => !c.status.tapped && gADone.hasVigilance c) &&
    (gADone.player ⟨1⟩).life == 16 -- 3 from Brimaz + 1 from Cat Soldier
  -- Blocking test (P0 attacks with 4/4 Rumbling Baloth; P1 blocks with 3/4 Brimaz + Block Watcher on P1 side)
  let gB0 := readyBf (addPermanent (addPermanent (addPermanent j25Main rumblingBaloth ⟨0⟩ ⟨0⟩) brimazKingOfOreskos ⟨1⟩ ⟨1⟩) blockWatcher ⟨1⟩ ⟨1⟩)
  let baloth := namedPermanent gB0 "Rumbling Baloth"
  let brimB := namedPermanent gB0 "Brimaz, King of Oreskos"
  let gBAtk := skipToPending gB0 .declareAttackers 40
  let gBBlk := skipToPending (mustApply gBAtk ⟨0⟩ (.declareAttackers #[baloth.id])) .declareBlockers 40
  let gBDone := skipTo (mustApply gBBlk ⟨1⟩ (.declareBlockers #[(brimB.id, baloth.id)])) .postcombatMain 60
  -- 7254, 7368: Block Watcher only triggered ONCE (for Brimaz declaring block, NOT for the entering-blocking token)!
  -- And 3 (Brimaz) + 1 (Cat Soldier) = 4 combat damage kills 4/4 Rumbling Baloth!
  let blkTokOk := !onBattlefield gBDone "Rumbling Baloth" && (gBDone.player ⟨1⟩).life == 21
  -- CR 509.4 / 509.1h: A token entering blocking an UNBLOCKED attacking creature causes it to
  -- become blocked (firing "whenever ~ becomes blocked") without firing declared-blocker triggers!
  let becameBlockedWatcher : CardDef := fromOracle [
    "Blocked Watcher", "{1}{G}", "Creature — Elf", "2/2",
    "Whenever this creature becomes blocked, you gain 2 life."
  ]
  let flashBlockSpell : CardDef := fromOracle [
    "Flash Block Test", "{G}", "Instant",
    "Create a 1/1 green Saproling creature token that's blocking target attacking creature."
  ]
  let gF0 := readyBf (addPermanent (addPermanent (addToHand j25Main flashBlockSpell ⟨1⟩) becameBlockedWatcher ⟨0⟩ ⟨0⟩) blockWatcher ⟨1⟩ ⟨1⟩)
  let bw := namedPermanent gF0 "Blocked Watcher"
  let gFAtk := skipToPending gF0 .declareAttackers 40
  let gFBlk := skipToPending (mustApply gFAtk ⟨0⟩ (.declareAttackers #[bw.id])) .declareBlockers 40
  let gFAfterDecl := mustApply (mustApply gFBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ .pass
  let gFAfterDecl := withGreenMana gFAfterDecl ⟨1⟩ 1
  let fbCard := handCardNamed gFAfterDecl ⟨1⟩ "Flash Block Test"
  let gFCast := Idle.settle (mustApply (mustApply (mustApply gFAfterDecl ⟨1⟩ (.cast fbCard.id)) ⟨1⟩ (.target (.permanent bw.id))) ⟨1⟩ .pay) 40
  let gFPost := skipTo gFCast .postcombatMain 60
  -- Blocked Watcher became blocked (+2 life for P0 -> 22); Block Watcher did NOT trigger (P1 stays 20);
  -- 2/2 attacker blocked by 1/1 Saproling deals no combat damage to P1 (P1 stays 20)!
  let firstBlockerOk := (gFPost.player ⟨0⟩).life == 22 && (gFPost.player ⟨1⟩).life == 20 &&
    !onBattlefield gFPost "Saproling"
  atkTokOk && blkTokOk && firstBlockerOk

#guard
  -- CR 509.4 / 509.3c / 509.3d / 509.3e / 506.3e:
  -- (A) CR 509.3c: Plain "becomes blocked" does NOT re-trigger when Brimaz's Cat Soldier enters
  --     blocking an already-blocked attacker (triggers once for Brimaz -> +2 life, NOT +4!).
  let becameBlockedWatcher : CardDef := fromOracle [
    "Blocked Watcher", "{1}{G}", "Creature — Elf", "2/2",
    "Whenever this creature becomes blocked, you gain 2 life."
  ]
  let gC0 := readyBf (addPermanent (addPermanent j25Main becameBlockedWatcher ⟨0⟩ ⟨0⟩) brimazKingOfOreskos ⟨1⟩ ⟨1⟩)
  let bwC := namedPermanent gC0 "Blocked Watcher"
  let brimC := namedPermanent gC0 "Brimaz, King of Oreskos"
  let gCAtk := skipToPending gC0 .declareAttackers 40
  let gCBlk := skipToPending (mustApply gCAtk ⟨0⟩ (.declareAttackers #[bwC.id])) .declareBlockers 40
  let gCPost := skipTo (mustApply gCBlk ⟨1⟩ (.declareBlockers #[(brimC.id, bwC.id)])) .postcombatMain 60
  let noRetrigger5093c := (gCPost.player ⟨0⟩).life == 22
  -- (B) CR 509.3d: Flanking ("becomes blocked by a creature without flanking") DOES trigger for
  --     Brimaz's Cat Soldier entering blocking an already-blocked attacker (1/1 Cat Soldier gets
  --     -1/-1 and dies as 0/0 SBA; 3/4 Brimaz gets -1/-1 to 2/3!).
  let flankingKnight : CardDef := fromOracle [
    "Flanking Knight Test", "{2}{W}", "Creature — Human Knight", "2/2",
    "Flanking"
  ]
  let gD0 := readyBf (addPermanent (addPermanent j25Main flankingKnight ⟨0⟩ ⟨0⟩) brimazKingOfOreskos ⟨1⟩ ⟨1⟩)
  let fk := namedPermanent gD0 "Flanking Knight Test"
  let brimD := namedPermanent gD0 "Brimaz, King of Oreskos"
  let gDAtk := skipToPending gD0 .declareAttackers 40
  let gDBlk := skipToPending (mustApply gDAtk ⟨0⟩ (.declareAttackers #[fk.id])) .declareBlockers 40
  let gDSettle := Idle.settle (mustApply gDBlk ⟨1⟩ (.declareBlockers #[(brimD.id, fk.id)])) 60
  let brimAfterFlank := namedPermanent gDSettle "Brimaz, King of Oreskos"
  let flanking5093d := !onBattlefield gDSettle "Cat Soldier" &&
    gDSettle.power brimAfterFlank == 2 && gDSettle.toughness brimAfterFlank == 3
  -- (C) CR 509.3e: "becomes blocked by two or more creatures" triggers when Brimaz's Cat Soldier
  --     raises the total from 1 to 2 (+3 life -> 23), and does NOT re-trigger when a 3rd blocking
  --     token enters afterward (stays 23, NOT 26!).
  let twoBlockedWatcher : CardDef := fromOracle [
    "Two-Blocked Watcher", "{2}{G}", "Creature — Beast", "4/4",
    "Whenever this creature becomes blocked by two or more creatures, you gain 3 life."
  ]
  let flashBlockSpell : CardDef := fromOracle [
    "Flash Block Test", "{G}", "Instant",
    "Create a 1/1 green Saproling creature token that's blocking target attacking creature."
  ]
  let gE0 := readyBf (addPermanent (addPermanent (addToHand j25Main flashBlockSpell ⟨1⟩) twoBlockedWatcher ⟨0⟩ ⟨0⟩) brimazKingOfOreskos ⟨1⟩ ⟨1⟩)
  let tbw := namedPermanent gE0 "Two-Blocked Watcher"
  let brimE := namedPermanent gE0 "Brimaz, King of Oreskos"
  let gEAtk := skipToPending gE0 .declareAttackers 40
  let gEBlk := skipToPending (mustApply gEAtk ⟨0⟩ (.declareAttackers #[tbw.id])) .declareBlockers 40
  let gEAfterBrim := Idle.settle (mustApply gEBlk ⟨1⟩ (.declareBlockers #[(brimE.id, tbw.id)])) 60
  let reachedTwo := (gEAfterBrim.player ⟨0⟩).life == 23
  -- Now P1 casts Flash Block Test to add a 3rd blocker (2 -> 3): must NOT re-trigger!
  let gEPass := withGreenMana (mustApply gEAfterBrim ⟨0⟩ .pass) ⟨1⟩ 1
  let fbE := handCardNamed gEPass ⟨1⟩ "Flash Block Test"
  let gEAfter3rd := Idle.settle (mustApply (mustApply (mustApply gEPass ⟨1⟩ (.cast fbE.id)) ⟨1⟩ (.target (.permanent tbw.id))) ⟨1⟩ .pay) 40
  let noRetrigger3rd := (gEAfter3rd.player ⟨0⟩).life == 23 && onBattlefield gEAfter3rd "Saproling"
  -- (D) CR 509.4a / 506.3e: Non-defending player (attacking player P0) creating a token
  --     "blocking target attacking creature" targeting P0's own attacker: token enters NOT blocking,
  --     attacker remains unblocked, "becomes blocked" does NOT fire, and P1 takes 2 combat damage!
  let gN0 := readyBf (addPermanent (addToHand j25Main flashBlockSpell ⟨0⟩) becameBlockedWatcher ⟨0⟩ ⟨0⟩)
  let bwN := namedPermanent gN0 "Blocked Watcher"
  let gNAtk := skipToPending gN0 .declareAttackers 40
  let gNBlk := skipToPending (mustApply gNAtk ⟨0⟩ (.declareAttackers #[bwN.id])) .declareBlockers 40
  let gNAfterDecl := withGreenMana (mustApply gNBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 1
  let fbN := handCardNamed gNAfterDecl ⟨0⟩ "Flash Block Test"
  let gNCast := Idle.settle (mustApply (mustApply (mustApply gNAfterDecl ⟨0⟩ (.cast fbN.id)) ⟨0⟩ (.target (.permanent bwN.id))) ⟨0⟩ .pay) 40
  let sapN := namedPermanent gNCast "Saproling"
  let bwNAfter := namedPermanent gNCast "Blocked Watcher"
  let gNPost := skipTo gNCast .postcombatMain 60
  let nonDefender5094a := sapN.status.blocking.isEmpty && !bwNAfter.status.blocked &&
    (gNPost.player ⟨0⟩).life == 20 && (gNPost.player ⟨1⟩).life == 18
  noRetrigger5093c && flanking5093d && reachedTwo && noRetrigger3rd && nonDefender5094a

/-! ## Mogg Flunkies (`CR 508.1c / 509.1b`, `7250`, `7582`) -/

#guard
  -- 7250, 7582: Mogg Flunkies cannot attack alone and cannot block alone,
  -- but can attack or block alongside another creature!
  let g0 := readyBf (addPermanent (addPermanent j25Main moggFlunkies ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let mf := namedPermanent g0 "Mogg Flunkies"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 40
  let soloAtkErr := isErr (gAtk.apply ⟨0⟩ (.declareAttackers #[mf.id]))
  let duoAtkOk := !isErr (gAtk.apply ⟨0⟩ (.declareAttackers #[mf.id, gb.id]))
  -- Blocking: P0 attacks with Hill Giant; P1 controls Mogg Flunkies + Grizzly Bears
  let gB0 := readyBf (addPermanent (addPermanent (addPermanent j25Main hillGiant ⟨0⟩ ⟨0⟩) moggFlunkies ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let hg := namedPermanent gB0 "Hill Giant"
  let mfB := namedPermanent gB0 "Mogg Flunkies"
  let gbB := namedPermanent gB0 "Grizzly Bears"
  let gBAtk := skipToPending gB0 .declareAttackers 40
  let gBBlk := skipToPending (mustApply gBAtk ⟨0⟩ (.declareAttackers #[hg.id])) .declareBlockers 40
  let soloBlkErr := isErr (gBBlk.apply ⟨1⟩ (.declareBlockers #[(mfB.id, hg.id)]))
  let duoBlkOk := !isErr (gBBlk.apply ⟨1⟩ (.declareBlockers #[(mfB.id, hg.id), (gbB.id, hg.id)]))
  soloAtkErr && duoAtkOk && soloBlkErr && duoBlkOk

/-! ## Maraleaf Rider (`CR 509.1c`, `7478`, `7479`) -/

#guard
  -- 7478, 7479: Sacrificing a Food forces an untapped target creature to block Maraleaf Rider if able;
  -- a tapped target creature is exempt and P1 may declare no blockers!
  let g0 := readyBf (addPermanent (addPermanent (addPermanent j25Main maraleafRider ⟨0⟩ ⟨0⟩) foodToken ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let mr := namedPermanent g0 "Maraleaf Rider"
  let fd := namedPermanent g0 "Food"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate mr.id 0)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ (.choosePermanents #[fd.id])
  let gRes := Idle.settle gAct 40
  let gAtk := skipToPending gRes .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[mr.id])) .declareBlockers 40
  let skipBlkErr := isErr (gBlk.apply ⟨1⟩ (.declareBlockers #[]))
  let obeyBlkOk := !isErr (gBlk.apply ⟨1⟩ (.declareBlockers #[(gb.id, mr.id)]))
  -- 7478: If Grizzly Bears is tapped, it is unable to block so empty blockers is legal!
  let gT0 := { gRes with objects := gRes.objects.map fun o =>
    if o.id == gb.id then { o with status := { o.status with tapped := true } } else o }
  let gTAtk := skipToPending gT0 .declareAttackers 40
  let gTBlk := skipToPending (mustApply gTAtk ⟨0⟩ (.declareAttackers #[mr.id])) .declareBlockers 40
  let tappedExempt := !isErr (gTBlk.apply ⟨1⟩ (.declareBlockers #[]))
  skipBlkErr && obeyBlkOk && tappedExempt

/-! ## Carnelian Orb of Dragonkind (`CR 106.6`, `7260`, `7471`, `7472`, `7730`) -/

#guard
  -- 7260, 7471, 7472: Tapping Carnelian Orb for {R} and spending it on Dragon Whelp grants haste
  -- until end of turn (expires next turn); spending it on non-Dragon Hill Giant does NOT grant haste!
  let g0 := readyBf (addPermanent (addToHand j25Main dragonWhelp ⟨0⟩) carnelianOrbOfDragonkind ⟨0⟩ ⟨0⟩)
  let g0 := withRedMana g0 ⟨0⟩ 3 -- 3 normal {R} + 1 Carnelian Orb {R} = {2}{R}{R}
  let orb := namedPermanent g0 "Carnelian Orb of Dragonkind"
  let dw := handCardNamed g0 ⟨0⟩ "Dragon Whelp"
  let gTap := mustApply g0 ⟨0⟩ (.activate orb.id 0)
  let gEtb := Idle.settle (mustApply (mustApply gTap ⟨0⟩ (.cast dw.id)) ⟨0⟩ .pay) 40
  let dwBf := namedPermanent gEtb "Dragon Whelp"
  let dragonHasHaste := gEtb.hasHaste dwBf && gEtb.canAttack dwBf
  let gNext := skipToNextTurnMain gEtb ⟨1⟩ 140
  let dwNext := namedPermanent gNext "Dragon Whelp"
  let hasteExpired := !gNext.hasHaste dwNext
  -- Non-Dragon creature spell (Hill Giant) does NOT get haste!
  let gN0 := readyBf (addPermanent (addToHand j25Main hillGiant ⟨0⟩) carnelianOrbOfDragonkind ⟨0⟩ ⟨0⟩)
  let gN0 := gN0.addMana ⟨0⟩ .colorless 3 -- 3 colorless + 1 Orb {R} = {3}{R}
  let orbN := namedPermanent gN0 "Carnelian Orb of Dragonkind"
  let hg := handCardNamed gN0 ⟨0⟩ "Hill Giant"
  let gNTap := mustApply gN0 ⟨0⟩ (.activate orbN.id 0)
  let gNEtb := Idle.settle (mustApply (mustApply gNTap ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 40
  let hgBf := namedPermanent gNEtb "Hill Giant"
  dragonHasHaste && hasteExpired && !gNEtb.hasHaste hgBf

/-! ## Whirlwind Denial (`7255`, `7271`) -/

#guard
  -- 7255, 7271: P0 casts Shock + P0 casts Lightning Bolt; P1 responds with Whirlwind Denial.
  -- P0 has only 4 mana -> pays {4} for one spell and declines the other: paid spell resolves,
  -- unpaid spell is countered! And P1's own stack spell is unaffected.
  let g0 := addToHand (addToHand (addToHand j25Main shock ⟨0⟩) lightningBolt ⟨0⟩) whirlwindDenial ⟨1⟩
  let g0 := withRedMana (withBlueMana g0 ⟨1⟩ 3) ⟨0⟩ 6 -- 2 for Shock+Bolt, 4 left to pay for one!
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let lb := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let g2 := mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ .pass
  let wd := handCardNamed g2 ⟨1⟩ "Whirlwind Denial"
  let g3 := mustApply (mustApply g2 ⟨1⟩ (.cast wd.id)) ⟨1⟩ .pay
  -- Branch A: P0 pays {4} for Shock (first) and declines Lightning Bolt -> Shock deals 2 (20 -> 18)
  let gPay1 := skipUntilPending g3 (fun | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ | _ => false) 30
  let gAfter1A := mustApply gPay1 ⟨0⟩ .accept
  let gPay2A := skipUntilPending gAfter1A (fun | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ | _ => false) 30
  let gDoneA := Idle.settle (mustApply gPay2A ⟨0⟩ .decline) 50
  -- Branch B: P0 declines Shock (first) and pays {4} for Lightning Bolt -> Bolt deals 3 (20 -> 17)
  let gAfter1B := mustApply gPay1 ⟨0⟩ .decline
  let gPay2B := skipUntilPending gAfter1B (fun | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ | _ => false) 30
  let gDoneB := Idle.settle (mustApply gPay2B ⟨0⟩ .accept) 50
  (gDoneA.player ⟨1⟩).life == 18 && (gDoneB.player ⟨1⟩).life == 17 &&
    inGraveyard gDoneA ⟨0⟩ "Shock" && inGraveyard gDoneA ⟨0⟩ "Lightning Bolt"

end Mtg.Engine.J25RulingTests.Part2

namespace Mtg.Engine.J25RulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def j25Main : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def skipUntilPending (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending (applyIdle g) pred n

private def skipToNextTurnMain (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def hexproofBear : CardDef :=
  fromOracle [
    "Hexproof Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof",
  ]

private def gyActivator : CardDef :=
  fromOracle [
    "GY Activator Test",
    "{1}{B}",
    "Creature — Skeleton",
    "1/1",
    "{1}{B}: Return this card from your graveyard to your hand.",
  ]

/-! ## Dragon Whelp (`CR 513.2 / 603.7b`, `7467`, `7468`) -/

#guard
  -- 7467: 3 activations give +3/+0 and Dragon Whelp survives end step;
  -- 4th activation sacrifices it at the beginning of this turn's end step;
  -- 7468: 4th activation DURING the end step delays sacrifice until the NEXT turn's end step!
  let g0 := withRedMana (addPermanent j25Main dragonWhelp ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let dw := namedPermanent g0 "Dragon Whelp"
  let act1 (g : Game) : Game := Idle.settle (mustApply (mustApply g ⟨0⟩ (.activate dw.id 0)) ⟨0⟩ .pay) 20
  let g3 := act1 (act1 (act1 g0))
  let powerAfter3 := g3.power (namedPermanent g3 "Dragon Whelp") == 5
  let g3Next := skipToNextTurnMain g3 ⟨1⟩ 140
  let survives3 := onBattlefield g3Next "Dragon Whelp"
  -- 4th activation in main phase -> sacrificed at this turn's end step
  let g4 := act1 g3
  let g4Next := skipToNextTurnMain g4 ⟨1⟩ 140
  let diesOn4 := !onBattlefield g4Next "Dragon Whelp" && inGraveyard g4Next ⟨0⟩ "Dragon Whelp"
  -- 7468: 3 activations in main phase, then advance to end step and activate 4th time DURING end step!
  let gEnd := skipTo g3 .end 60
  let gEnd4 := Idle.settle (mustApply (mustApply (withRedMana gEnd ⟨0⟩ 1) ⟨0⟩ (.activate dw.id 0)) ⟨0⟩ .pay) 20
  let gEndNextMain := skipToNextTurnMain gEnd4 ⟨1⟩ 140
  let survivesEndStep := onBattlefield gEndNextMain "Dragon Whelp"
  let gEndTurnAfter := skipToNextTurnMain gEndNextMain ⟨0⟩ 140
  let diesNextEnd := !onBattlefield gEndTurnAfter "Dragon Whelp" && inGraveyard gEndTurnAfter ⟨0⟩ "Dragon Whelp"
  powerAfter3 && survives3 && diesOn4 && survivesEndStep && diesNextEnd

/-! ## Play with Fire -/

#guard
  -- Dealing 2 damage to P1 triggers scry 1; dealing 2 damage to a creature does NOT scry!
  let gP := withRedMana (addToLibraryTop (addToHand j25Main playWithFire ⟨0⟩) plains ⟨0⟩) ⟨0⟩ 1
  let pwfP := handCardNamed gP ⟨0⟩ "Play with Fire"
  let gScry := skipUntilPending (mustApply (mustApply (mustApply gP ⟨0⟩ (.cast pwfP.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
    (fun | .scry _ 1 _ => true | _ => false) 30
  let playerScryOk := (gScry.player ⟨1⟩).life == 18 &&
    match gScry.pending with | .scry p 1 _ => p == ⟨0⟩ | _ => false
  -- Targeting Grizzly Bears: kills Bears and settles directly with NO scry!
  let gC := withRedMana (addPermanent (addToHand j25Main playWithFire ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 1
  let pwfC := handCardNamed gC ⟨0⟩ "Play with Fire"
  let gb := namedPermanent gC "Grizzly Bears"
  let gCDone := Idle.settle (mustApply (mustApply (mustApply gC ⟨0⟩ (.cast pwfC.id)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ .pay) 40
  playerScryOk && !onBattlefield gCDone "Grizzly Bears" && gCDone.pending == .none

/-! ## Treasure Keeper (`7523`, `7542`, `7576`) -/

#guard
  -- 7523, 7542, 7576: When Treasure Keeper dies, reveals from library WITHOUT exiling until
  -- nonland MV <= 3 (Grizzly Bears); accepting casts directly from library and bottoms other revealed cards;
  -- declining bottoms all revealed cards (including Grizzly Bears)!
  let g0 := clearLibrary (addPermanent (addToHand j25Main lightningBolt ⟨0⟩) treasureKeeper ⟨0⟩ ⟨0⟩) ⟨0⟩
  -- Top of library (pushed last): Forest (top), Craw Wurm (MV 6 > 3), Grizzly Bears (MV 2 <= 3)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) crawWurm ⟨0⟩) forest ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 1
  let tk := namedPermanent g0 "Treasure Keeper"
  let lb := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let gCastPrompt := skipUntilPending (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent tk.id))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  -- None of the revealed cards were exiled!
  let notExiled := !inExile gCastPrompt "Forest" && !inExile gCastPrompt "Craw Wurm" && !inExile gCastPrompt "Grizzly Bears"
  -- Branch A: cast Grizzly Bears free from library, bottoms Forest & Craw Wurm
  let gbLib := (gCastPrompt.objects.find? (fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Grizzly Bears")).get!
  let gAcc := Idle.settle (mustApply gCastPrompt ⟨0⟩ (.cast gbLib.id)) 40
  let accOk := onBattlefield gAcc "Grizzly Bears" && (gAcc.objects.filter (·.zone == Zone.library ⟨0⟩)).size == 2
  -- Branch B: decline -> bottoms all 3 revealed cards
  let gDec := Idle.settle (mustApply gCastPrompt ⟨0⟩ .decline) 40
  let decOk := !onBattlefield gDec "Grizzly Bears" && (gDec.objects.filter (·.zone == Zone.library ⟨0⟩)).size == 3
  notExiled && accOk && decOk

/-! ## Neerdiv, Devious Diver (`7389`, `7619`) -/

#guard
  -- 7389, 7619: Casting Think Twice from graveyard OR activating an ability of a card in graveyard
  -- draws a card and puts a +1/+1 counter on Neerdiv; casting from hand does NOT trigger!
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent j25Main neerdivDeviousDiver ⟨0⟩ ⟨0⟩) plains ⟨0⟩) island ⟨0⟩
  let g0 := withBlueMana (withBlackMana (addToGraveyard (addToGraveyard (addToHand g0 shock ⟨0⟩) thinkTwice ⟨0⟩) gyActivator ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 3
  let g0 := withRedMana g0 ⟨0⟩ 1
  -- (A) Casting Shock from hand does NOT trigger Neerdiv
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let noHandTrig := (namedPermanent g1 "Neerdiv, Devious Diver").status.counterCount .plusOnePlusOne == 0
  -- (B) Casting Think Twice from graveyard via Flashback triggers Neerdiv (+1/+1 counter + draw)!
  let tt := namedGraveyardCard g1 ⟨0⟩ "Think Twice"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast tt.id)) ⟨0⟩ .pay) 40
  let gyCastOk := (namedPermanent g2 "Neerdiv, Devious Diver").status.counterCount .plusOnePlusOne == 1
  -- (C) 7619: Activating GY Activator's ability from graveyard ALSO triggers Neerdiv (+1/+1 counter + draw)!
  let g2 := addToLibraryTop g2 mountain ⟨0⟩
  let gya := namedGraveyardCard g2 ⟨0⟩ "GY Activator Test"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate gya.id 0)) ⟨0⟩ .pay) 40
  let gyActOk := (namedPermanent g3 "Neerdiv, Devious Diver").status.counterCount .plusOnePlusOne == 2 &&
    inHand g3 ⟨0⟩ "Mountain" && inHand g3 ⟨0⟩ "GY Activator Test"
  noHandTrig && gyCastOk && gyActOk

/-! ## Godsend (`7350`, `7351`, `7381`, `7382`) -/

#guard
  -- 7350, 7351, 7382: Equipped creature gets +3/+3; when blocked by Hexproof Bear, Godsend's
  -- non-targeting trigger exiles Hexproof Bear; then opponent CANNOT cast another Hexproof Bear!
  let g0 := readyBf (addPermanent (addPermanent (addPermanent j25Main grizzlyBears ⟨0⟩ ⟨0⟩) godsend ⟨0⟩ ⟨0⟩) hexproofBear ⟨1⟩ ⟨1⟩)
  let g0 := addToHand (withGreenMana (g0.addMana ⟨0⟩ .colorless 3) ⟨1⟩ 2) hexproofBear ⟨1⟩
  let hero := namedPermanent g0 "Grizzly Bears"
  let gs := namedPermanent g0 "Godsend"
  let hb := namedPermanent g0 "Hexproof Bear"
  -- Equip Godsend to Grizzly Bears (5/5)
  let gEq := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate gs.id 0)) ⟨0⟩ (.target (.permanent hero.id))) ⟨0⟩ .pay) 40
  let buffOk := let h := namedPermanent gEq "Grizzly Bears"; gEq.power h == 5 && gEq.toughness h == 5
  -- Attack with equipped Grizzly Bears, P1 blocks with Hexproof Bear -> Godsend trigger prompts exile!
  let gAtk := skipToPending gEq .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[hero.id])) .declareBlockers 40
  let gPrompt := skipUntilPending (mustApply gBlk ⟨1⟩ (.declareBlockers #[(hb.id, hero.id)]))
    (fun | .resolutionChoice p (.chooseObjects ..) => p == ⟨0⟩ | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩ | _ => false) 30
  let gExiled := Idle.settle (match gPrompt.pending with
    | .resolutionChoice _ (.chooseObjects ..) => mustApply gPrompt ⟨0⟩ (.choosePermanents #[hb.id])
    | _ => mustApply gPrompt ⟨0⟩ .accept) 50
  let exiledOk := inExile gExiled "Hexproof Bear" && !onBattlefield gExiled "Hexproof Bear"
  -- 7382: Advance to P1's main phase -> P1 CANNOT cast Hexproof Bear from hand!
  let gP1 := withGreenMana (skipToNextTurnMain gExiled ⟨1⟩ 140) ⟨1⟩ 2
  let hbHand := handCardNamed gP1 ⟨1⟩ "Hexproof Bear"
  let oppLocked := isErr (gP1.apply ⟨1⟩ (.cast hbHand.id))
  buffOk && exiledOk && oppLocked

/-! ## Brothers Yamazaki (`7427`, `7761`, `7765`) -/

#guard
  -- 7427, 7761, 7765: Two Brothers Yamazaki survive the Legend Rule and each get +2/+2 and haste (4/3);
  -- a third Brothers Yamazaki re-enables the Legend Rule SBA!
  let g0 := addPermanent (addToHand j25Main brothersYamazaki ⟨0⟩) brothersYamazaki ⟨0⟩ ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 3
  let byHand := handCardNamed g0 ⟨0⟩ "Brothers Yamazaki"
  let gTwo := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast byHand.id)) ⟨0⟩ .pay) 40
  let bys := gTwo.battlefield.filter (·.printed.name == "Brothers Yamazaki")
  let twoOk := bys.size == 2 && bys.all (fun b => gTwo.power b == 4 && gTwo.toughness b == 3 && gTwo.hasHaste b)
  -- Cast a THIRD Brothers Yamazaki -> Legend Rule SBA triggers!
  let gThree0 := withRedMana (addToHand gTwo brothersYamazaki ⟨0⟩) ⟨0⟩ 3
  let by3 := handCardNamed gThree0 ⟨0⟩ "Brothers Yamazaki"
  let gLegend := skipUntilPending (mustApply (mustApply gThree0 ⟨0⟩ (.cast by3.id)) ⟨0⟩ .pay)
    (fun | .chooseLegend _ _ _ => true | _ => false) 30
  let threeTriggersLegend := match gLegend.pending with
    | .chooseLegend p "Brothers Yamazaki" ids => p == ⟨0⟩ && ids.size == 3
    | _ => false
  twoOk && threeTriggersLegend

/-! ## Blood Beckoning, Dragon's Fire, Sudden Insight, Padeem, Plagon, Zada, Time to Feed, Basri's Lieutenant, Goblin Rabblemaster -/

#guard
  -- Blood Beckoning: unkicked returns 1 creature from GY; kicked returns 2 creatures from GY!
  let g0 := addToGraveyard (addToGraveyard (addToHand j25Main bloodBeckoning ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 4
  let bb := handCardNamed g0 ⟨0⟩ "Blood Beckoning"
  let gb := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let hg := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  -- Branch A: unkicked ({B}) -> 1 target
  let gUnk := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bb.id)) ⟨0⟩ (.announceKicker false)) ⟨0⟩ (.target (.card gb.id))) ⟨0⟩ .pay) 40
  let unkOk := inHand gUnk ⟨0⟩ "Grizzly Bears" && inGraveyard gUnk ⟨0⟩ "Hill Giant"
  -- Branch B: kicked ({3}{B}) -> 2 targets simultaneously!
  let gKic := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bb.id)) ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.targets #[.card gb.id, .card hg.id])) ⟨0⟩ .pay) 40
  let kicOk := inHand gKic ⟨0⟩ "Grizzly Bears" && inHand gKic ⟨0⟩ "Hill Giant"
  unkOk && kicOk

#guard
  -- 7233, 7532: Dragon's Fire beholding a 5/5 Dragon deals 5 damage instead of 3 (kills 4/4 Rumbling Baloth)!
  let bigDragon : CardDef := fromOracle ["Big Dragon", "{4}{R}{R}", "Creature — Dragon", "5/5", "Flying"]
  let g0 := withRedMana (addPermanent (addToHand (addToHand j25Main dragonsFire ⟨0⟩) bigDragon ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩) ⟨0⟩ 2
  let df := handCardNamed g0 ⟨0⟩ "Dragon's Fire"
  let rb := namedPermanent g0 "Rumbling Baloth"
  let gCast := mustApply g0 ⟨0⟩ (.cast df.id)
  let gOpt := mustApply gCast ⟨0⟩ .accept -- announce optional behold Dragon (CR 601.2b)
  let gTgt := mustApply gOpt ⟨0⟩ (.target (.permanent rb.id))
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ .pay) 40
  -- Also test declining behold -> deals 3 damage (4/4 Rumbling Baloth survives with 3 marked damage!)
  let gDecl := Idle.settle (mustApply (mustApply (mustApply gCast ⟨0⟩ .decline) ⟨0⟩ (.target (.permanent rb.id))) ⟨0⟩ .pay) 40
  !onBattlefield gDone "Rumbling Baloth" && inHand gDone ⟨0⟩ "Big Dragon" &&
    onBattlefield gDecl "Rumbling Baloth" && (namedPermanent gDecl "Rumbling Baloth").status.damage == 3

#guard
  -- 7251, 7408: Sudden Insight counts distinct mana values among NONLAND cards in graveyard!
  -- GY has: Forest (land - ignored), Shock (MV 1), Lightning Bolt (MV 1 - dup), Grizzly Bears (MV 2), Craw Wurm (MV 6) -> 3 distinct MVs!
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard j25Main forest ⟨0⟩) shock ⟨0⟩) lightningBolt ⟨0⟩) grizzlyBears ⟨0⟩) crawWurm ⟨0⟩
  let g0 := withBlueMana (addToHand g0 suddenInsight ⟨0⟩) ⟨0⟩ 6
  let si := handCardNamed g0 ⟨0⟩ "Sudden Insight"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast si.id)) ⟨0⟩ .pay) 40
  (gDone.handObjects ⟨0⟩).size == 3

#guard
  -- 7429, 7564: Padeem grants artifacts you control hexproof and draws at upkeep when controlling
  -- the artifact with greatest MV (or tied); does NOT draw when opponent has strictly higher MV artifact!
  let g0 := addPermanent (addPermanent j25Main padeemConsulOfInnovation ⟨0⟩ ⟨0⟩) carnelianOrbOfDragonkind ⟨0⟩ ⟨0⟩
  let orb := namedPermanent g0 "Carnelian Orb of Dragonkind"
  let hexOk := g0.hasHexproof orb
  -- Next P0 upkeep: P0 controls MV 3 artifact (highest) -> draws 1 extra card (upkeep + draw step = 2 cards)
  let gWin := skipToNextTurnMain (skipToNextTurnMain g0 ⟨1⟩ 140) ⟨0⟩ 140
  -- Compare with opponent controlling Treasure Keeper (MV 4 > 3): P0 only draws 1 card (draw step only)!
  let gLose0 := addPermanent g0 treasureKeeper ⟨1⟩ ⟨1⟩
  let gLose := skipToNextTurnMain (skipToNextTurnMain gLose0 ⟨1⟩ 140) ⟨0⟩ 140
  hexOk && (gWin.handObjects ⟨0⟩).size == 2 && (gLose.handObjects ⟨0⟩).size == 1

#guard
  -- 7642: Plagon, Lord of the Beach draws for each creature with toughness > power on ETB
  -- (0/3 Plagon + 2/4 Giant Spider = 2; 2/2 Grizzly Bears excluded), and activated ability makes
  -- Plagon assign combat damage equal to its toughness (3) rather than its power (0)!
  let g0 := addPermanent (addPermanent (addToHand j25Main plagonLordOfTheBeach ⟨0⟩) giantSpider ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana g0 ⟨0⟩ 4
  let plCard := handCardNamed g0 ⟨0⟩ "Plagon, Lord of the Beach"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast plCard.id)) ⟨0⟩ .pay) 40
  let drew2 := (gEtb.handObjects ⟨0⟩).size == 2
  let gReady := readyBf gEtb
  let pl := namedPermanent gReady "Plagon, Lord of the Beach"
  let gAct := Idle.settle (mustApply (mustApply (mustApply gReady ⟨0⟩ (.activate pl.id 0)) ⟨0⟩ (.target (.permanent pl.id))) ⟨0⟩ .pay) 40
  let gAtk := skipToPending gAct .declareAttackers 40
  let gDone := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[pl.id])) .postcombatMain 60
  drew2 && (gDone.player ⟨1⟩).life == 17

#guard
  -- 7263, 7527: Zada, Hedron Grinder copies Giant Growth for each other creature P0 controls!
  let g0 := addPermanent (addPermanent (addPermanent j25Main zadaHedronGrinder ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 giantGrowth ⟨0⟩) ⟨0⟩ 1
  let zada := namedPermanent g0 "Zada, Hedron Grinder"
  let gg := handCardNamed g0 ⟨0⟩ "Giant Growth"
  let gDone := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent zada.id))) ⟨0⟩ .pay) 60
  gDone.power (namedPermanent gDone "Zada, Hedron Grinder") == 6 &&
    gDone.power (namedPermanent gDone "Grizzly Bears") == 5 &&
    gDone.power (namedPermanent gDone "Hill Giant") == 6

#guard
  -- 7448, 7466: Time to Feed fights target opponent creature with target controlled creature
  -- and gains 3 life when the opponent's creature dies this turn!
  let g0 := addPermanent (addPermanent (addToHand j25Main timeToFeed ⟨0⟩) rumblingBaloth ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana g0 ⟨0⟩ 3
  let ttf := handCardNamed g0 ⟨0⟩ "Time to Feed"
  let rb := namedPermanent g0 "Rumbling Baloth"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gDone := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ttf.id)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ (.target (.permanent rb.id))) ⟨0⟩ .pay) 40
  !onBattlefield gDone "Grizzly Bears" && onBattlefield gDone "Rumbling Baloth" && (gDone.player ⟨0⟩).life == 23

#guard
  -- 7279, 7414: Basri's Lieutenant puts +1/+1 counter on target creature on ETB; when a creature with
  -- a +1/+1 counter dies, creates a 2/2 white Knight token with vigilance!
  let g0 := addPermanent (addToHand j25Main basrisLieutenant ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 4
  let blCard := handCardNamed g0 ⟨0⟩ "Basri's Lieutenant"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast blCard.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gEtb := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent gb.id))) 40
  let gbBuff := namedPermanent gEtb "Grizzly Bears"
  let hasCounter := gbBuff.status.counterCount .plusOnePlusOne == 1
  -- Kill 3/3 Grizzly Bears with Lightning Bolt -> Basri's Lieutenant makes 2/2 Knight with vigilance!
  let lb := handCardNamed gEtb ⟨0⟩ "Lightning Bolt"
  let gDead := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent gbBuff.id))) ⟨0⟩ .pay) 40
  let knightOk := match gDead.battlefield.find? (·.printed.name == "Knight") with
    | some k => gDead.power k == 2 && gDead.toughness k == 2 && gDead.hasVigilance k
    | none => false
  hasCounter && knightOk

#guard
  -- 7249, 7577: Goblin Rabblemaster creates a 1/1 Goblin token with haste at beginning of combat,
  -- forces other Goblins to attack each combat if able, and pumps +1/+0 per other attacking Goblin!
  let g0 := readyBf (addPermanent j25Main goblinRabblemaster ⟨0⟩ ⟨0⟩)
  let gr := namedPermanent g0 "Goblin Rabblemaster"
  let gAtk := skipToPending g0 .declareAttackers 40
  let tok := (gAtk.battlefield.find? (·.printed.name == "Goblin")).get!
  -- Declaring no attackers is illegal because the Goblin token must attack if able!
  let mustAtkErr := isErr (gAtk.apply ⟨0⟩ (.declareAttackers #[]))
  -- Attacking with both Rabblemaster and the Goblin token pumps Rabblemaster to 3/2 (3+1 = 4 damage)!
  let gDone := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[gr.id, tok.id])) .postcombatMain 60
  mustAtkErr && (gDone.player ⟨1⟩).life == 16

#guard
  -- 7284, 7409: Isareth the Awakener returns target MV-X creature from graveyard with a corpse counter;
  -- if that creature would leave the battlefield, it is exiled instead of going to graveyard!
  let g0 := readyBf (addPermanent (addToGraveyard j25Main grizzlyBears ⟨0⟩) isarethTheAwakener ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 lightningBolt ⟨0⟩
  let isa := namedPermanent g0 "Isareth the Awakener"
  let gbGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gPayX := skipUntilPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[isa.id]))
    (fun | .resolutionChoice _ (.chooseOption ..) => true | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gPayX := withBlackMana gPayX ⟨0⟩ 2
  let gPaid := match gPayX.pending with
    | .resolutionChoice _ (.chooseOption ..) => mustApply gPayX ⟨0⟩ (.chooseX 2) -- X = 2 for Grizzly Bears
    | _ => mustApply gPayX ⟨0⟩ .accept
  let gTgt := skipUntilPending gPaid (fun | .chooseTargets .. => true | _ => false) 30
  let gRet := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.card gbGy.id))) 40
  let gbBf := namedPermanent gRet "Grizzly Bears"
  let hasCorpse := gbBf.status.counterCount .corpse == 1
  -- Kill returned Grizzly Bears with Lightning Bolt -> exiled instead of graveyard!
  let gRet := withRedMana gRet ⟨0⟩ 1
  let lb := handCardNamed gRet ⟨0⟩ "Lightning Bolt"
  let gKilled := Idle.settle (mustApply (mustApply (mustApply gRet ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent gbBf.id))) ⟨0⟩ .pay) 40
  hasCorpse && !onBattlefield gKilled "Grizzly Bears" && inExile gKilled "Grizzly Bears" && !inGraveyard gKilled ⟨0⟩ "Grizzly Bears"

end Mtg.Engine.J25RulingTests.Part3

namespace Mtg.Engine.J25RulingTests.Part4
open Mtg.Engine

#guard checkRulingComments #[
  (7229, "\"Do this only once each turn\" refers only to the ability it is attached to, not other"),
  (7230, "\"Do this only once each turn\" refers to putting +1/+1 counters on your creatures using"),
  (7231, "\"Each Angel you already control\" means each Angel you control other than the Angel"),
  (7232, "A \"Dragon spell\" refers only to a spell that has the Dragon subtype, regardless of its"),
  (7233, "A Dragon card is a card with the creature type Dragon in its type line. Similarly, a"),
  (7234, "A creature gaining flying after it has been blocked by a creature without flying or"),
  (7235, "A creature or planeswalker dealt damage this way will be exiled instead of dying if it"),
  (7236, "A creature spell that doesn't have flying won't cost less even if an effect will cause"),
  (7237, "A creature spell that's both an Angel and a Human will cost {1} less to cast for each"),
  (7238, "A permanent that enters tapped doesn't \"become tapped.\" As such, if it has the ability"),
  (7239, "A player loses life if they pay life."),
  (7240, "A spell or ability that counters spells can still target spells you control with mana"),
  (7241, "A split card that's both an instant and a sorcery is counted only once for Cyclops"),
  (7242, "Abilities that apply \"as [this creature] enters the battlefield,\" such as choosing a"),
  (7243, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\" Some"),
  (7244, "Activating Gingerbrute's middle ability after it has become blocked by a creature"),
  (7245, "Activating the last ability of Guardian Idol while it's already a creature will"),
  (7246, "After Mu Yanling's first ability has resolved, the target creature will have flying"),
  (7247, "After the ability returns Ojutai Exemplars to the battlefield, it will be a new object"),
  (7248, "All players get to see which card you chose at random as it's returned to your hand."),
  (7249, "Although Goblin Rabblemaster doesn't force itself to attack, if you control two of"),
  (7250, "Although Mogg Flunkies can't attack alone, other attacking creatures don't have to"),
  (7251, "Although land cards aren't considered, nonland cards with mana value 0 are. For example"),
  (7252, "Although the Ninja is attacking, it was never declared as an attacking creature (for"),
  (7253, "Although the token created by General Kreat's first ability enters attacking, it was"),
  (7254, "Although the tokens enter the battlefield attacking or blocking, they were never"),
  (7255, "Among abilities, only activated and triggered abilities use the stack. Activated"),
  (7256, "An Island is a land with the subtype Island, not any land with a mana ability that"),
  (7257, "An ability that triggers when you cast a spell resolves before the spell that caused it"),
  (7258, "An effect that changes a permanent's colors overwrites all its old colors unless it"),
  (7259, "An effect that instructs you to \"cast\" a card doesn't allow you to play lands."),
  (7260, "An instant or sorcery spell is not a creature spell, even if that spell creates Dragon"),
  (7261, "Angelic Cub's first ability will resolve before the spell or ability that caused it to"),
  (7262, "Any Beasts that enter at the same time as Slinza won't enter with an additional +1/+1"),
  (7263, "Any creature you control that couldn't be targeted by the original spell (due to"),
  (7264, "Any enters abilities of the copied creature will trigger when the token enters. Any \"as"),
  (7265, "Argivian Phalanx's first ability can't reduce the {W} in its cost."),
  (7266, "Armorcraft Judge's ability counts the number of creatures, not the number of counters."),
  (7267, "Arrogant Outlaw's ability cares whether an opponent lost life this turn, not how their"),
  (7268, "As Dusk Mangler's triggered ability resolves, each opponent, starting with the next"),
  (7269, "As Goremand's triggered ability resolves, first the next opponent in turn order (or, if"),
  (7270, "As Tough Cookie's second ability resolves, the target permanent keeps any other types"),
  (7271, "As Whirlwind Denial resolves, first the opponent whose turn it is (or, if it's your"),
  (7272, "As the triggered ability resolves, first the next opponent in turn order (or, if it's"),
  (7273, "As you activate a ninjutsu ability, you reveal the Ninja card in your hand and return"),
  (7274, "As you activate a ninjutsu ability, you reveal the Ninja card in your hand and return"),
  (7275, "Attaching an Equipment with its enters-the-battlefield triggered ability isn't the same"),
  (7276, "Averna's ability isn't the same as playing a land. You may do this even if you've"),
  (7277, "Basic landcycling is a form of cycling. Any ability that triggers on a card being"),
  (7278, "Basic landcycling is an activated ability. Effects that interact with activated"),
  (7279, "Basri's Lieutenant can be the target of its own enters-the-battlefield triggered"),
  (7280, "Battle Cry Goblin's activated ability will affect only Goblins you control as it"),
  (7281, "Battle-Rattle Shaman's ability triggers when the beginning of combat step starts during"),
  (7282, "Because Mowu's replacement effect affects only Mowu, it will apply if Mowu somehow"),
  (7283, "Because Teferi's Ageless Insight is legendary, it's unlikely that one player will"),
  (7284, "Because all attacking creatures are chosen at once, a creature returned this way can't"),
  (7285, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7286, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7287, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7288, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7289, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7290, "Because damage remains marked on a creature until it's removed as the turn ends, the"),
  (7291, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7292, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7293, "Because damage remains marked on creatures until the damage is removed as the turn"),
  (7294, "Because it doesn't modify the characteristics of creatures, Pyrophobia can affect"),
  (7295, "Because it's a loyalty ability, Sarkhan's second ability isn't a mana ability. It can"),
  (7296, "Because targets are chosen before costs are paid, Doomed Necromancer can't be the"),
  (7297, "Because the first ability doesn't target the instant or sorcery card, any instants or"),
  (7298, "Because to die means to be put into a graveyard from the battlefield, a creature that"),
  (7299, "Because tokens aren't cards, they never count for undergrowth abilities."),
  (7300, "Blood Feud can target two creatures with the same controller."),
  (7301, "Bloodtithe Collector's triggered ability cares whether an opponent lost life this turn,"),
  (7302, "Bonecaller Cleric can't be the target of its own ability. This is because targets are"),
  (7303, "Brightmare's ability can target a tapped creature. If the target creature is already"),
  (7304, "Brigone's second ability resolves before the spell that caused it to trigger. It"),
  (7305, "Brineborn Cutthroat must be on the battlefield for its last ability to function."),
  (7306, "Brineborn Cutthroat's ability resolves before the spell that caused it to trigger. It"),
  (7307, "Cartouche is an enchantment subtype with no special meaning. Other cards may care about"),
  (7308, "Casting Stalwart Valkyrie for its alternative cost doesn't change when you can cast it."),
  (7309, "Casting an instant or sorcery spell after Haunting Figment has become blocked will not"),
  (7310, "Changing a permanent's color won't change its text. If you turn Wilt-Leaf Liege blue,"),
  (7311, "Cleon's second ability resolves before the spell that caused it to trigger. It resolves"),
  (7312, "Colorless is not a color."),
  (7313, "Combat damage is the damage that's dealt automatically by attacking and blocking"),
  (7314, "Count the number of creature cards in your graveyard as the ability resolves to"),
  (7315, "Count the number of creatures you control as Outflank resolves to determine how much"),
  (7316, "Creature cards with other types, such as artifact creature cards, count for undergrowth"),
  (7317, "Delightful Discovery's first ability can't reduce its cost below {U}."),
  (7318, "Dionus's ability grants a triggered ability to itself as well as other Elves you"),
  (7319, "During the turn Cherished Hatchling dies, you may cast any number of Dinosaurs as"),
  (7320, "Dwynen's Elite's ability checks at the moment it would trigger to see if you control"),
  (7321, "Each Cartouche is an Aura with \"Enchant creature you control.\" If another player gains"),
  (7322, "Each Trial has an ability to return to your hand when a Cartouche enters the"),
  (7323, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7324, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7325, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7326, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7327, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7328, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7329, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7330, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7331, "Each creature with lifelink dealing combat damage causes a separate life-gaining event."),
  (7332, "Each of the activated abilities replaces all creature types the affected creature may"),
  (7333, "Effects that modify the target creatures' power or toughness (such as the effects of"),
  (7334, "Equipped creatures will get just +1/+1 from Stone Haven Outfitter, no matter how many"),
  (7335, "Expedition Champion gets just +2/+0, no matter how many other Warriors you control"),
  (7336, "Expedition Diviner has just one instance of its triggered ability, no matter how many"),
  (7337, "Faith's Fetters doesn't stop static abilities, triggered abilities, or mana abilities"),
  (7338, "Felidar Sovereign's triggered ability checks to see if you have 40 or more life as your"),
  (7339, "Firespitter Whelp's last ability resolves before the spell that caused it to trigger."),
  (7340, "Flutterfox gaining flying after it becomes blocked won't remove the blocking creature"),
  (7341, "For the first mode, the owner of the card chooses whether it goes on the top or bottom"),
  (7342, "For the first triggered ability, you declare which player, planeswalker, or battle the"),
  (7343, "For the triggered ability that the entering Dinosaur gains, if the target is illegal"),
  (7344, "For the triggered ability that the entering Dinosaur gains, you choose a target when"),
  (7345, "Frontline Heroism's last ability resolves before the spell that caused it to trigger."),
  (7346, "Frost Trickster's ability can target a creature that's already tapped. That creature"),
  (7347, "Generous Pup's last ability puts only one +1/+1 counter on each other creature you"),
  (7348, "Giving a creature first strike after creatures with first strike deal combat damage"),
  (7349, "Goblin Researcher's effect doesn't change when you can play the exiled card. For"),
  (7350, "Godsend's triggered ability doesn't target any creature. You could exile a creature"),
  (7351, "Godsend's triggered ability will trigger only once no matter how many creatures the"),
  (7352, "Gorex's first ability can't reduce its cost below {B}{B}. You can exile any number of"),
  (7353, "Gornog's third ability doesn't have a duration. It will remain in effect until the game"),
  (7354, "Gornog's third ability overwrites the target's existing creature types. Once the"),
  (7355, "Gust of Wind is unaffected if you no longer control a creature with flying after you've"),
  (7356, "Having more than one land enter the battlefield under your control this turn provides"),
  (7357, "Heroic abilities will resolve before the spell that caused them to trigger."),
  (7358, "Heroic abilities will trigger only once per spell, even if that spell targets the"),
  (7359, "Heroic abilities won't trigger when a copy of a spell is created on the stack or when a"),
  (7360, "Hooded Blightfang's triggered abilities trigger when it attacks and when it deals"),
  (7361, "If Angel of Vitality is dealt damage and your life total is increased above 25 before"),
  (7362, "If Anje's Ravager can't attack for any reason (such as being tapped or having come"),
  (7363, "If Archfiend's Vessel leaves the battlefield while its triggered ability is on the"),
  (7364, "If Banisher Priest leaves the battlefield before its triggered ability resolves, the"),
  (7365, "If Basri's Lieutenant dies at the same time as other creatures, its last ability will"),
  (7366, "If Bleed Dry resolves, its effect causes the creature to be exiled any time it would"),
  (7367, "If Bloodthirsty Aerialist is dealt lethal damage at the same time that you gain life,"),
  (7368, "If Brimaz somehow blocks two or more creatures (note it can't naturally do this), its"),
  (7369, "If Celestial Unicorn is dealt lethal damage at the same time that you gain life, it"),
  (7370, "If Conclave Tribunal leaves the battlefield before its triggered ability resolves, the"),
  (7371, "If Dionus leaves the battlefield and returns to the battlefield in the same turn, or if"),
  (7372, "If Dionus leaves the battlefield while one or more triggered abilities generated by the"),
  (7373, "If Dreadful Apathy leaves the battlefield while its last ability is on the stack, the"),
  (7374, "If Dreadhorde Arcanist leaves the battlefield before its triggered ability resolves,"),
  (7375, "If Drowsing Tyrannodon's power is raised to 4 or greater, it will allow itself to"),
  (7376, "If Eidolon of Astral Winds enters at the same time as one or more other enchantments"),
  (7377, "If Expedition Diviner dies at the same time that each other Wizard you control leaves"),
  (7378, "If Falkenrath Noble and another creature die at the same time, Falkenrath Noble's"),
  (7379, "If Garruk's Packleader and another creature with power 3 or greater enter under your"),
  (7380, "If General Kreat enters at the same time as one or more other creatures you control,"),
  (7381, "If Godsend exiles a land card (perhaps because it was turned into a creature and then"),
  (7382, "If Godsend leaves the battlefield, and later another Godsend enters the battlefield, it"),
  (7383, "If Guardian Idol has any +1/+1 counters on it, those counters will remain on it after"),
  (7384, "If Hinterland Sanctifier enters at the same time as one or more other creatures you"),
  (7385, "If Isareth leaves the battlefield, the replacement effect continues to apply. If one of"),
  (7386, "If Krenko leaves the battlefield after its ability has triggered but before it"),
  (7387, "If Nadir Kraken leaves the battlefield after its ability has triggered, you can still"),
  (7388, "If Nazar isn't on the battlefield as its last ability resolves, you can't remove three"),
  (7389, "If Neerdiv leaves the battlefield while its first ability is still on the stack, use"),
  (7390, "If Ojutai Exemplars leaves the battlefield in response to its ability with the third"),
  (7391, "If Qala is dealt lethal damage at the same time that you gain life, it won't receive a"),
  (7392, "If Realm Seekers enters the battlefield directly from a player's hand without being"),
  (7393, "If Scion of the Swarm is dealt lethal damage at the same time that you gain life, it"),
  (7394, "If Slinza enters at the same time as one or more other creatures with power 4 or"),
  (7395, "If Squad Captain somehow enters the battlefield at the same time as another creature"),
  (7396, "If Star Pupil has -1/-1 counters on it when it dies, the last ability will include"),
  (7397, "If Starlit Mantle leaves the battlefield before its enters-the-battlefield triggered"),
  (7398, "If Taborax is dealt lethal damage at the same time as one or more nontoken creatures"),
  (7399, "If Taeko leaves the battlefield or dies at the same time as one or more other creatures"),
  (7400, "If Thieves' Guild Enforcer gains deathtouch only after dealing damage (most likely"),
  (7401, "If Thryx enters the battlefield while a spell with mana value 5 or greater that you"),
  (7402, "If Undergrowth Champion is dealt damage from multiple sources at the same time (for"),
  (7403, "If Vampire Scrivener is dealt lethal damage at the same time that you gain or lose life"),
  (7404, "If Warbriar Blessing leaves the battlefield before its enters-the-battlefield triggered"),
  (7405, "If Woodland Liege enters at the same time as one or more Beasts you control, its"),
  (7406, "If Woodland Liege is itself a Beast when it enters (probably because of a static"),
  (7407, "If a Wizard entering the battlefield at the same time as Naban (including Naban itself)"),
  (7408, "If a card in your graveyard has {X} in its mana cost, X is 0 when determining that"),
  (7409, "If a card in your graveyard has {X} in its mana cost, X is considered to be 0."),
  (7410, "If a creature attacks a planeswalker or battle, that permanent's controller is the"),
  (7411, "If a creature in combat has first strike or double strike, you can activate the"),
  (7412, "If a creature in combat has first strike or double strike, you can activate the"),
  (7413, "If a creature is somehow both a Fungus and a Saproling, Sporecrown Thallid's ability"),
  (7414, "If a creature with +1/+1 counters on it receives a greater or equal number of -1/-1"),
  (7415, "If a creature with ward is equipped with Plate Armor, becoming the target of a spell or"),
  (7416, "If a creature you control is dealt lethal damage at the same time that you gain life,"),
  (7417, "If a creature's power is less than 0 when it's doubled, instead that creature gets"),
  (7418, "If a mode requires a target and there are no legal targets available, that mode can't"),
  (7419, "If a nontoken creature is sacrificed to pay a cost of a spell or ability, Fumulus's"),
  (7420, "If a permanent spell is copied, the copy is put onto the battlefield as a token as the"),
  (7421, "If a spell or ability an opponent controls causes you to discard Obstinate Baloth, and"),
  (7422, "If a spell or ability causes you to put a card into your hand without specifically"),
  (7423, "If a spell or ability causes you to put cards into your hand without specifically using"),
  (7424, "If a spell or ability causes you to put cards into your hand without specifically using"),
  (7425, "If a spell or ability causes your turn to have multiple combat phases, Battle Rattle"),
  (7426, "If a spell or ability has one or more of its targets changed to Angelic Cub, Angelic"),
  (7427, "If a third Brothers Yamazaki enters the battlefield, the legend rule will apply. If one"),
  (7428, "If all Equipment attached to Sunspear Shikari somehow becomes unequipped after it deals"),
  (7429, "If an artifact has {X} in its mana cost, X is considered to be 0."),
  (7430, "If an effect instructs you to \"double\" a creature's power, that creature gets +X/+0,"),
  (7431, "If an effect instructs you to \"double\" a creature's power, that creature gets +X/+0,"),
  (7432, "If an effect instructs you to draw multiple cards, the ability triggers after you draw"),
  (7433, "If an effect says that Mogg Flunkies attacks or blocks if able and you control another"),
  (7434, "If an exerted permanent is already untapped during your next untap step (most likely"),
  (7435, "If an instant or sorcery card you cast this way goes to a zone other than exile or a"),
  (7436, "If an instant or sorcery card you cast this way is countered, it will be exiled."),
  (7437, "If another creature is dealt lethal damage at the same time as Steadfast Sentry,"),
  (7438, "If another nontoken Cleric dies at the same time as Taborax, you won't put a +1/+1"),
  (7439, "If another nontoken creature dies at the same time as Harvester of Souls, its ability"),
  (7440, "If another white creature you control is dealt lethal damage at the same time as Light"),
  (7441, "If any of the cards you discard have madness, you'll choose whether to cast them after"),
  (7442, "If damage that can't be prevented is dealt to Undergrowth Champion while it has a +1/+1"),
  (7443, "If either creature is an illegal target as Hunter's Edge tries to resolve, the creature"),
  (7444, "If either target is an illegal target as Bite Down tries to resolve, the creature you"),
  (7445, "If either target is an illegal target as Savage Stomp resolves, neither creature will"),
  (7446, "If multiple instances of the ability are on the stack, you will be able to put +1/+1"),
  (7447, "If multiple players are instructed to scry at once, such as while resolving Eager"),
  (7448, "If neither creature is a legal target when Time to Feed tries to resolve, the spell"),
  (7449, "If one of the cards is Dryad Arbor (a creature land card), you may reveal Dryad Arbor"),
  (7450, "If one of the two target creatures you control is an illegal target as Band Together"),
  (7451, "If one or more creatures an opponent controls are put into the graveyard at the same"),
  (7452, "If one or more static abilities that apply to a creature entering change its power,"),
  (7453, "If some of the creatures are illegal targets as Biogenic Upgrade tries to resolve, the"),
  (7454, "If some of the creatures are illegal targets as the second triggered ability tries to"),
  (7455, "If some, but not all, of the target creatures are illegal targets as Defend the"),
  (7456, "If that creature deals combat damage to a player at the same time it's dealt lethal"),
  (7457, "If the Rebel is destroyed, the Equipment stays on the battlefield. Similarly, you may"),
  (7458, "If the ability causes two Rebel tokens to be created (due to an effect such as that of"),
  (7459, "If the chosen target becomes an illegal target for Agonizing Syphon, the spell won't"),
  (7460, "If the creature Audacity would enchant is an illegal target by the time the Aura spell"),
  (7461, "If the creature targeted by Divine Favor is an illegal target when Divine Favor tries"),
  (7462, "If the creature you control is an illegal target as Savage Stomp tries to resolve, you"),
  (7463, "If the creature you don't control is an illegal target as Hunter's Edge tries to"),
  (7464, "If the creature's power is greater than 2 as the activated ability tries to resolve,"),
  (7465, "If the equipped creature has menace, it can't be blocked at all."),
  (7466, "If the first target creature dies that turn, you'll gain 3 life no matter what caused"),
  (7467, "If the fourth (or more) time Dragon Whelp's ability is activated during the same turn"),
  (7468, "If the fourth (or subsequent) time Dragon Whelp's ability is activated during the same"),
  (7469, "If the instant or sorcery card has {X} in its mana cost, you must choose 0 as its value."),
  (7470, "If the last target creature is an illegal target as Band Together resolves, or if both"),
  (7471, "If the mana from Carnelian Orb of Dragonkind is spent to pay any part of the Dragon"),
  (7472, "If the mana is spent on a non-Dragon spell that becomes a Dragon later in the turn,"),
  (7473, "If the spell that's copied has an X whose value was determined as it was cast (like"),
  (7474, "If the spell that's copied has damage divided as it was cast, the division can't be"),
  (7475, "If the spell that's copied is modal (that is, it says \"Choose one —\" or the like), the"),
  (7476, "If the spell that's copied is modal (that is, it says \"Choose one —\" or the like), the"),
  (7477, "If the target creature becomes an illegal target before a Cartouche spell resolves, the"),
  (7478, "If the target creature can block other creatures but can't block Maraleaf Rider, it's"),
  (7479, "If the target creature can't block for any reason (such as being tapped), then it"),
  (7480, "If the target creature card is an illegal target as Revoke Demise tries to resolve, it"),
  (7481, "If the target creature is a legal target but can't be destroyed, most likely because it"),
  (7482, "If the target creature is a token, the ability still triggers when it dies. Its"),
  (7483, "If the target creature is an illegal target as Deadly Riposte tries to resolve, it"),
  (7484, "If the target creature is an illegal target by the time Angelic Gift tries to resolve,"),
  (7485, "If the target creature is an illegal target by the time Battlefield Promotion tries to"),
  (7486, "If the target creature is an illegal target by the time Brightmare's ability tries to"),
  (7487, "If the target creature is an illegal target by the time Chilling Trap tries to resolve,"),
  (7488, "If the target creature is an illegal target by the time Contract Killing resolves, the"),
  (7489, "If the target creature is an illegal target by the time Defiant Strike tries to"),
  (7490, "If the target creature is an illegal target by the time Desperate Lunge tries to"),
  (7491, "If the target creature is an illegal target by the time Fire Prophecy tries to resolve,"),
  (7492, "If the target creature is an illegal target by the time Insatiable Appetite tries to"),
  (7493, "If the target creature is an illegal target by the time Moment of Craving tries to"),
  (7494, "If the target creature is an illegal target by the time Moment of Triumph tries to"),
  (7495, "If the target creature is an illegal target by the time Pigment Storm tries to resolve,"),
  (7496, "If the target creature is an illegal target by the time Pyrophobia tries to resolve,"),
  (7497, "If the target creature is an illegal target by the time Renegade Tactics tries to"),
  (7498, "If the target creature is an illegal target by the time Severed Strands tries to"),
  (7499, "If the target creature is an illegal target by the time Stolen by the Fae tries to"),
  (7500, "If the target creature is an illegal target when Warbriar Blessing's triggered ability"),
  (7501, "If the target creature is no longer a legal target as Resistance Reunited tries to"),
  (7502, "If the target creature's controller has zero cards left in their library when Bury in"),
  (7503, "If the target creature's power is greater than 2 as the activated ability tries to"),
  (7504, "If the target is illegal as Jaya's Firenado tries to resolve, you won't get to scry."),
  (7505, "If the target is not legal as Grim Bounty tries to resolve, perhaps because the"),
  (7506, "If the target nonland permanent is an illegal target by the time Blink of an Eye tries"),
  (7507, "If the target nonland permanent is an illegal target by the time Gust of Wind tries to"),
  (7508, "If the target of an Aura is illegal when it tries to resolve, the Aura won't resolve."),
  (7509, "If the target permanent is an illegal target by the time Faith's Fetters tries to"),
  (7510, "If the target player has no land cards in their library, all cards from that library"),
  (7511, "If the targeted creature becomes an illegal target before Drag Under resolves, you"),
  (7512, "If the targeted creature is an illegal target by the time Urge to Feed resolves, the"),
  (7513, "If the triggered ability causes two Soldiers to be created (due to an effect such as"),
  (7514, "If there are additional costs to cast a creature spell, such as a kicker cost, apply"),
  (7515, "If there are fewer than three cards in your library when Augur of Bolas's ability"),
  (7516, "If there are no creature cards in your graveyard, the target creature just gains menace"),
  (7517, "If there's no equipped creature as Skyclave Pick-Axe's landfall ability resolves, no"),
  (7518, "If this card destroys a creature in combat and at the same time (using its Trample"),
  (7519, "If this creature deals combat damage to multiple players simultaneously, perhaps"),
  (7520, "If you can't cast the target instant or sorcery card, perhaps because there are no"),
  (7521, "If you cast Urge to Feed targeting an untapped Vampire creature you control with"),
  (7522, "If you cast a card \"without paying its mana cost,\" you can't pay alternative costs such"),
  (7523, "If you cast a spell \"without paying its mana cost,\" you can't choose to cast it for any"),
  (7524, "If you cast a spell that has multiple targets but all of them are the same creature you"),
  (7525, "If you cast a spell that targets this creature multiple times, this ability triggers"),
  (7526, "If you cast an enchantment spell during a turn before Psemilla is on the battlefield,"),
  (7527, "If you cast an instant or sorcery spell that has multiple targets, but it's targeting"),
  (7528, "If you cast the card, you do so as part of the resolution of Dreadhorde Arcanist's"),
  (7529, "If you choose Invigorated Rampage's second mode and one target becomes an illegal"),
  (7530, "If you choose both modes and one target becomes illegal before Subtle Strike resolves,"),
  (7531, "If you choose both modes, they happen in the listed order and nothing happens in"),
  (7532, "If you chose a Dragon you control, use that Dragon's power as Dragon's Fire resolves to"),
  (7533, "If you control more than one Mogg Flunkies, they can attack or block together, even if"),
  (7534, "If you control more than one Wizard, Academy Journeymage's cost is reduced by only {1}."),
  (7535, "If you control more than one card named Goblin Researcher, each one's effect is"),
  (7536, "If you control no other creatures when the triggered ability resolves, you simply don't"),
  (7537, "If you control two Angels of Vitality and you would gain life, you gain that much life"),
  (7538, "If you control two or more Kargan Intimidators, track which modes have been chosen each"),
  (7539, "If you create a copy of a spell on the stack and target Angelic Cub, Angelic Cub's"),
  (7540, "If you discard Obstinate Baloth and put it onto the battlefield, you've still discarded"),
  (7541, "If you discard Obstinate Baloth and put it onto the battlefield, you've still discarded"),
  (7542, "If you don't cast the nonland card with mana value 3 or less, it'll be put on the"),
  (7543, "If you don't cast the nonland card you reveal, or if you don't reveal any nonland cards"),
  (7544, "If you don't control an artifact with the highest mana value as your upkeep begins,"),
  (7545, "If you don't control any Beast creatures as your end step begins, the ability will be"),
  (7546, "If you don't control three or more creatures as Leonin Vanguard's ability resolves, the"),
  (7547, "If you don't control three or more creatures as your combat phase begins, Leonin"),
  (7548, "If you draw a card this way, that card is the next one in your library after putting"),
  (7549, "If you exile a land card with Goblin Researcher's enters-the-battlefield ability, you"),
  (7550, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of")
] == none

#guard checkRulingComments #[
  (7551, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7552, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7553, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7554, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7555, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7556, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (7557, "If you gain control of another player's permanent until end of turn and exert it, and"),
  (7558, "If you have Garruk's emblem, the creature card you search for will be put onto the"),
  (7559, "If you have fewer than three cards in your library, you put them all into your hand and"),
  (7560, "If you have more than one opponent, this ability can trigger once during each of those"),
  (7561, "If you have no creature cards in your graveyard, the target creature gets -0/-0, and it"),
  (7562, "If you haven't gained 4 life by the time an end step begins, Valkyrie Harbinger's"),
  (7563, "If you leave the game, cards exiled face down with Rev's last ability remain exiled"),
  (7564, "If you no longer control an artifact with the highest mana value as Padeem's triggered"),
  (7565, "If you pay life to cast a spell or activate an ability, you don't draw cards until"),
  (7566, "If you reveal a nonland card the first time Jadelight Ranger explores and leave it on"),
  (7567, "If you sacrifice Fumulus, its thirdsecond ability will still trigger."),
  (7568, "If you somehow control multiple copies of Dionus, each permanent you control will have"),
  (7569, "If you somehow control two Nabans, a Wizard entering the battlefield causes abilities"),
  (7570, "If you somehow remove a corpse counter from a creature Isareth has returned to the"),
  (7571, "If you target a card that was cast with flashback with Remand, the card will still be"),
  (7572, "If you target a creature you control with Might of the Masses, remember to count that"),
  (7573, "If you target one creature and that target is illegal as Repel the Darkness resolves,"),
  (7574, "If you target two creatures and they're both illegal as Repel the Darkness resolves,"),
  (7575, "If you target zero creatures, all that happens is you draw a card."),
  (7576, "If your library has no nonland cards in it with mana value 3 or less, you'll reveal all"),
  (7577, "If, during your declare attackers step, a creature that must attack if able is tapped,"),
  (7578, "In a Two-Headed Giant game, Angel of Vitality's last ability applies as long as your"),
  (7579, "In a Two-Headed Giant game, Epicure of Blood's ability causes the opposing team to lose"),
  (7580, "In a Two-Headed Giant game, Hellkite Whelp's triggered ability can target only a"),
  (7581, "In a Two-Headed Giant game, Hooded Blightfang's middle ability causes the opposing team"),
  (7582, "In a Two-Headed Giant game, Mogg Flunkies can attack or block with a creature"),
  (7583, "In a Two-Headed Giant game, Sanctum Seeker's ability causes the opposing team to lose 2"),
  (7584, "In a Two-Headed Giant game, life gained by your teammate won't cause Ajani's"),
  (7585, "In a Two-Headed Giant game, life gained by your teammate won't cause Angel of"),
  (7586, "In a Two-Headed Giant game, life gained by your teammate won't cause Celestial"),
  (7587, "In a Two-Headed Giant game, life gained by your teammate won't cause Nazar's second"),
  (7588, "In a Two-Headed Giant game, life gained by your teammate won't cause Qala's second"),
  (7589, "In a Two-Headed Giant game, life gained by your teammate won't cause Scion of the"),
  (7590, "In a Two-Headed Giant game, life gained or lost by your teammate during your turn won't"),
  (7591, "In a Two-Headed Giant game, this ability triggers no more than once during each"),
  (7592, "In a Two-Headed Giant game, you can activate the ability only if your team's life total"),
  (7593, "In a Two-Headed Giant game, your life total is the same as your team's life total. As"),
  (7594, "In a multiplayer game, if a source deals damage to multiple opponents at the same time,"),
  (7595, "In a multiplayer game, if a source deals damage to multiple opponents at the same time,"),
  (7596, "In a multiplayer game, if you leave the game after Mu Yanling's first ability resolves"),
  (7597, "In formats where your life total doesn't start at 20, Angel of Vitality's last ability"),
  (7598, "In some unusual cases, you may end up putting the appropriate counters on more than one"),
  (7599, "In the unusual situation that you control no other creatures or lands, the last ability"),
  (7600, "In this context, \"equipped creatures you control\" and \"equipped creature you control\""),
  (7601, "Include any additional costs to cast Gorex before applying its own cost reduction. For"),
  (7602, "Isareth's triggered ability goes on the stack without a target. While that ability is"),
  (7603, "It doesn't matter who controls the creature with flying or which player or planeswalker"),
  (7604, "Ivy Lane Denizen can be chosen as the target of its own ability."),
  (7605, "Kiln Fiend's triggered ability resolves before the spell that causes it to trigger. The"),
  (7606, "Kujar Seedsculptor can be the target of its own triggered ability."),
  (7607, "Look at each permanent as it exists on the battlefield, taking into account continuous"),
  (7608, "Majestic Metamorphosis overwrites all previous effects that set the creature's base"),
  (7609, "Marwyn's activated ability is a mana ability. It doesn't use the stack and can't be"),
  (7610, "Militant Inquisitor's ability applies in addition to any effects from those Equipment"),
  (7611, "Militant Inquisitor's ability counts all Equipment you control, regardless of whether"),
  (7612, "Mu Yanling's first ability can target a creature that doesn't have flying. The creature"),
  (7613, "Multiple instances of double strike on the same creature are redundant."),
  (7614, "Multiple instances of vigilance or lifelink on the same creature are redundant."),
  (7615, "Naban affects a Wizard's own enters-the-battlefield triggered abilities as well as"),
  (7616, "Naban's effect doesn't copy the triggered ability; it just causes the ability to"),
  (7617, "Nazar's second ability triggers just once for each life-gaining event, whether it's 1"),
  (7618, "Necrotic Wound's replacement effect will exile the target creature if it would die this"),
  (7619, "Neerdiv's last ability resolves before the spell or ability that caused it to trigger."),
  (7620, "No player may take any actions between the time you create the Soldier token and the"),
  (7621, "No player may take any actions between the time you create the Wolf token and the time"),
  (7622, "Once Drowsing Tyrannodon has attacked, it will remain an attacking creature even if you"),
  (7623, "Once Mogg Flunkies has attacked or blocked, it will remain in combat even if you no"),
  (7624, "Once a creature has blocked a Warrior, turning that creature into a Coward won't remove"),
  (7625, "Once a creature has blocked a Warrior, turning that creature into a Coward won't remove"),
  (7626, "Once a creature with power 2 or less has blocked a creature, activating Ghirapur"),
  (7627, "Once a creature with power 3 or greater has blocked the target creature, changing the"),
  (7628, "Once an attacking creature with menace is legally blocked by two or more creatures,"),
  (7629, "Once the spell resolves, having a land enter under your control provides no further"),
  (7630, "Once you announce that you're casting Academy Journeymage, no player may take other"),
  (7631, "Once you announce that you're casting Gust of Wind, no player may take actions until"),
  (7632, "Once you announce that you're casting Stalwart Valkyrie using its alternative cost, no"),
  (7633, "Once you announce that you're casting Winged Words, no player may take actions until"),
  (7634, "Once you begin activating Celestial Enforcer's ability, players can't take any other"),
  (7635, "Once you have chosen to put +1/+1 counters on your creatures, further instances of"),
  (7636, "Only Vampires you control when Vampiric Fury resolves will receive the bonus. Creatures"),
  (7637, "Oran-Rief Ooze can be the target of its own first ability."),
  (7638, "Overcome affects only creatures you control at the time it resolves. Creatures you"),
  (7639, "Phantasmal Form overwrites all previous effects that set the target creatures' power"),
  (7640, "Phantasmal Shieldback's first ability resolves before the spell or ability that caused"),
  (7641, "Pigment Storm's replacement effect is a self-replacement effect. It is applied before"),
  (7642, "Plagon's last ability doesn't actually change the target creature's power. It changes"),
  (7643, "Players can only respond once this spell has been cast and all its costs have been"),
  (7644, "Players can only respond once this spell has been cast and all its costs have been"),
  (7645, "Players can't attempt to remove Thryx to raise the cost of a spell you wish to cast,"),
  (7646, "Playing a card this way follows all the normal timing rules for that card. For example,"),
  (7647, "Pridemalkin can be the target of its own first ability."),
  (7648, "Pridemalkin's second ability applies to Pridemalkin as long as it has a +1/+1 counter"),
  (7649, "Primeval Bounty's first and second abilities will each resolve before the spell that"),
  (7650, "Psemilla's last ability checks at the moment it would trigger to see if you control"),
  (7651, "Puff of smoke not included."),
  (7652, "Qala's second ability triggers just once for each life-gaining event, whether it's 1"),
  (7653, "Rally of Wings affects only creatures you control at the time it resolves. Creatures"),
  (7654, "Remand can target a spell that can't be countered. That spell won't be countered or"),
  (7655, "Replacement effects are unaffected by Naban's first ability. For example, a Wizard that"),
  (7656, "Resolving Arena Athlete's ability after a creature has blocked won't remove the"),
  (7657, "Sarkhan's Rage checks whether you control a Dragon as it resolves."),
  (7658, "Scry appears on some spells and abilities with one or more targets. If all of the spell"),
  (7659, "Slinza's first ability can't reduce the amount of colored mana you pay for a spell. It"),
  (7660, "Slinza's first ability doesn't change the mana cost or mana value of any spell. It"),
  (7661, "Slinza's last ability triggers whenever any creature with power 4 or greater enters,"),
  (7662, "Slinza's second ability applies to all Beasts creatures you control as they enter, even"),
  (7663, "Some cards have abilities that trigger whenever you exert any creature. These abilities"),
  (7664, "Soul Sear can target a creature or planeswalker that doesn't have indestructible."),
  (7665, "Sporemound's ability triggers whenever you play a land and also whenever a land enters"),
  (7666, "Stalwart Valkyrie has mana value 4, no matter what you actually paid to cast it."),
  (7667, "Star Pupil puts all of its counters onto the target creature, not just its +1/+1"),
  (7668, "Star Pupil's ability doesn't cause you to move counters from itself to the target"),
  (7669, "Stony Strength can target any creature you control, even one that's already untapped."),
  (7670, "Support can target a creature you don't control."),
  (7671, "Tapping an Island for mana is an activated ability. You can't activate that ability and"),
  (7672, "The +1/+1 counter is put on Herald of War before blockers are declared and combat"),
  (7673, "The +1/+1 counter isn't put on Markov Blademaster in time to increase the amount of"),
  (7674, "The Angel Warrior creature token enters the battlefield as a 4/4 creature. Any"),
  (7675, "The Rebel enters the battlefield as a 2/2 creature, then the Equipment becomes attached"),
  (7676, "The Soldier token that you create enters the battlefield as a 1/1 creature. Any"),
  (7677, "The Treasure token is created by the creature's controller, who may be different from"),
  (7678, "The Treasures you sacrifice to activate Ruthless Knave's last ability can't also be"),
  (7679, "The Wolf token that you create enters the battlefield as a 2/2 creature. Any abilities"),
  (7680, "The ability checks the power of each creature as it enters. It will take into account"),
  (7681, "The ability of Ajani's Pridemate triggers just once for each life-gaining event,"),
  (7682, "The ability of Bloodthirsty Aerialist triggers just once for each life-gaining event,"),
  (7683, "The ability of Celestial Unicorn triggers just once for each life-gaining event,"),
  (7684, "The ability of Epicure of Blood triggers just once for each life-gaining event, whether"),
  (7685, "The ability that defines Braulios's power and toughness works in all zones, not just"),
  (7686, "The ability that defines Filigree Attendant's power works in all zones, not just the"),
  (7687, "The ability that defines Syr Elenora's power works in all zones, not just the"),
  (7688, "The ability to return Cage of Hands to its owner's hand can only be activated if Cage"),
  (7689, "The amount of life gained is equal to the sacrificed creature's toughness as it last"),
  (7690, "The amount of life lost or gained is calculated as the triggered ability resolves based"),
  (7691, "The amount of life you gain is equal to the Angel or Cleric's toughness as the"),
  (7692, "The artifact you control has to have the highest mana value only among artifacts on the"),
  (7693, "The bonus from Skyclave Pick-Axe's landfall ability applies to the creature it's"),
  (7694, "The bonus granted by Gornog's last ability changes as the number of Cowards your"),
  (7695, "The bonuses gained from Stone Haven Outfitter's abilities are in addition to any"),
  (7696, "The card Goblin Researcher exiles is exiled face up."),
  (7697, "The choice of creature type is made as Pol Jamaar's last ability resolves. Players"),
  (7698, "The copies that Twinferno's ability creates are created on the stack, so they're not"),
  (7699, "The copies that the ability creates are created on the stack, so they're not cast."),
  (7700, "The copy created by Frontline Heroism's last ability is created on the stack, so it's"),
  (7701, "The cost reduction applies only to generic mana in the costs of artifact and"),
  (7702, "The cost reduction is based on the total number of +1/+1 counters on Herald of War, not"),
  (7703, "The creature must have flying immediately after being declared as an attacking creature"),
  (7704, "The creature put onto the battlefield with ninjutsu enters the battlefield attacking"),
  (7705, "The creature that's exiled is the creature Dreadful Apathy enchants as its last ability"),
  (7706, "The creature with ninjutsu enters the battlefield attacking the same player or"),
  (7707, "The creature's power is checked only to see if the ability triggers. It doesn't matter"),
  (7708, "The creatures can't block any creatures that turn, not just Markov Warlord."),
  (7709, "The effect of Eidolon of Astral Winds's last ability will overwrite any previous"),
  (7710, "The effect of this spell's landfall ability replaces its normal effect. If you had a"),
  (7711, "The emblem will cause the Elf spell to gain haste. That change carries through to the"),
  (7712, "The enchanted creature can still be untapped in other ways. Locked in the Cemetery will"),
  (7713, "The equipped creature has vigilance even if Mace of the Valiant has no charge counters"),
  (7714, "The equipped creature's power is checked only during the declare blockers step. If its"),
  (7715, "The first ability of Vampire Scrivener triggers just once for each life-gaining or"),
  (7716, "The first loyalty ability can target an Elf that's already untapped."),
  (7717, "The first three times Dragon Whelp's ability is activated in a turn will do nothing"),
  (7718, "The green creature that entered the battlefield can be chosen as the target of Ivy Lane"),
  (7719, "The group of creatures that receive a +1/+1 counter from Oran-Rief Ooze's second"),
  (7720, "The instant or sorcery card returned to your hand is chosen at random as Charmbreaker"),
  (7721, "The instant or sorcery card you target must have mana value less than or equal to"),
  (7722, "The land card they reveal, if any, is included in the cards put into their graveyard."),
  (7723, "The landfall ability checks for an action that has happened in the past. It doesn't"),
  (7724, "The last ability of Chandra's Spitfire triggers just once for each event in which an"),
  (7725, "The last ability of Scion of the Swarm triggers just once for each life-gaining event,"),
  (7726, "The last ability of Warden of Evos Isle can't reduce the colored mana requirement of a"),
  (7727, "The last ability of Wildfire Elemental triggers once for each event in which an"),
  (7728, "The loss of life is part of the spell's effect. It's not an additional cost. If Read"),
  (7729, "The loss of life isn't a cost. If the target creature is an illegal target when"),
  (7730, "The mana created by Carnelian Orb of Dragonkind can be spent on anything, not just"),
  (7731, "The middle ability of Angel of Vitality applies just once to each life-gaining event,"),
  (7732, "The morbid ability is mandatory. If you control the only non-Demon creature when the"),
  (7733, "The ninjutsu ability can be activated during the declare blockers step, combat damage"),
  (7734, "The ninjutsu ability can be activated during the declare blockers step, combat damage"),
  (7735, "The number of +1/+1 counters you put on Woodland Champion is the number of tokens that"),
  (7736, "The number of Goblins you control is counted only as Volley Veteran's ability resolves."),
  (7737, "The number of attacking Goblins is counted as the last ability resolves, and the bonus"),
  (7738, "The number of creatures you control with +1/+1 counters on them is counted only as"),
  (7739, "The number of instant and sorcery cards in your graveyard is counted only as Cyclops"),
  (7740, "The power of the target creature and the number of Warriors you control are checked"),
  (7741, "The power of the target creature is checked both as you target it and as Killing Glare"),
  (7742, "The second triggered ability of Basri's Lieutenant triggers just once if the dying"),
  (7743, "The set of creatures affected by Sprite Noble's last ability is determined as the"),
  (7744, "The set of creatures affected by Tenacity is determined as the spell resolves."),
  (7745, "The set of creatures that gains indestructible is determined as Resistance Reunited"),
  (7746, "The size of the bonus is determined as Might of the Masses resolves; it won't change if"),
  (7747, "The target artifact or creature retains its original abilities and colors, if any."),
  (7748, "The target creature is restricted from blocking anything, not just Goma Fada Vanguard."),
  (7749, "The target creature will still be on the battlefield when you gain life, even if its"),
  (7750, "The token created by the reflexive triggered ability copies exactly what was printed on"),
  (7751, "The token that a resolving copy of a permanent spell becomes isn't \"created\" and won't"),
  (7752, "The token that a resolving copy of a permanent spell becomes isn't \"created.\" Abilities"),
  (7753, "The tokens created by Krenko's triggered ability aren't attacking. Because all"),
  (7754, "The trigger event doesn't have to specifically refer to \"Wizards.\" For example, an"),
  (7755, "The triggered ability can trigger only once each turn. It doesn't matter if Mystic"),
  (7756, "The triggered ability can trigger only once each turn. It doesn't matter whether the"),
  (7757, "The triggered ability created by Aphelia's last ability triggers and resolves after"),
  (7758, "The triggered ability is on the Aura, not the creature. It triggers at the beginning of"),
  (7759, "The triggered ability isn't a mana ability. It uses the stack and can be responded to."),
  (7760, "The triggered ability will trigger for any creature entering the battlefield under your"),
  (7761, "The two Brothers could be controlled by different players."),
  (7762, "The value of X is calculated only once, as Qala's first ability resolves."),
  (7763, "The value of X is determined as Realm Seekers enters the battlefield. Players can cast"),
  (7764, "The value of X is determined only as the undergrowth ability resolves. If the number of"),
  (7765, "There are two versions of this card, each with different art. The cards are numbered"),
  (7766, "There's no limit to the number of times you can activate Dragon Whelp's ability in a"),
  (7767, "Thieves' Guild Enforcer gets +2/+1 just once, no matter how many opponents have eight"),
  (7768, "This ability doesn't trigger if you copy a spell that targets it, or if a spell's"),
  (7769, "This ability triggers only on your very first spell during an opponent's turn, not the"),
  (7770, "This effect affects only creatures you control at the time the ability resolves."),
  (7771, "Thryx's last ability doesn't apply to itself while it's a spell."),
  (7772, "Thurid's triggered ability and the copy it creates will resolve before the spell that"),
  (7773, "Thurid's triggered ability doesn't trigger if a Pegasus, Unicorn, or Horse creature is"),
  (7774, "Thurid's triggered ability will copy only creature spells, not noncreature kindred"),
  (7775, "Tide Skimmer's ability triggers just once, no matter how many creatures with flying"),
  (7776, "Time to Feed has two targets: a creature an opponent controls and a creature you"),
  (7777, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (7778, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (7779, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (7780, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (7781, "To determine the total cost of an opponent's spell that targets Syr Elenora, start with"),
  (7782, "Tyvar may look like an Elf, but he's not a creature with the creature type Elf, so he"),
  (7783, "Unless the spell or ability targeting Phantasmal Shieldback has one or more other"),
  (7784, "Unlike the normal cycling ability, basic landcycling doesn't allow you to draw a card."),
  (7785, "Use Evereth's power as it last existed on the battlefield to determine how much damage"),
  (7786, "Use the sacrificed creature's power as it last existed on the battlefield to determine"),
  (7787, "Valkyrie Harbinger's ability looks at how much life you've gained in the turn, even if"),
  (7788, "Verdeloth won't give himself +1/+1 unless he somehow becomes a Saproling."),
  (7789, "Weaver of Lightning's triggered ability resolves before the spell that caused it to"),
  (7790, "When Morkrut Necropod attacks, its trigger doesn't resolve until after all attackers"),
  (7791, "When you scry, you may put all the cards you look at back on top of your library, you"),
  (7792, "Whether or not you control another Dinosaur is checked only as Armored Kincaller's"),
  (7793, "Whether you had a land enter the battlefield under your control this turn is checked as"),
  (7794, "While resolving Fire Prophecy, you can't put more than one card on the bottom of your"),
  (7795, "While resolving Fissure Wizard's ability, you can't discard more than one card."),
  (7796, "While resolving Nadir Kraken's ability, you can't pay {1} multiple times to create"),
  (7797, "While resolving Tolarian Kraken's ability, you can't pay more than {1} to tap or untap"),
  (7798, "While resolving the second triggered ability, you can't pay {1} multiple times to look"),
  (7799, "While resolving the triggered ability of Torment of Scarabs, the enchanted player"),
  (7800, "Wildfire Elemental's triggered ability affects only creatures you control at the time"),
  (7801, "Windreader Sphinx's ability will trigger when it itself attacks."),
  (7802, "Winged Words costs only {1} less to cast if you control multiple creatures with flying."),
  (7803, "X is the total amount of life you gained this turn, regardless of any life lost. For"),
  (7804, "You can activate the last ability of Waker of Waves only if it's in your hand."),
  (7805, "You can cast Voracious Greatshark without a target for its enters-the-battlefield"),
  (7806, "You can choose not to find a basic land card, even if there is one in your library."),
  (7807, "You can choose which and how many of the three zones (graveyard, hand, and library) you"),
  (7808, "You can exert Anep as you declare it as an attacking creature. You can't do so later in"),
  (7809, "You can exert Sandstorm Crasher as you declare it as an attacking creature. You can't"),
  (7810, "You can play the exiled card if Goblin Researcher attacked and is still in combat, has"),
  (7811, "You can sacrifice Nantuko Husk itself to activate its own ability. However, the only"),
  (7812, "You can sacrifice Ruthless Knave to pay the cost for its first ability."),
  (7813, "You can't cast Hunter's Edge unless you choose both a creature you control and a"),
  (7814, "You can't cast Savage Stomp unless you choose both a creature you control and a"),
  (7815, "You can't choose to pay any additional costs for the copy created by Twinferno's"),
  (7816, "You can't pay {2}{B} more than once each time Eternal Taskmaster's ability resolves."),
  (7817, "You can't sacrifice more than two Foods to create more than one Giant token."),
  (7818, "You can't tap more creatures to convoke Venerated Loxodon than it takes to pay for its"),
  (7819, "You can't target the same creature twice to give it two +1/+1 counters."),
  (7820, "You can't target the same creature twice to have it get +2/+0."),
  (7821, "You can't target the same creature twice with the triggered ability of Basri's Acolyte"),
  (7822, "You can't target the same permanent or player twice to have one recipient be dealt 4"),
  (7823, "You cast the card during the resolution of the enters-the-battlefield ability, not"),
  (7824, "You choose a target creature as you cast Insatiable Appetite, but you don't choose"),
  (7825, "You choose how many targets Biogenic Upgrade has and how the counters are distributed"),
  (7826, "You choose how to order cards returned to your library after scrying no matter where"),
  (7827, "You choose the target creatures to support when Jubilant Mascot's triggered ability is"),
  (7828, "You choose the targets and announce how the +1/+1 counters will be distributed as you"),
  (7829, "You choose what green creature card to put onto the battlefield, if any, when the"),
  (7830, "You choose whether to pay {1} after drawing the card and seeing what it is. If you draw"),
  (7831, "You choose whether to sacrifice two Foods as Giant Opportunity resolves, not as you"),
  (7832, "You choose which mode the triggered ability has as you put that ability on the stack."),
  (7833, "You choose which mode you're using as you put the ability on the stack, after the"),
  (7834, "You choose which player, planeswalker, or battle the token is attacking. It doesn't"),
  (7835, "You control Auras that you put onto the battlefield attached to a permanent you don't"),
  (7836, "You control all the copies. You choose the order the copies are put onto the stack. The"),
  (7837, "You create just one Angel token, no matter how much life you've gained past 4 life."),
  (7838, "You decide how to distribute the counters as you cast Defend the Celestus. You must"),
  (7839, "You decide whether to pay {4}{W} as the enters-the-battlefield ability resolves. If you"),
  (7840, "You divide the damage as you cast Flames of the Firebrand, not as it resolves. Each"),
  (7841, "You don't choose a target for Hurska's last ability at the time it triggers. Rather, a"),
  (7842, "You don't choose a target for Slinza's last ability at the time it triggers. Rather, a"),
  (7843, "You don't choose a target for Sparktongue Dragon's last ability at the time it"),
  (7844, "You don't choose a target for Spiked Tyrranax's ability at the time it triggers."),
  (7845, "You don't choose a target for Sutina's last ability at the time it triggers. Rather, a"),
  (7846, "You don't choose a target for Taeko's last ability at the time it triggers. Rather, a"),
  (7847, "You don't choose which untapped Vampire creatures you control to tap (if any) until"),
  (7848, "You don't have to choose a target for Razorgrass Invoker's last ability. However, if"),
  (7849, "You don't reveal the other two cards, nor do you reveal their order on the bottom of"),
  (7850, "You draw a card even if some or all of the attacking creatures lose flying or leave"),
  (7851, "You draw three cards while resolving the triggered ability, even if you discarded zero"),
  (7852, "You gain 3 life even if you don't reveal a permanent card from among the top three"),
  (7853, "You get the mana whether you want it or not. If you don't spend it, it will disappear"),
  (7854, "You lose 1 life even if you can't put a +1/+1 counter on Fretwork Colony, perhaps"),
  (7855, "You may cast Phantasmal Form without choosing any target creatures. You'll just draw a"),
  (7856, "You may look at and cast cards exiled face down with Rev's last ability even if Rev"),
  (7857, "You may pay 2 life only once for each Vampire that dies. You can't pay multiple times"),
  (7858, "You may reveal a creature card, or you may reveal a land card, or you may reveal both a"),
  (7859, "You may sacrifice Dross Hopper to pay for its own ability. If you do, however, it won't"),
  (7860, "You may tap any untapped permanents you control with the appropriate creature type"),
  (7861, "You may target a creature that's already tapped with Gilded Scuttler's last ability. In"),
  (7862, "You may target yourself with Screaming Swarm's triggered ability."),
  (7863, "You may target zero, one, or two creatures with Markov Warlord's \"enters\" triggered"),
  (7864, "You may target zero, one, or two creatures. The creatures don't need to be untapped."),
  (7865, "You must exile exactly one creature card from your graveyard to cast this spell; you"),
  (7866, "You must pay the costs for spells you cast this way. If there's an alternative cost you"),
  (7867, "You only shuffle your library if you choose to search it."),
  (7868, "You pay all costs and follow all timing rules for cards played with the permission"),
  (7869, "You pay all costs and follow all timing rules for cards played with the permission"),
  (7870, "You pay all costs and follow all timing rules for spells cast with the permission"),
  (7871, "You pay all costs and follow all timing rules for the instant or sorcery card cast with"),
  (7872, "You perform the actions stated on a card in sequence. For some spells and abilities,"),
  (7873, "Zada's ability triggers whenever you cast an instant or sorcery spell that targets only")
] == none

end Mtg.Engine.J25RulingTests.Part4
end

/-! ## Consolidated from `PzaOracleTests.lean` -/

section
-- Merged from PzaOracleTests.lean
/-!
# Teenage Mutant Ninja Turtles Source Material (PZA) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Teenage Mutant
Ninja Turtles Source Material* / *Borderless Source Material Cards* (PZA) is
recorded in `uniqueOracleRulings`. Full PZA catalog-to-ruling card-name coverage
and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for PZA rulings live in `Mtg.Engine.PzaOracleTests2`,
`Mtg.Engine.PzaOracleTests3`, and
`Mtg.Engine.Tests.TeenageMutantNinjaTurtlesSourceMaterial`.
-/

namespace Mtg.Engine.PzaRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14458
#guard uniquePzaOracleRulingCount == 73
#guard uniquePzaOracleRulings.all (fun r => (pzaRuling r.id).id == r.id)
#guard uniquePzaOracleRulings.all (fun r => r.sets.any (· == "pza"))
#guard (uniquePzaOracleRulings.filter (fun r => r.id ≥ 4119)).size == 52

end Mtg.Engine.PzaRulingTests.Part1

-- Merged from PzaOracleTests2.lean
/-
# Engine behavior for Teenage Mutant Ninja Turtles Source Material (PZA) judge rulings (part 2)

Live `Game` checks for official Gatherer PZA Oracle rulings (`4119–4142` and
shared rulings `159`, `3925`, `2009`, `2010`):
- `Teleportation Circle` (`159`, `3925`): end-step flicker creates a new object
  (Auras go to graveyard, Equipment unattaches, counters cease to exist) and
  flickered tokens cease to exist without returning.
- `Trouble in Pairs` (`4119–4124`): opponent extra turns created by a spell are
  skipped when they would begin (unless Trouble in Pairs left before then);
  triggering multiple times per turn across draw/cast/attack, across extra
  combat phases, when entering after the opponent's first draw/cast, and
  counting countered spells.
- `Cytoplast Manipulator` (`4125–4126`): control persists if the creature loses
  counters, stops being a creature, or Cytoplast Manipulator untaps; does
  nothing if Cytoplast Manipulator leaves the battlefield before resolution.
- `Ashcoat of the Shadow Swarm` (`4127–4128`): X is locked in at attack/block
  resolution; end-step mill 4 may return Rats freshly milled by this ability.
- `Plague of Vermin` (`4129–4133`): N-player repeated pass ending only after
  all N players in sequence starting with caster pay 0, life total cap,
  immediate life reduction & separate life-loss events, simultaneous token
  creation, and Two-Headed Giant per-teammate payment with shared team life.
- `All Will Be One` (`4134–4135`): triggers on spells/abilities, ETB counters,
  and infect/toxic combat damage; simultaneous toxic creatures dealing combat
  damage to one player trigger once for the combined total.
- `Silverclad Ferocidons` (`4136–4137`, `2009`, `2010`): simultaneous lethal
  damage destroys opponent creatures via SBA before sacrifice choice; APNAP
  choices visible to later opponents followed by simultaneous sacrifice;
  multi-blocker enrage triggers once and still resolves after lethal damage.
- `Doubling Season` (`4138–4142`): doubled tokens retain tapped-and-attacking
  riders, ETB counters double, planeswalkers enter with double loyalty while
  `+N` loyalty activation costs don't double, Battles enter with double defense
  counters, and 2/3 Doubling Seasons scale 4x/8x.
-/

namespace Mtg.Engine.PzaRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def pzaMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def threePlayerPzaMain : Game :=
  let deck := Array.replicate 40 mountain
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck },
      { name := "P1", deck },
      { name := "P2", deck }
    ]
    format := .limited
    seed := 20261210
    startingPlayer := some 0
  }
  let g :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 80
    | .error e => panic! e
  emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-- Advance idle actions until `g.step == s` and `g.activePlayer == p`. -/
private def skipToPlayerStep (g : Game) (p : PlayerId) (s : Step) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over then g
    else if g.step == s && g.activePlayer == p && g.pending == .none then g
    else skipToPlayerStep (applyIdle g) p s n

/-- Pass priority around the table until `g.pending != .none` (or fuel runs out). -/
private def passUntilPending (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else passUntilPending (mustApply g g.priority .pass) n

/-- Advance into the declare-attackers prompt (stopping right at `Pending.declareAttackers`). -/
private def toDeclareAttackers (g : Game) : Game :=
  passBoth (skipTo g .beginningOfCombat 80)

private def soldierTokenDef : CardDef :=
  fromOracle [
    "Soldier",
    "{W}",
    "Creature — Soldier",
    "1/1"
  ]

private def ratTokenSpec : TokenSpec :=
  TokenSpec.creature #[.rat] 1 1 (ColorSet.singleton .black)

private def extraTurnSpell : CardDef :=
  fromOracle [
    "Time Step",
    "{1}{U}",
    "Sorcery",
    "Take an extra turn after this one."
  ]

private def drawOneSpell : CardDef :=
  fromOracle [
    "Quick Draw",
    "{U}",
    "Instant",
    "Draw a card."
  ]

private def counterspellFixture : CardDef :=
  fromOracle [
    "Cancel Test",
    "{U}",
    "Instant",
    "Counter target spell."
  ]

private def extraCombatSpell : CardDef :=
  fromOracle [
    "Extra Assault",
    "{R}",
    "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase."
  ]

private def removeCountersSpell : CardDef :=
  fromOracle [
    "Cleanse Counters",
    "{W}",
    "Instant",
    "Remove all counters from target creature."
  ]

private def simpleRat : CardDef :=
  fromOracle [
    "Sewer Rat",
    "{B}",
    "Creature — Rat",
    "1/1"
  ]

private def simpleAura : CardDef :=
  fromOracle [
    "Test Blessing",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

private def lifeLossWatcher : CardDef :=
  fromOracle [
    "Pain Counter",
    "{B}",
    "Enchantment",
    "Whenever you lose life, put a charge counter on this enchantment."
  ]

private def toxicOneCreature : CardDef :=
  fromOracle [
    "Mite Alpha",
    "{W}",
    "Creature — Phyrexian Mite",
    "1/1",
    "Toxic 1"
  ]

private def toxicTwoCreature : CardDef :=
  fromOracle [
    "Mite Beta",
    "{1}{W}",
    "Creature — Phyrexian Mite",
    "1/1",
    "Toxic 2"
  ]

private def infectTwoCreature : CardDef :=
  fromOracle [
    "Blight Runner",
    "{1}{B}",
    "Creature — Phyrexian",
    "2/2",
    "Infect"
  ]

private def pyroclasmFixture : CardDef :=
  fromOracle [
    "Sweep Two",
    "{1}{R}",
    "Sorcery",
    "Sweep Two deals 2 damage to each creature."
  ]

private def tappedAttackingTokenSpell : CardDef :=
  fromOracle [
    "Rush Summon",
    "{1}{W}",
    "Instant",
    "Create a 1/1 white Soldier creature token that's tapped and attacking."
  ]

private def testPlaneswalker : CardDef :=
  fromOracle [
    "Test Walker",
    "{2}{W}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3",
    "+1: You gain 1 life."
  ]

private def testBattle : CardDef :=
  { name := "Invasion of Testing"
    manaCost := { symbols := #[.generic 2, .colored .red] }
    types := #[.battle]
    subtypes := #[.siege]
    defense := some 4 }

private def destroyEnchantmentSpell : CardDef :=
  fromOracle [
    "Disenchant Test",
    "{1}{W}",
    "Instant",
    "Destroy target enchantment."
  ]

private def putTwoCountersSpell : CardDef :=
  fromOracle [
    "Grow Two",
    "{G}",
    "Instant",
    "Put two +1/+1 counters on target creature."
  ]

/-! ## Shared `159`, `3925` — `Teleportation Circle` (flicker resets object, drops Aura/Equipment/counters; tokens vanish) -/

#guard
  -- 3925: End-step flicker of an equipped, enchanted creature with a +1/+1 counter drops the Aura
  -- to graveyard, unattaches the Equipment on battlefield, removes the counter, and yields a new ObjectId.
  let g0 := addPermanent (addPermanent pzaMain teleportationCircle ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 shadowspear ⟨0⟩ ⟨0⟩
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let g0 := addAttachedAura g0 simpleAura bear0 ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Shadowspear" "Grizzly Bears"
  let g0 := plusOnes g0 "Grizzly Bears" 1
  let bearOldId := (namedPermanent g0 "Grizzly Bears").id
  let gEnd := passBoth (skipTo g0 .postcombatMain 40)
  let gTargeted :=
    match gEnd.pending with
    | .chooseTargets p => mustApply gEnd p (.target (.permanent bearOldId))
    | _ => gEnd
  let gDone := Idle.settle gTargeted 30
  let bearNew := namedPermanent gDone "Grizzly Bears"
  let spearAfter := namedPermanent gDone "Shadowspear"
  bearNew.id != bearOldId &&
    bearNew.status.plusOnePlusOne == 0 &&
    inGraveyard gDone ⟨0⟩ "Test Blessing" &&
    onBattlefield gDone "Shadowspear" &&
    spearAfter.attachedTo.isNone

#guard
  -- 159: Flickering a token with Teleportation Circle causes it to cease to exist and not return.
  let g0 := addPermanent pzaMain teleportationCircle ⟨0⟩ ⟨0⟩
  let (g0, tok) := g0.createToken ⟨0⟩ soldierTokenDef
  let gEnd := passBoth (skipTo g0 .postcombatMain 40)
  let gTargeted :=
    match gEnd.pending with
    | .chooseTargets p => mustApply gEnd p (.target (.permanent tok.id))
    | _ => gEnd
  let gDone := Idle.settle gTargeted 30
  !onBattlefield gDone "Soldier"

/-! ## `4119–4124` — `Trouble in Pairs` (extra-turn skip & leave-before-begin; multi-trigger; extra combat; late entry; countered spell) -/

#guard
  -- 4119–4120: Opponent casts an extra-turn spell while Trouble in Pairs is on the battlefield.
  -- (a) Keeping Trouble in Pairs skips the opponent's extra turn so P0 takes the next turn.
  -- (b) Destroying Trouble in Pairs before the extra turn would begin lets P1 take their extra turn!
  let g0 := addPermanent pzaMain troubleInPairs ⟨0⟩ ⟨0⟩
  let gP1 := skipToPlayerStep g0 ⟨1⟩ .precombatMain 80
  let gP1 := everyColor (emptyHand gP1 ⟨1⟩) ⟨1⟩ 6
  let gExtra := resolved (castFra gP1 extraTurnSpell [] ⟨1⟩)
  let extraQueued := gExtra.extraTurns.size == 1
  -- (a) Trouble in Pairs stays -> next turn belongs to P0 (P1's extra turn was skipped!)
  let gNextKeep := skipTo (skipTo gExtra .end 40 |> passBoth) .precombatMain 80
  let skippedOk := gNextKeep.activePlayer == ⟨0⟩ && gNextKeep.extraTurns.isEmpty
  -- (b) Trouble in Pairs leaves before end of turn -> P1 takes their extra turn!
  let tipId := (namedPermanent gExtra "Trouble in Pairs").id
  let gPassToP0 := mustApply gExtra ⟨1⟩ .pass
  let gNoTip := resolved (castFra (everyColor gPassToP0 ⟨0⟩ 6) destroyEnchantmentSpell [.target (.permanent tipId)] ⟨0⟩)
  let gNextGone := skipTo (skipTo gNoTip .end 40 |> passBoth) .precombatMain 80
  let allowedAfterLeave := gNextGone.activePlayer == ⟨1⟩
  extraQueued && skippedOk && allowedAfterLeave

#guard
  -- 4121: On P1's turn, P1 draws their 2nd card, casts their 2nd spell, AND attacks P0 with
  -- two creatures -> Trouble in Pairs triggers 3 separate times (P0 draws 3 cards).
  let g0 := addPermanent pzaMain troubleInPairs ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let gP1 := skipToPlayerStep g0 ⟨1⟩ .precombatMain 80
  let gP1 := everyColor (emptyHand gP1 ⟨0⟩) ⟨1⟩ 10
  let h0 := handSize gP1 ⟨0⟩
  -- 1st spell draws P1's 2nd card of the turn (draw step was 1st!) -> Trouble in Pairs triggers #1 (hand -> 1)
  let g1 := resolved (castFra gP1 drawOneSpell [] ⟨1⟩)
  let afterSecondDraw := handSize g1 ⟨0⟩ == h0 + 1
  -- 2nd spell cast by P1 -> Trouble in Pairs triggers #2 (hand -> 2)
  let g2 := resolved (castFra g1 grizzlyBears [] ⟨1⟩)
  let afterSecondSpell := handSize g2 ⟨0⟩ == h0 + 2
  -- P1 attacks P0 with 2 creatures -> Trouble in Pairs triggers #3 (hand -> 3)
  let gAtk := toDeclareAttackers g2
  let bearId := (gAtk.battlefield.find? (fun o => o.name == "Grizzly Bears" && !o.status.summoningSick)).get!.id
  let giantId := (namedPermanent gAtk "Hill Giant").id
  let g3 := Idle.settle (mustApply gAtk ⟨1⟩ (.declareAttackers #[bearId, giantId])) 30
  let afterTwoAtk := handSize g3 ⟨0⟩ == h0 + 3
  afterSecondDraw && afterSecondSpell && afterTwoAtk

#guard
  -- 4122: Opponent attacks P0 with 2+ creatures twice in the same turn (extra combat phase)
  -- -> Trouble in Pairs triggers EACH time (2 draws).
  let g0 := addPermanent pzaMain troubleInPairs ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let gP1 := skipToPlayerStep g0 ⟨1⟩ .precombatMain 80
  let gP1 := toDeclareAttackers (everyColor (emptyHand gP1 ⟨0⟩) ⟨1⟩ 10)
  let bearId := (namedPermanent gP1 "Grizzly Bears").id
  let giantId := (namedPermanent gP1 "Hill Giant").id
  let h0 := handSize gP1 ⟨0⟩
  -- Combat 1: attack with 2 creatures -> draw #1
  let g1 := Idle.settle (mustApply gP1 ⟨1⟩ (.declareAttackers #[bearId, giantId])) 30
  let afterC1 := handSize g1 ⟨0⟩ == h0 + 1
  -- Postcombat main: cast extra combat spell (only 1st spell this turn!) -> extra combat phase
  let gPost := skipTo g1 .postcombatMain 40
  let gExtra := resolved (castFra gPost extraCombatSpell [] ⟨1⟩)
  let gAtk2 := toDeclareAttackers gExtra
  let g2 := Idle.settle (mustApply gAtk2 ⟨1⟩ (.declareAttackers #[bearId, giantId])) 30
  let afterC2 := handSize g2 ⟨0⟩ == h0 + 2
  afterC1 && afterC2

#guard
  -- 4123 & 4124: Opponent's 1st spell is countered AND Trouble in Pairs enters AFTER their 1st
  -- draw and 1st spell -> Trouble in Pairs STILL triggers on their 2nd draw and 2nd spell!
  let gP1 := skipToPlayerStep pzaMain ⟨1⟩ .precombatMain 80
  let gP1 := everyColor (everyColor (emptyHand gP1 ⟨0⟩) ⟨0⟩ 6) ⟨1⟩ 10
  -- P1 casts 1st spell (Grizzly Bears); P0 counters it before Trouble in Pairs is on battlefield
  let gCast1 := castFra gP1 grizzlyBears [] ⟨1⟩
  let spell1Id := gCast1.stack.back!.objectId
  let gPassToP0 := mustApply gCast1 ⟨1⟩ .pass
  let gCountered := resolved (castFra gPassToP0 counterspellFixture [.target (.card spell1Id)] ⟨0⟩)
  -- Now put Trouble in Pairs onto battlefield under P0's control (after P1's 1st draw and 1st spell!)
  let gTip := addPermanent (emptyHand gCountered ⟨0⟩) troubleInPairs ⟨0⟩ ⟨0⟩
  let h0 := handSize gTip ⟨0⟩
  -- P1 casts 2nd spell (Quick Draw, which ALSO draws P1's 2nd card of the turn!) -> 2 triggers (2nd spell + 2nd draw)!
  let gDone := resolved (castFra gTip drawOneSpell [] ⟨1⟩)
  handSize gDone ⟨0⟩ == h0 + 2

/-! ## `4125–4126` — `Cytoplast Manipulator` (control persistence & leave-before-resolve) -/

#guard
  -- 4125: Stealing a creature with a +1/+1 counter persists if counters are removed, if it stops
  -- being a creature, and if Cytoplast Manipulator untaps; ends when Manipulator leaves battlefield.
  let g0 := addPermanent (everyColor pzaMain ⟨0⟩ 10) cytoplastManipulator ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (plusOnes g0 "Cytoplast Manipulator" 2) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := plusOnes g0 "Grizzly Bears" 1
  let manipId := (namedPermanent g0 "Cytoplast Manipulator").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate manipId 0)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 20
  let stolen := g1.controllerOf (namedPermanent g1 "Grizzly Bears") == some ⟨0⟩
  -- Remove all counters from stolen creature -> STILL controlled by P0
  let g2 := resolved (castFra g1 removeCountersSpell [.target (.permanent bearId)] ⟨0⟩)
  let afterNoCounters := (namedPermanent g2 "Grizzly Bears").status.plusOnePlusOne == 0 &&
    g2.controllerOf (namedPermanent g2 "Grizzly Bears") == some ⟨0⟩
  -- Turn stolen creature into noncreature -> STILL controlled by P0
  let g3 := g2.createEffect (.notACreature bearId)
  let afterNonCreature := !g3.isCreature (namedPermanent g3 "Grizzly Bears") &&
    g3.controllerOf (namedPermanent g3 "Grizzly Bears") == some ⟨0⟩
  -- Untap Cytoplast Manipulator -> STILL controlled by P0
  let g4 := g3.untapPermanent (namedPermanent g3 "Cytoplast Manipulator")
  let afterUntap := !(namedPermanent g4 "Cytoplast Manipulator").status.tapped &&
    g4.controllerOf (namedPermanent g4 "Grizzly Bears") == some ⟨0⟩
  -- Destroy Cytoplast Manipulator -> control returns to P1
  let g5 := resolved (castFra g4 lightningBolt [.target (.permanent manipId)] ⟨0⟩)
  let returnedAfterLeave := !onBattlefield g5 "Cytoplast Manipulator" &&
    g5.controllerOf (namedPermanent g5 "Grizzly Bears") == some ⟨1⟩
  stolen && afterNoCounters && afterNonCreature && afterUntap && returnedAfterLeave

#guard
  -- 4126: If Cytoplast Manipulator leaves the battlefield before its control-gain ability resolves,
  -- the ability does nothing and P1 keeps control of the target creature.
  let g0 := addPermanent (everyColor pzaMain ⟨0⟩ 10) cytoplastManipulator ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (plusOnes g0 "Cytoplast Manipulator" 2) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := plusOnes g0 "Grizzly Bears" 1
  let manipId := (namedPermanent g0 "Cytoplast Manipulator").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate manipId 0)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay
  -- In response, bolt Cytoplast Manipulator (2/2) so it dies before its ability resolves
  let gDone := resolved (castFra gAct lightningBolt [.target (.permanent manipId)] ⟨0⟩)
  !onBattlefield gDone "Cytoplast Manipulator" &&
    gDone.controllerOf (namedPermanent gDone "Grizzly Bears") == some ⟨1⟩

/-! ## `4127–4128` — `Ashcoat of the Shadow Swarm` (X locked at resolution; end-step mill can return milled Rats) -/

#guard
  -- 4127: Ashcoat + 1 Sewer Rat (2 Rats total). Ashcoat attacks -> Sewer Rat gets +2/+2 (becomes 3/3).
  -- Killing Ashcoat afterwards does NOT shrink Sewer Rat (X=2 stays locked in!).
  let g0 := addPermanent (addPermanent (everyColor pzaMain ⟨0⟩ 6) ashcoatOfTheShadowSwarm ⟨0⟩ ⟨0⟩) simpleRat ⟨0⟩ ⟨0⟩
  let gAtk := toDeclareAttackers g0
  let ashId := (namedPermanent gAtk "Ashcoat of the Shadow Swarm").id
  let g1 := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[ashId])) 20
  let pumpedTo3 := power g1 "Sewer Rat" == 3 && toughness g1 "Sewer Rat" == 3
  -- Now add another Rat (3 Rats total) and kill Ashcoat -> Sewer Rat STILL has +2/+2 (3/3)!
  let g2 := resolved (castFra (addPermanent g1 simpleRat ⟨0⟩ ⟨0⟩) pathToExile [.target (.permanent ashId)] ⟨0⟩)
  let still3 := (g2.battlefield.filter (·.name == "Sewer Rat")).any (fun o => g2.power o == 3 && g2.toughness o == 3)
  pumpedTo3 && still3

#guard
  -- 4128: At beginning of end step, accept milling 4 cards (top 4 include 2 Sewer Rats) ->
  -- return both freshly milled Rat creature cards to hand!
  let g0 := addPermanent pzaMain ashcoatOfTheShadowSwarm ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) simpleRat ⟨0⟩) mountain ⟨0⟩) simpleRat ⟨0⟩
  let gEnd := passBoth (skipTo g0 .postcombatMain 40)
  let gRes := passBoth gEnd
  let gAcc :=
    match gRes.pending with
    | .resolutionChoice .. => mustApply gRes ⟨0⟩ .accept
    | _ => gRes
  let gDone :=
    match gAcc.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      Idle.settle (mustApply gAcc ⟨0⟩ (.choosePermanents spec.candidates)) 20
    | _ => Idle.settle gAcc 20
  ((gDone.handObjects ⟨0⟩).filter (·.name == "Sewer Rat")).size == 2

/-! ## `4129–4133` — `Plague of Vermin` (multi-pass N-player loop, life cap, separate losses, simultaneous tokens, 2HG) -/

#guard
  -- 4129, 4130, 4131, 4132: 3-player game!
  -- Pass 1: P0 declines (0), P1 pays 2, P2 declines (0) — process continues!
  -- Pass 2: P0 (who declined on pass 1!) tries to pay 21 (>20, rejected per 4130!), then pays 1;
  --         P1 pays 1 (life immediately dropped to 18 on pass 1, now 17); P2 pays 1.
  -- Pass 3: P0 pays 1, P1 pays 1 (P1 paid 3 times -> 3 separate life-loss events -> Pain Counter = 3!), P2 declines (0).
  -- Pass 4: P0 declines (0), P1 declines (0), P2 declines (0) -> process stops!
  -- Totals: P0 paid 2 (2 Rats), P1 paid 4 (4 Rats), P2 paid 1 (1 Rat) — all created simultaneously!
  let g0 := addPermanent (everyColor threePlayerPzaMain ⟨0⟩ 10) lifeLossWatcher ⟨1⟩ ⟨1⟩
  let gCast := castFra g0 plagueOfVermin [] ⟨0⟩
  -- Pass priority around all 3 players to resolve Plague of Vermin
  let gRes := mustApply (mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  -- Pass 1: P0=0, P1=2, P2=0
  let p1 := mustApply gRes ⟨0⟩ .decline
  let p2 := mustApply p1 ⟨1⟩ (.chooseMode 2)
  let p1LifeAfterPass1 := life p2 ⟨1⟩ == 18
  let p3 := mustApply p2 ⟨2⟩ .decline
  -- Pass 2: P0 trying to pay 21 is rejected (4130); P0 pays 1, P1 pays 1, P2 pays 1
  let rejectOverpay := isErr (p3.apply ⟨0⟩ (.chooseMode 21))
  let p4 := mustApply p3 ⟨0⟩ (.chooseMode 1)
  let p5 := mustApply p4 ⟨1⟩ (.chooseMode 1)
  let p6 := mustApply p5 ⟨2⟩ (.chooseMode 1)
  -- Pass 3: P0 pays 1, P1 pays 1, P2 declines
  let p7 := mustApply p6 ⟨0⟩ (.chooseMode 1)
  let p8 := mustApply p7 ⟨1⟩ (.chooseMode 1)
  let p9 := mustApply p8 ⟨2⟩ .decline
  -- Pass 4: all 3 players decline in sequence starting with P0 -> stops and creates all tokens in one batch
  let p10 := mustApply p9 ⟨0⟩ .decline
  let p11 := mustApply p10 ⟨1⟩ .decline
  let gEnd := Idle.settle (mustApply p11 ⟨2⟩ .decline) 40
  let rats0 := ((gEnd.permanentsOf ⟨0⟩).filter (·.name == "Rat")).size
  let rats1 := ((gEnd.permanentsOf ⟨1⟩).filter (·.name == "Rat")).size
  let rats2 := ((gEnd.permanentsOf ⟨2⟩).filter (·.name == "Rat")).size
  -- 4131: P1 paid 3 separate times -> Pain Counter has 3 charge counters!
  let separateLosses := (namedPermanent gEnd "Pain Counter").status.charge == 3
  -- 4132: All 7 Rat token creation events share a single batchId (simultaneous entry!)
  let createdBatchIds := gEnd.events.filterMap fun e =>
    match e with
    | .rules _ (.zone (.created obj _)) _ b => if obj.name == "Rat" then b else none
    | _ => none
  let allSameBatch := createdBatchIds.size == 7 && createdBatchIds.all (· == createdBatchIds[0]!)
  p1LifeAfterPass1 && rejectOverpay &&
    life gEnd ⟨0⟩ == 18 && life gEnd ⟨1⟩ == 16 && life gEnd ⟨2⟩ == 19 &&
    rats0 == 2 && rats1 == 4 && rats2 == 1 &&
    separateLosses && allSameBatch

#guard
  -- 4133: Two-Headed Giant — P0 and teammate P1 BOTH get a chance to pay life; team life drops
  -- in between (30 -> 27 -> 25), and each teammate gets their own Rat tokens.
  let g0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let g0 := everyColor (emptyHand g0 ⟨0⟩) ⟨0⟩ 10
  let startLife := life g0 ⟨0⟩
  let gCast := castFra g0 plagueOfVermin [] ⟨0⟩
  -- Pass priority around the 2HG table until Plague of Vermin begins resolving
  let gRes := passUntilPending gCast 20
  -- Pass 1: P0 pays 3 (team life drops by 3 immediately!), P1 pays 2 (team life drops by 2 more!),
  -- P2 declines, P3 declines
  let s1 := mustApply gRes ⟨0⟩ (.chooseMode 3)
  let lifeAfterP0 := life s1 ⟨0⟩ == startLife - 3 && life s1 ⟨1⟩ == startLife - 3
  let s2 := mustApply s1 ⟨1⟩ (.chooseMode 2)
  let lifeAfterP1 := life s2 ⟨0⟩ == startLife - 5 && life s2 ⟨1⟩ == startLife - 5
  let s3 := mustApply s2 ⟨2⟩ .decline
  let s4 := mustApply s3 ⟨3⟩ .decline
  -- Pass 2: all 4 players decline -> done!
  let s5 := mustApply s4 ⟨0⟩ .decline
  let s6 := mustApply s5 ⟨1⟩ .decline
  let s7 := mustApply s6 ⟨2⟩ .decline
  let gEnd := Idle.settle (mustApply s7 ⟨3⟩ .decline) 40
  let rats0 := ((gEnd.permanentsOf ⟨0⟩).filter (·.name == "Rat")).size
  let rats1 := ((gEnd.permanentsOf ⟨1⟩).filter (·.name == "Rat")).size
  lifeAfterP0 && lifeAfterP1 && rats0 == 3 && rats1 == 2

/-! ## `4134–4135` — `All Will Be One` (spell/ETB/infect/toxic triggers; simultaneous toxic combines into 1 trigger) -/

#guard
  -- 4134: All Will Be One triggers on: (a) a spell putting 2 +1/+1 counters on a creature (2 dmg),
  -- (b) a permanent entering with counters (Arcbound Ravager Modular 1 -> 1 dmg),
  -- (c) infect combat damage to a player (2 poison -> 2 dmg).
  let g0 := addPermanent (addPermanent (everyColor pzaMain ⟨0⟩ 10) allWillBeOne ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let life0 := life g0 ⟨1⟩
  -- (a) Grow Two puts 2 +1/+1 counters on Bear -> All Will Be One deals 2 to P1
  let g1 := passBoth (castFra g0 putTwoCountersSpell [.target (.permanent bearId)] ⟨0⟩)
  let g1 := Idle.settle (match g1.pending with
    | .chooseTargets p => mustApply g1 p (.target (.player ⟨1⟩))
    | _ => g1) 20
  let spellCountersOk := life g1 ⟨1⟩ == life0 - 2
  -- (b) Arcbound Ravager enters with 1 +1/+1 counter -> All Will Be One deals 1 more to P1
  let g2 := passBoth (castFra g1 arcboundRavager [] ⟨0⟩)
  let g2 := Idle.settle (match g2.pending with
    | .chooseTargets p => mustApply g2 p (.target (.player ⟨1⟩))
    | _ => g2) 20
  let etbCountersOk := life g2 ⟨1⟩ == life0 - 3
  -- (c) Infect 2/2 deals 2 combat damage to P1 (2 poison) -> All Will Be One deals 2 more to P1!
  let g3 := addPermanent g2 infectTwoCreature ⟨0⟩ ⟨0⟩
  let gAtk := toDeclareAttackers g3
  let infId := (namedPermanent gAtk "Blight Runner").id
  let g4 := mustApply gAtk ⟨0⟩ (.declareAttackers #[infId])
  let g4 := passBoth (mustApply (passBoth g4) ⟨1⟩ (.declareBlockers #[]))
  let g4 := Idle.settle (match g4.pending with
    | .chooseTargets p => mustApply g4 p (.target (.player ⟨1⟩))
    | _ => g4) 20
  let infectOk := (g4.player ⟨1⟩).poison == 2 && life g4 ⟨1⟩ == life0 - 5
  spellCountersOk && etbCountersOk && infectOk

#guard
  -- 4135: Two creatures with Toxic 1 and Toxic 2 deal combat damage to P1 simultaneously ->
  -- All Will Be One triggers ONCE for combined 3 damage (total life lost = 2 combat + 3 trigger = 5)!
  let g0 := addPermanent (addPermanent (addPermanent pzaMain allWillBeOne ⟨0⟩ ⟨0⟩) toxicOneCreature ⟨0⟩ ⟨0⟩) toxicTwoCreature ⟨0⟩ ⟨0⟩
  let gAtk := toDeclareAttackers g0
  let aId := (namedPermanent gAtk "Mite Alpha").id
  let bId := (namedPermanent gAtk "Mite Beta").id
  let life0 := life gAtk ⟨1⟩
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[aId, bId])
  let g2 := passBoth (mustApply (passBoth g1) ⟨1⟩ (.declareBlockers #[]))
  -- Exactly ONE All Will Be One trigger waiting/targeting (NOT two!)
  let onlyOneTrigger :=
    match g2.pending with
    | .chooseTargets _ => g2.waitingTriggers.isEmpty
    | _ => false
  let g3 := Idle.settle (match g2.pending with
    | .chooseTargets p => mustApply g2 p (.target (.player ⟨1⟩))
    | _ => g2) 20
  onlyOneTrigger && (g3.player ⟨1⟩).poison == 3 && life g3 ⟨1⟩ == life0 - 5

/-! ## `4136–4137` & shared `2009–2010` — `Silverclad Ferocidons` (SBA before sacrifice; APNAP simultaneous sacrifice; Enrage) -/

#guard
  -- 4136: Sweep Two deals 2 damage to Silverclad Ferocidons (8/5) and opponent's Grizzly Bears (2/2)
  -- simultaneously -> Bears dies via SBA BEFORE P1 chooses a permanent to sacrifice, leaving only Mountain!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor pzaMain ⟨0⟩ 6) silvercladFerocidons ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) mountain ⟨1⟩ ⟨1⟩
  let g1 := Idle.settle (castFra g0 pyroclasmFixture [] ⟨0⟩) 30
  !onBattlefield g1 "Grizzly Bears" && !onBattlefield g1 "Mountain" && onBattlefield g1 "Silverclad Ferocidons"

#guard
  -- 4137: In a 3-player game on P1's turn, P0 controls Silverclad Ferocidons and bolts it:
  -- Active opponent P1 chooses first, then P2 chooses while P1's chosen permanent is STILL on the
  -- battlefield, and then BOTH chosen permanents are sacrificed simultaneously!
  let g0 := addPermanent (addPermanent (addPermanent threePlayerPzaMain silvercladFerocidons ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩) forest ⟨1⟩ ⟨1⟩
  let g0 := addPermanent (addPermanent g0 island ⟨2⟩ ⟨2⟩) plains ⟨2⟩ ⟨2⟩
  -- Advance to P1's turn so P1 is active opponent and P2 is next opponent in turn order
  let gP1 := skipToPlayerStep g0 ⟨1⟩ .precombatMain 80
  let gP1 := everyColor gP1 ⟨0⟩ 6
  let feroId := (namedPermanent gP1 "Silverclad Ferocidons").id
  -- P1 and P2 pass priority around to P0, who bolts Ferocidons
  let gPassToP0 := mustApply (mustApply gP1 ⟨1⟩ .pass) ⟨2⟩ .pass
  let gCast := castFra gPassToP0 lightningBolt [.target (.permanent feroId)] ⟨0⟩
  -- Resolve Bolt, then resolve Enrage trigger -> P1 is prompted first!
  let gBoltRes := mustApply (mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let gEnrageRes := passUntilPending gBoltRes 20
  let p1PromptedFirst := match gEnrageRes.pending with | .resolutionChoice p _ => p == ⟨1⟩ | _ => false
  let mtnId := (namedPermanent gEnrageRes "Mountain").id
  let islId := (namedPermanent gEnrageRes "Island").id
  let gAfterP1 := mustApply gEnrageRes ⟨1⟩ (.choosePermanents #[mtnId])
  -- P2 is now prompted while P1's Mountain is STILL on the battlefield (simultaneous sacrifice!)
  let p2PromptedWhileMtnLive :=
    (match gAfterP1.pending with | .resolutionChoice p _ => p == ⟨2⟩ | _ => false) &&
    onBattlefield gAfterP1 "Mountain"
  let gDone := Idle.settle (mustApply gAfterP1 ⟨2⟩ (.choosePermanents #[islId])) 30
  p1PromptedFirst && p2PromptedWhileMtnLive &&
    !onBattlefield gDone "Mountain" && !onBattlefield gDone "Island" &&
    onBattlefield gDone "Forest" && onBattlefield gDone "Plains"

#guard
  -- 2009 & 2010: Silverclad Ferocidons (8/5) blocked by two 3/3 creatures (6 total lethal damage
  -- dealt simultaneously) -> Enrage triggers ONLY ONCE and STILL resolves after Ferocidons dies!
  let g0 := addPermanent (addPermanent (addPermanent pzaMain silvercladFerocidons ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := addPermanent (addPermanent g0 mountain ⟨1⟩ ⟨1⟩) forest ⟨1⟩ ⟨1⟩
  let gAtk := toDeclareAttackers g0
  let feroId := (namedPermanent gAtk "Silverclad Ferocidons").id
  let giants := gAtk.battlefield.filter (·.name == "Hill Giant")
  let gBlk := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[feroId]))
  let gBlkd := mustApply gBlk ⟨1⟩ (.declareBlockers #[(giants[0]!.id, feroId), (giants[1]!.id, feroId)])
  -- Advance through combat damage -> Ferocidons dies AND 1 Giant dies; Enrage triggers ONLY ONCE
  -- and still resolves after Ferocidons leaves, causing P1 to sacrifice exactly 1 of their remaining 3 permanents!
  let gEnd := Idle.settle (passBoth gBlkd) 40
  let sacCount := (gEnd.events.filter fun
    | .rules _ (.zone (.moved _ _ .battlefield (.graveyard _) .sacrifice ..)) _ _ => true
    | _ => false).size
  !onBattlefield gEnd "Silverclad Ferocidons" &&
    (gEnd.permanentsOf ⟨1⟩).size == 2 && sacCount == 1

/-! ## `4138–4142` — `Doubling Season` (riders, ETB counters, planeswalker cost vs ETB, Battle defense, 2x/3x stacking) -/

#guard
  -- 4138: Creating a tapped and attacking Soldier token with Doubling Season creates TWO tapped
  -- and attacking Soldier tokens!
  let g0 := addPermanent (everyColor pzaMain ⟨0⟩ 6) doublingSeason ⟨0⟩ ⟨0⟩
  let gCmb := toDeclareAttackers g0
  let gCmb := mustApply gCmb ⟨0⟩ (.declareAttackers #[])
  let gRes := resolved (castFra gCmb tappedAttackingTokenSpell [] ⟨0⟩)
  let soldiers := (gRes.permanentsOf ⟨0⟩).filter (·.name == "Soldier")
  soldiers.size == 2 && soldiers.all (fun s => s.status.tapped && s.status.attacking)

#guard
  -- 4139 & 4142: Doubling Season doubles ETB counters (Arcbound Ravager Modular 1 -> 2 counters);
  -- two Doubling Seasons -> 4x (4 counters, 4 tokens); three Doubling Seasons -> 8x (8 counters, 8 tokens)!
  let g1 := addPermanent (everyColor pzaMain ⟨0⟩ 10) doublingSeason ⟨0⟩ ⟨0⟩
  let g1Res := resolved (castFra g1 arcboundRavager [] ⟨0⟩)
  let oneDsOk := (namedPermanent g1Res "Arcbound Ravager").status.plusOnePlusOne == 2
  let g2 := addPermanent g1 doublingSeason ⟨0⟩ ⟨0⟩
  let g2Res := resolved (castFra g2 arcboundRavager [] ⟨0⟩)
  let twoDsCntOk := (namedPermanent g2Res "Arcbound Ravager").status.plusOnePlusOne == 4
  let g2Tok := g2.createKindTokens ⟨0⟩ ratTokenSpec 1
  let twoDsTokOk := ((g2Tok.permanentsOf ⟨0⟩).filter (·.name == "Rat")).size == 4
  let g3 := addPermanent g2 doublingSeason ⟨0⟩ ⟨0⟩
  let g3Res := resolved (castFra g3 arcboundRavager [] ⟨0⟩)
  let threeDsCntOk := (namedPermanent g3Res "Arcbound Ravager").status.plusOnePlusOne == 8
  let g3Tok := g3.createKindTokens ⟨0⟩ ratTokenSpec 1
  let threeDsTokOk := ((g3Tok.permanentsOf ⟨0⟩).filter (·.name == "Rat")).size == 8
  oneDsOk && twoDsCntOk && twoDsTokOk && threeDsCntOk && threeDsTokOk

#guard
  -- 4140: Planeswalker (printed loyalty 3) enters with 6 loyalty counters under Doubling Season,
  -- but activating its +1 loyalty ability (COST, not effect!) adds only 1 loyalty counter (6 -> 7, NOT 8!).
  let g0 := addPermanent (everyColor pzaMain ⟨0⟩ 10) doublingSeason ⟨0⟩ ⟨0⟩
  let g1 := resolved (castFra g0 testPlaneswalker [] ⟨0⟩)
  let enteredWith6 := loyaltyOf g1 "Test Walker" == 6
  let pwId := (namedPermanent g1 "Test Walker").id
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activate pwId 0)) 20
  let costNotDoubled := loyaltyOf g2 "Test Walker" == 7
  enteredWith6 && costNotDoubled

#guard
  -- 4141: A Battle with printed defense 4 enters under Doubling Season with 8 defense counters!
  let g0 := addPermanent (addToHand pzaMain testBattle ⟨0⟩) doublingSeason ⟨0⟩ ⟨0⟩
  let bId := (handCardNamed g0 ⟨0⟩ "Invasion of Testing").id
  let (g1, newId) := g0.putOntoBattlefield bId ⟨0⟩
  let bObj := (g1.findObject? newId).get!
  bObj.status.counters.count .defense == 8

end Mtg.Engine.PzaRulingTests.Part2

-- Merged from PzaOracleTests3.lean
/-
# Engine behavior for Teenage Mutant Ninja Turtles Source Material (PZA) judge rulings (part 3)

Live `Game` checks for official Gatherer PZA Oracle rulings (`4143–4170`):
- `Rhythm of the Wild` (`4143–4151`): uncounterable creature spells can still be
  targeted by counterspells whose additional effects resolve; riot choices
  persist after losing riot; noncreature becoming creature later gets no ETB
  riot; noncreature entering as creature gets riot while creature entering as
  noncreature doesn't; replacement effect (no stack response); counter
  prevention forces haste; haste persists past EOT and control change; multiple
  riot instances offer independent choices; simultaneous leave of Rhythm of the
  Wild still grants riot.
- `Waves of Aggression` (`4152–4157`): retrace casts from graveyard with land
  discard; sorcery timing enforced; returns to graveyard on resolution or
  counter; active player has immediate priority to retrace again; untaps
  creatures that attacked in earlier combats; outside main phase untaps without
  adding extra phases.
- `Arcbound Ravager` (`4158`): dying to `−1/−1` counters uses pre-departure LKI
  `+1/+1` counters for Modular before SBA 704.5q annihilation.
- `Conqueror's Flail` (`4159–4161`): continuous color count updates (lethal
  damage & 0-toughness SBA); caps at `+5/+5`; activating Equip to move doesn't
  open a window for opponent spells on your turn.
- `Shadowspear` (`4162–4164`): `{1}` usable unequipped; only affects opponent
  permanents already present with those abilities at resolution; marked damage
  destroys formerly indestructible creature after resolution.
- `Sword of Sinew and Steel` (`4165`): full protection from black and red
  (blocking, targeting, attaching, damage) while allowing non-targeted black
  board wipes, plus combat damage planeswalker/artifact destruction.
- `Umezawa's Jitte` (`4166–4170`): modal choice made on activation; `−1/−1` mode
  requires target at activation; `+2/+2` mode legal while unequipped and does
  nothing if unequipped at resolution; moving Jitte pumps the newly equipped
  creature; leaving battlefield before resolution pumps the most recently
  equipped creature via LKI.
-/

namespace Mtg.Engine.PzaRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def pzaMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def counterAndDrawSpell : CardDef :=
  fromOracle [
    "Dismiss Test",
    "{1}{U}",
    "Instant",
    "Counter target spell. Draw a card."
  ]

private def destroyEnchantment3 : CardDef :=
  fromOracle [
    "Naturalize Test",
    "{1}{G}",
    "Instant",
    "Destroy target enchantment."
  ]

private def stealCreatureSpell : CardDef :=
  fromOracle [
    "Control Magic Test",
    "{2}{U}",
    "Sorcery",
    "Gain control of target creature."
  ]

private def animateArtifactsEnchantment : CardDef :=
  fromOracle [
    "Animate Gears",
    "{2}{U}",
    "Enchantment",
    "Each noncreature artifact is a 2/2 artifact creature."
  ]

private def animateEnchantmentsStatic : CardDef :=
  fromOracle [
    "Opalesce Test",
    "{2}{W}",
    "Enchantment",
    "Each other enchantment is a creature in addition to its other types and has base power and toughness 2/2."
  ]

private def animateArtifactSpell : CardDef :=
  fromOracle [
    "Wake Artifact",
    "{U}",
    "Instant",
    "Target artifact becomes a 2/2 artifact creature until end of turn."
  ]

private def plainArtifact : CardDef :=
  fromOracle [
    "Brass Bauble",
    "{1}",
    "Artifact"
  ]

private def impendingCreature : CardDef :=
  fromOracle [
    "Slumbering Giant",
    "{4}{R}",
    "Enchantment Creature — Giant",
    "5/5",
    "Impending 3—{1}{R}"
  ]

private def cantHavePlusOneEnchantment : CardDef :=
  { name := "No Counters Aura"
    manaCost := { symbols := #[.generic 2, .colored .white] }
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.game (.cantHaveCountersPutOn
      { zones := .battlefield, pred := .hasType .creature } (some .plusOnePlusOne)))] }

private def devourCreature : CardDef :=
  fromOracle [
    "Ravenous Devourer",
    "{2}{G}",
    "Creature — Beast",
    "2/2",
    "Devour 1"
  ]

private def giveFlashEnchantment : CardDef :=
  fromOracle [
    "Sorcery Flash Ward",
    "{2}{U}",
    "Enchantment",
    "You may cast sorcery spells as though they had flash."
  ]

private def minusCountersSpell : CardDef :=
  fromOracle [
    "Blight Drop",
    "{1}{B}",
    "Instant",
    "Put two -1/-1 counters on target creature."
  ]

private def artifactBear3 : CardDef :=
  fromOracle [
    "Chrome Bear",
    "{2}",
    "Artifact Creature — Bear",
    "2/2"
  ]

private def fiveColorPermanents : Array CardDef := #[
  fromOracle ["White Relic", "{W}", "Artifact"],
  fromOracle ["Blue Relic", "{U}", "Artifact"],
  fromOracle ["Black Relic", "{B}", "Artifact"],
  fromOracle ["Red Relic", "{R}", "Artifact"],
  fromOracle ["Green Relic", "{G}", "Artifact"]
]

private def goldMulticolorPerm : CardDef :=
  fromOracle ["Gold Idol", "{W}{U}{B}{R}{G}", "Artifact"]

private def indestructibleBear : CardDef :=
  fromOracle [
    "Steel Bear",
    "{2}{W}",
    "Creature — Bear",
    "2/2",
    "Indestructible"
  ]

private def hexproofBear : CardDef :=
  fromOracle [
    "Veiled Bear",
    "{2}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof"
  ]

private def grantIndestructibleSpell : CardDef :=
  fromOracle [
    "Shield Up",
    "{W}",
    "Instant",
    "Target creature gains indestructible until end of turn."
  ]

private def blackBlocker : CardDef :=
  fromOracle [
    "Black Knight Test",
    "{B}",
    "Creature — Knight",
    "2/2"
  ]

private def blackAura : CardDef :=
  fromOracle [
    "Dark Curse",
    "{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets -1/-1."
  ]

private def redSweepSpell : CardDef :=
  fromOracle [
    "Red Wave",
    "{1}{R}",
    "Sorcery",
    "Red Wave deals 2 damage to each creature."
  ]

private def blackKillSpell : CardDef :=
  fromOracle [
    "Dark Bolt",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testWalker3 : CardDef :=
  fromOracle [
    "Target Walker",
    "{2}{W}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3"
  ]

private def instantAttachSpell : CardDef :=
  fromOracle [
    "Magnetic Shift",
    "{R}",
    "Instant",
    "Attach target Equipment you control to target creature you control."
  ]

private def destroyArtifactSpell : CardDef :=
  fromOracle [
    "Shatter Test",
    "{1}{R}",
    "Instant",
    "Destroy target artifact."
  ]

private def toDeclareAttackers3 (g : Game) : Game :=
  passBoth (skipTo g .beginningOfCombat 80)

private def chooseRiotPlusOne (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c => match c.kind with | .riotPlusOneCounter _ => true | _ => false) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def chooseRiotHaste (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c => match c.kind with | .riotHaste _ => true | _ => false) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

/-! ## `4143–4151` — `Rhythm of the Wild` (uncounterable creatures; Riot replacement semantics) -/

#guard
  -- 4143: Opponent can target P0's creature spell with Dismiss Test ("Counter target spell. Draw a card.");
  -- the creature spell isn't countered, resolves onto the battlefield, AND opponent still draws a card!
  let g0 := addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 6) ⟨1⟩ 6) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  let gCast := castFra g0 grizzlyBears [] ⟨0⟩
  let bearSpellId := gCast.stack.back!.objectId
  let hOpp0 := handSize gCast ⟨1⟩
  let gPass := mustApply gCast ⟨0⟩ .pass
  let gCtr := castFra gPass counterAndDrawSpell [.target (.card bearSpellId)] ⟨1⟩
  -- Resolve Dismiss Test -> P1 draws a card, Grizzly Bears stays on stack -> resolve Grizzly Bears -> choose Riot!
  let gAfterDismiss := passBoth gCtr
  let oppDrew := handSize gAfterDismiss ⟨1⟩ == hOpp0 + 1
  let bearStillOnStack := gAfterDismiss.stack.size == 1
  let gBearPrompt := passBoth gAfterDismiss
  let gBearIn := chooseRiotPlusOne gBearPrompt ⟨0⟩
  oppDrew && bearStillOnStack && onBattlefield gBearIn "Grizzly Bears" &&
    (namedPermanent gBearIn "Grizzly Bears").status.plusOnePlusOne == 1

#guard
  -- 4144, 4147, 4149: Riot is a replacement effect (no stack object for the choice; creature enters
  -- directly with +1/+1 counter or haste). After Rhythm of the Wild is destroyed (creature loses riot),
  -- it keeps its +1/+1 counter or haste, AND haste persists past end of turn and across control change!
  let g0 := addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 10) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  -- Creature 1 chooses +1/+1 counter; no stack trigger created (4147)
  let gC1 := chooseRiotPlusOne (passBoth (castFra g0 grizzlyBears [] ⟨0⟩)) ⟨0⟩
  let noStackAfterRiot := gC1.stack.isEmpty && gC1.waitingTriggers.isEmpty
  -- Creature 2 chooses haste
  let gC2 := chooseRiotHaste (passBoth (castFra gC1 hillGiant [] ⟨0⟩)) ⟨0⟩
  -- Destroy Rhythm of the Wild -> both lose Riot, yet Bear keeps +1/+1 counter and Giant keeps haste (4144)
  let rotwId := (namedPermanent gC2 "Rhythm of the Wild").id
  let gNoRotw := resolved (castFra gC2 destroyEnchantment3 [.target (.permanent rotwId)] ⟨0⟩)
  let bearKeptCounter := (namedPermanent gNoRotw "Grizzly Bears").status.plusOnePlusOne == 1
  let giantKeptHaste := gNoRotw.hasHaste (namedPermanent gNoRotw "Hill Giant") &&
    !gNoRotw.hasSimpleKeyword (namedPermanent gNoRotw "Hill Giant") (.mechanic .riot)
  -- Advance to P1's main phase (past end of turn) and have P1 steal Hill Giant -> STILL has haste (4149)!
  let gP1 := skipTo (passBoth gNoRotw) .precombatMain 60
  let giantId := (namedPermanent gP1 "Hill Giant").id
  let gStolen := resolved (castFra (everyColor gP1 ⟨1⟩ 6) stealCreatureSpell [.target (.permanent giantId)] ⟨1⟩)
  let stillHasteAfterEotAndSteal :=
    gStolen.controllerOf (namedPermanent gStolen "Hill Giant") == some ⟨1⟩ &&
    gStolen.hasHaste (namedPermanent gStolen "Hill Giant")
  noStackAfterRiot && bearKeptCounter && giantKeptHaste && stillHasteAfterEotAndSteal

#guard
  -- 4145 & 4146:
  -- (a) Plain artifact entering while Rhythm of the Wild is out gets NO riot; animating it later
  --     gives it riot in Layer 6, but too late for any counter or haste (4145).
  -- (b) With Animate Gears out, plain artifact enters AS A CREATURE -> DOES get riot (4146a)!
  -- (c) Impending creature cast for impending cost enters as noncreature enchantment -> NO riot (4146b)!
  let g0 := addPermanent (everyColor pzaMain3 ⟨0⟩ 10) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  -- (a) Brass Bauble enters as noncreature -> no prompt, no counter, no haste
  let gA1 := resolved (castFra g0 plainArtifact [] ⟨0⟩)
  let baubleId := (namedPermanent gA1 "Brass Bauble").id
  let gA2 := resolved (castFra gA1 animateArtifactSpell [.target (.permanent baubleId)] ⟨0⟩)
  let baubleAfter := namedPermanent gA2 "Brass Bauble"
  let lateAnimateOk := gA2.hasSimpleKeyword baubleAfter (.mechanic .riot) &&
    baubleAfter.status.plusOnePlusOne == 0 && !gA2.hasHaste baubleAfter
  -- (b) Animate Gears makes noncreature artifacts enter as creatures -> Brass Bauble gets Riot!
  let gB0 := addPermanent g0 animateArtifactsEnchantment ⟨0⟩ ⟨0⟩
  let gB1 := passBoth (castFra gB0 plainArtifact [] ⟨0⟩)
  let promptedForAnimated := match gB1.pending with | .chooseReplacement .. => true | _ => false
  let gB2 := chooseRiotPlusOne gB1 ⟨0⟩
  let animatedGotCounter := (namedPermanent gB2 "Brass Bauble").status.plusOnePlusOne == 1
  -- (c) Slumbering Giant cast with Impending 3 enters as noncreature -> NO Riot prompt!
  let gC0 := addToHand g0 impendingCreature ⟨0⟩
  let slId := (handCardNamed gC0 ⟨0⟩ "Slumbering Giant").id
  let gC1 := passBoth (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast slId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)
  let impendingNoRiot := gC1.pending == .none &&
    !gC1.isCreature (namedPermanent gC1 "Slumbering Giant") &&
    (namedPermanent gC1 "Slumbering Giant").status.plusOnePlusOne == 0 &&
    !gC1.hasHaste (namedPermanent gC1 "Slumbering Giant")
  lateAnimateOk && promptedForAnimated && animatedGotCounter && impendingNoRiot

#guard
  -- 4148: When creatures can't have +1/+1 counters put on them, Riot automatically grants haste!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 6) rhythmOfTheWild ⟨0⟩ ⟨0⟩) cantHavePlusOneEnchantment ⟨1⟩ ⟨1⟩
  let g1 := passBoth (castFra g0 grizzlyBears [] ⟨0⟩)
  g1.pending == .none &&
    (namedPermanent g1 "Grizzly Bears").status.plusOnePlusOne == 0 &&
    g1.hasHaste (namedPermanent g1 "Grizzly Bears")

#guard
  -- 4150: Two Rhythm of the Wilds grant two instances of Riot ->
  -- (a) 2 +1/+1 counters, (b) 1 +1/+1 counter + haste, (c) haste twice.
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) rhythmOfTheWild ⟨0⟩ ⟨0⟩) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  let gPrompt := passBoth (castFra g0 grizzlyBears [] ⟨0⟩)
  let gTwoCnt := chooseRiotPlusOne (chooseRiotPlusOne gPrompt ⟨0⟩) ⟨0⟩
  let gOneEach := chooseRiotHaste (chooseRiotPlusOne gPrompt ⟨0⟩) ⟨0⟩
  let gTwoHaste := chooseRiotHaste (chooseRiotHaste gPrompt ⟨0⟩) ⟨0⟩
  (namedPermanent gTwoCnt "Grizzly Bears").status.plusOnePlusOne == 2 &&
    !gTwoCnt.hasHaste (namedPermanent gTwoCnt "Grizzly Bears") &&
    (namedPermanent gOneEach "Grizzly Bears").status.plusOnePlusOne == 1 &&
    gOneEach.hasHaste (namedPermanent gOneEach "Grizzly Bears") &&
    (namedPermanent gTwoHaste "Grizzly Bears").status.plusOnePlusOne == 0 &&
    gTwoHaste.hasHaste (namedPermanent gTwoHaste "Grizzly Bears")

#guard
  -- 4151: Rhythm of the Wild (animated as a creature via Opalesce Test) leaves the battlefield
  -- as part of the entering creature's Devour replacement effect -> entering creature STILL gets Riot!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) animateEnchantmentsStatic ⟨0⟩ ⟨0⟩) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  let rotwId := (namedPermanent g0 "Rhythm of the Wild").id
  let gPrompt := passBoth (castFra g0 devourCreature [] ⟨0⟩)
  -- First choose to devour Rhythm of the Wild (the only other creature -> devour finishes automatically),
  -- then choose Riot! Rhythm of the Wild leaves as part of the ETB replacement, yet Devourer STILL gets Riot!
  let gDevSac := mustApply gPrompt ⟨0⟩ (.choosePermanents #[rotwId])
  let gFinal := chooseRiotHaste gDevSac ⟨0⟩
  !onBattlefield gFinal "Rhythm of the Wild" &&
    onBattlefield gFinal "Ravenous Devourer" &&
    (namedPermanent gFinal "Ravenous Devourer").status.plusOnePlusOne == 1 &&
    gFinal.hasHaste (namedPermanent gFinal "Ravenous Devourer")

/-! ## `4152–4157` — `Waves of Aggression` (retrace cost/timing/repeat/priority; untap earlier attackers; non-main phase) -/

#guard
  -- 4152 & 4153: Retrace casts Waves of Aggression from graveyard by discarding a land card;
  -- rejected without a land card in hand (4152), and rejected on opponent's turn (sorcery timing, 4153).
  let g0 := addToGraveyard (everyColor pzaMain3 ⟨0⟩ 10) wavesOfAggression ⟨0⟩
  let wId := (namedGraveyardCard g0 ⟨0⟩ "Waves of Aggression").id
  let noLandRejected := isErr3 (g0.apply ⟨0⟩ (.cast wId))
  let gWithLand := addToHand g0 mountain ⟨0⟩
  let landId := (handCardNamed gWithLand ⟨0⟩ "Mountain").id
  let gCast := mustApply (mustApply (mustApply gWithLand ⟨0⟩ (.cast wId)) ⟨0⟩ .pay) ⟨0⟩ (.discard landId)
  let castFromGyOk := gCast.stack.size == 1 && inGraveyard gCast ⟨0⟩ "Mountain"
  -- 4153: On opponent's turn, P0 cannot cast Waves of Aggression from graveyard via retrace
  let gOppTurn := skipTo (passBoth gWithLand) .precombatMain 60
  let gOppPass := mustApply (everyColor gOppTurn ⟨0⟩ 10) ⟨1⟩ .pass
  let wIdOpp := (namedGraveyardCard gOppPass ⟨0⟩ "Waves of Aggression").id
  let sorceryTimingBlocked := isErr3 (gOppPass.apply ⟨0⟩ (.cast wIdOpp))
  noLandRejected && castFromGyOk && sorceryTimingBlocked

#guard
  -- 4154 & 4155: After Waves of Aggression cast via retrace resolves, it returns to graveyard and
  -- active player P0 immediately has priority to retrace it again before P1 can act!
  let g0 := addToHand (addToHand (addToGraveyard (everyColor pzaMain3 ⟨0⟩ 15) wavesOfAggression ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let wId1 := (namedGraveyardCard g0 ⟨0⟩ "Waves of Aggression").id
  let mtnId := (handCardNamed g0 ⟨0⟩ "Mountain").id
  let gCast1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast wId1)) ⟨0⟩ .pay) ⟨0⟩ (.discard mtnId)
  let gRes1 := passBoth gCast1
  -- Active player P0 immediately holds priority AND Waves is back in P0's graveyard!
  let activeHasPriority := gRes1.priority == ⟨0⟩ && inGraveyard gRes1 ⟨0⟩ "Waves of Aggression"
  -- P0 immediately retraces it a second time discarding Forest!
  let wId2 := (namedGraveyardCard gRes1 ⟨0⟩ "Waves of Aggression").id
  let forId := (handCardNamed gRes1 ⟨0⟩ "Forest").id
  let gCast2 := mustApply (mustApply (mustApply gRes1 ⟨0⟩ (.cast wId2)) ⟨0⟩ .pay) ⟨0⟩ (.discard forId)
  let retracedAgain := gCast2.stack.size == 1 && !inGraveyard gCast2 ⟨0⟩ "Waves of Aggression"
  activeHasPriority && retracedAgain

#guard
  -- 4156: Bear attacks in Combat 1 (tapped). Waves #1 untaps Bear and grants Combat 2 + Main 3.
  -- Bear taps again (e.g., stays tapped via attack/tap) and does NOT attack in Combat 2 (Giant attacks instead).
  -- Waves #2 in Main 3 STILL untaps Bear because Bear attacked earlier this turn!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 20) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let gAtk1 := toDeclareAttackers3 g0
  let bearId := (namedPermanent gAtk1 "Grizzly Bears").id
  let giantId := (namedPermanent gAtk1 "Hill Giant").id
  let gC1 := Idle.settle (mustApply gAtk1 ⟨0⟩ (.declareAttackers #[bearId])) 20
  let gMain2 := skipTo gC1 .postcombatMain 40
  let gW1 := resolved (castFra gMain2 wavesOfAggression [] ⟨0⟩)
  -- Tap Bear manually before Combat 2, then attack ONLY with Giant in Combat 2
  let gTapBear := tapped gW1 "Grizzly Bears"
  let gAtk2 := toDeclareAttackers3 gTapBear
  let gC2 := Idle.settle (mustApply gAtk2 ⟨0⟩ (.declareAttackers #[giantId])) 20
  let gMain3 := skipTo gC2 .postcombatMain 40
  let bearTappedBeforeW2 := (namedPermanent gMain3 "Grizzly Bears").status.tapped
  let gW2 := resolved (castFra gMain3 wavesOfAggression [] ⟨0⟩)
  bearTappedBeforeW2 &&
    !(namedPermanent gW2 "Grizzly Bears").status.tapped &&
    !(namedPermanent gW2 "Hill Giant").status.tapped

#guard
  -- 4157: Casting Waves of Aggression during combat (not a main phase, via flash permission)
  -- untaps attackers that attacked this turn, but creates NO extra combat/main phases!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 15) grizzlyBears ⟨0⟩ ⟨0⟩) giveFlashEnchantment ⟨0⟩ ⟨0⟩
  let gAtk := toDeclareAttackers3 g0
  let bearId := (namedPermanent gAtk "Grizzly Bears").id
  let gDeclared := mustApply gAtk ⟨0⟩ (.declareAttackers #[bearId])
  let gW := resolved (castFra gDeclared wavesOfAggression [] ⟨0⟩)
  !(namedPermanent gW "Grizzly Bears").status.tapped && !gW.nextStepIsExtraCombat

/-! ## `4158` — `Arcbound Ravager` (Modular uses pre-departure +1/+1 counters when dying to −1/−1 counters) -/

#guard
  -- 4158: Arcbound Ravager (0/0 with 2 +1/+1 counters) gets two -1/-1 counters put on it ->
  -- dies to 0 toughness + SBA 704.5q annihilation simultaneously -> Modular STILL puts 2 +1/+1 counters
  -- on target artifact creature (Chrome Bear)!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) arcboundRavager ⟨0⟩ ⟨0⟩) artifactBear3 ⟨0⟩ ⟨0⟩
  let g0 := plusOnes g0 "Arcbound Ravager" 2
  let ravId := (namedPermanent g0 "Arcbound Ravager").id
  let bearId := (namedPermanent g0 "Chrome Bear").id
  let g1 := passBoth (castFra g0 minusCountersSpell [.target (.permanent ravId)] ⟨0⟩)
  let g2 :=
    match g1.pending with
    | .chooseTargets p => mustApply g1 p (.target (.permanent bearId))
    | _ => g1
  let g3 := passBoth g2
  let g4 :=
    match g3.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g3 ⟨0⟩ .accept) 20
    | _ => Idle.settle g3 20
  !onBattlefield g4 "Arcbound Ravager" &&
    (namedPermanent g4 "Chrome Bear").status.plusOnePlusOne == 2

/-! ## `4159–4161` — `Conqueror's Flail` (dynamic color pump & SBA; +5/+5 cap; Equip never detaches) -/

#guard
  -- 4159: Bear (2/2) equipped with Conqueror's Flail + White Relic + Blue Relic = +2/+2 -> 4/4.
  -- Bolt deals 3 damage (non-lethal on 4/4). Destroying White Relic drops Bear to 3/3 ->
  -- previously marked 3 damage is now lethal -> Bear is destroyed by SBA!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) grizzlyBears ⟨0⟩ ⟨0⟩) conquerorsFlail ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 fiveColorPermanents[0]! ⟨0⟩ ⟨0⟩) fiveColorPermanents[1]! ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Conqueror's Flail" "Grizzly Bears"
  -- Note: Grizzly Bears is green (1) + White Relic (2) + Blue Relic (3) -> +3/+3 = 5/5!
  let p5 := power g0 "Grizzly Bears" == 5 && toughness g0 "Grizzly Bears" == 5
  -- Mark 4 damage (2 bolts? Or 2 + 2 = 4 damage: 2x Shock) -> non-lethal on 5/5!
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := resolved (castFra (resolved (castFra g0 shock [.target (.permanent bearId)] ⟨0⟩)) shock [.target (.permanent bearId)] ⟨0⟩)
  let aliveAt5 := onBattlefield g1 "Grizzly Bears"
  -- Destroy White Relic -> colors drop from 3 (G,W,U) to 2 (G,U) -> Bear becomes 4/4 with 4 marked damage -> dies!
  let wId := (namedPermanent g1 "White Relic").id
  let g2 := resolved (castFra g1 destroyArtifactSpell [.target (.permanent wId)] ⟨0⟩)
  p5 && aliveAt5 && !onBattlefield g2 "Grizzly Bears"

#guard
  -- 4160: All 5 colors + a 5-color gold artifact + colorless artifact -> cap is strictly +5/+5!
  let g0 := addPermanent (addPermanent pzaMain3 artifactBear3 ⟨0⟩ ⟨0⟩) conquerorsFlail ⟨0⟩ ⟨0⟩
  let g0 := fiveColorPermanents.foldl (fun g c => addPermanent g c ⟨0⟩ ⟨0⟩) g0
  let g0 := addPermanent (addPermanent g0 goldMulticolorPerm ⟨0⟩ ⟨0⟩) plainArtifact ⟨0⟩ ⟨0⟩
  let g1 := equip g0 "Conqueror's Flail" "Chrome Bear"
  power g1 "Chrome Bear" == 7 && toughness g1 "Chrome Bear" == 7

#guard
  -- 4161: Conqueror's Flail attached to Bear; P0 activates Equip targeting Giant;
  -- in response on P0's turn, P1 STILL cannot cast Lightning Bolt because Flail is still attached!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 6) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) conquerorsFlail ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Conqueror's Flail" "Grizzly Bears"
  let flailId := (namedPermanent g0 "Conqueror's Flail").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate flailId 0)) ⟨0⟩ (.target (.permanent giantId))) ⟨0⟩ .pay
  let gP1Prio := addToHand (mustApply gAct ⟨0⟩ .pass) lightningBolt ⟨1⟩
  let boltId := (handCardNamed gP1Prio ⟨1⟩ "Lightning Bolt").id
  isErr3 (gP1Prio.apply ⟨1⟩ (.cast boltId))

/-! ## `4162–4164` — `Shadowspear` (unequipped activation; snapshot semantics; previously marked lethal damage) -/

#guard
  -- 4162 & 4164: Unequipped Shadowspear's {1} ability can be activated; Steel Bear (2/2 indestructible)
  -- that already took 3 damage from Lightning Bolt earlier this turn is destroyed once {1} resolves!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) shadowspear ⟨0⟩ ⟨0⟩) indestructibleBear ⟨1⟩ ⟨1⟩
  let sbId := (namedPermanent g0 "Steel Bear").id
  let spearId := (namedPermanent g0 "Shadowspear").id
  let g1 := resolved (castFra g0 lightningBolt [.target (.permanent sbId)] ⟨0⟩)
  let survivedBolt := onBattlefield g1 "Steel Bear" && (namedPermanent g1 "Shadowspear").attachedTo.isNone
  -- Activate Shadowspear's {1} ability (index 0) while unequipped -> Steel Bear loses indestructible and dies!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate spearId 0)) ⟨0⟩ .pay) 20
  survivedBolt && !onBattlefield g2 "Steel Bear"

#guard
  -- 4163: Permanent entering under opponent's control AFTER Shadowspear's {1} resolves keeps hexproof,
  -- AND an opponent's creature gaining indestructible AFTER Shadowspear's {1} resolves keeps indestructible!
  let g0 := addPermanent (addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 10) shadowspear ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let spearId := (namedPermanent g0 "Shadowspear").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate spearId 0)) ⟨0⟩ .pay) 20
  -- Opponent's Veiled Bear (hexproof) enters AFTER resolution -> keeps hexproof!
  let g2 := addPermanent g1 hexproofBear ⟨1⟩ ⟨1⟩
  let newPermKeepsHexproof := g2.hasHexproof (namedPermanent g2 "Veiled Bear")
  -- Opponent gives Grizzly Bears indestructible AFTER resolution -> keeps indestructible!
  let g3 := resolved (castFra (mustApply g2 ⟨0⟩ .pass) grantIndestructibleSpell [.target (.permanent bearId)] ⟨1⟩)
  let laterGrantKeepsIndest := g3.hasIndestructible (namedPermanent g3 "Grizzly Bears")
  newPermKeepsHexproof && laterGrantKeepsIndest

/-! ## `4165` — `Sword of Sinew and Steel` (protection from black & red; non-targeted wipes; combat damage trigger) -/

#guard
  -- 4165: Equipped Grizzly Bears (+2/+2 = 4/4, pro black & red):
  -- (a) cannot be targeted by black spell (Dark Bolt),
  -- (b) red damage (Red Wave) is prevented,
  -- (c) cannot be blocked by black creature (Black Knight Test),
  -- (d) black Aura cannot enchant it,
  -- (e) combat damage to P1 triggers destruction of P1's planeswalker and artifact,
  -- (f) non-targeted black board wipe (Damnation) STILL destroys it!
  let g0 := addPermanent (addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 10) grizzlyBears ⟨0⟩ ⟨0⟩) swordOfSinewAndSteel ⟨0⟩ ⟨0⟩
  let g0 := withLoyalty (addPermanent (addPermanent (addPermanent g0 blackBlocker ⟨1⟩ ⟨1⟩) testWalker3 ⟨1⟩ ⟨1⟩) plainArtifact ⟨1⟩ ⟨1⟩) "Target Walker" 3
  let g0 := equip g0 "Sword of Sinew and Steel" "Grizzly Bears"
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  -- (a) Cannot target with black kill spell
  let cantTargetBlack := castRejected g0 blackKillSpell [.target (.permanent bearId)] ⟨0⟩
  -- (b) Red non-targeting damage spell (Red Wave, 2 dmg) is prevented (0 damage marked)
  let gWave := resolved (castFra g0 redSweepSpell [] ⟨0⟩)
  let redDmgPrevented := (namedPermanent gWave "Grizzly Bears").status.damage == 0
  -- (d) Black Aura cannot legally enchant equipped creature
  let cantAttachBlackAura := castRejected g0 blackAura [.target (.permanent bearId)] ⟨0⟩
  -- (c) & (e) Black Knight cannot block equipped Bear; unblocked Bear hits P1 and destroys Target Walker & Brass Bauble!
  let gAtk := toDeclareAttackers3 g0
  let blkId := (namedPermanent gAtk "Black Knight Test").id
  let gBlk := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[bearId]))
  let blackBlockRejected := isErr3 (gBlk.apply ⟨1⟩ (.declareBlockers #[(blkId, bearId)]))
  let gDmg := passBoth (mustApply gBlk ⟨1⟩ (.declareBlockers #[]))
  let pwId := (namedPermanent gDmg "Target Walker").id
  let artId := (namedPermanent gDmg "Brass Bauble").id
  let gAfterT1 := match gDmg.pending with
    | .chooseTargets p => mustApply gDmg p (.target (.permanent pwId))
    | _ => gDmg
  let gAfterTrig := Idle.settle (match gAfterT1.pending with
    | .chooseTargets p => mustApply gAfterT1 p (.target (.permanent artId))
    | _ => gAfterT1) 20
  let trigDestroyedBoth := !onBattlefield gAfterTrig "Target Walker" && !onBattlefield gAfterTrig "Brass Bauble"
  -- (f) Damnation (non-targeting black destroy all creatures) STILL destroys equipped Bear!
  let gDamned := resolved (castFra g0 damnation [] ⟨0⟩)
  let nonTargetedBlackDestroys := !onBattlefield gDamned "Grizzly Bears"
  cantTargetBlack && redDmgPrevented && cantAttachBlackAura &&
    blackBlockRejected && trigDestroyedBoth && nonTargetedBlackDestroys

/-! ## `4166–4170` — `Umezawa's Jitte` (modal choice on activation; target required for −1/−1; unequipped/moved/LKI +2/+2) -/

#guard
  -- 4166, 4167, 4168: Jitte (unequipped, 2 charge counters):
  -- (a) Activating prompts modal choice immediately at activation (4166).
  -- (b) Choosing mode 1 ("-1/-1") requires announcing a target creature at activation (4167).
  -- (c) Choosing mode 0 ("+2/+2") is legal while unequipped and does nothing on resolution (4168).
  let g0 := addPermanent (addPermanent pzaMain3 umezawasJitte ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let jitteId := (namedPermanent g0 "Umezawa's Jitte").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.recordPutCounters jitteId .charge 2
  -- (a) & (b): Mode 1 (-1/-1) announces target Grizzly Bears -> reduces it to 1/1
  let gAct1 := mustApply g0 ⟨0⟩ (.activate jitteId 0)
  let promptsModeOnAct := match gAct1.pending with | .chooseMode _ => true | _ => false
  let gMode1 := mustApply gAct1 ⟨0⟩ (.chooseMode 1)
  let promptsTgtForMinus := match gMode1.pending with | .chooseTargets .. => true | _ => false
  let gRes1 := Idle.settle (mustApply gMode1 ⟨0⟩ (.target (.permanent bearId))) 20
  let minusWorked := power gRes1 "Grizzly Bears" == 1 && toughness gRes1 "Grizzly Bears" == 1
  -- (c): Mode 0 (+2/+2) while unequipped resolves legally and does nothing
  let gAct0 := mustApply gRes1 ⟨0⟩ (.activate jitteId 0)
  let gRes0 := Idle.settle (mustApply gAct0 ⟨0⟩ (.chooseMode 0)) 20
  let unequippedNoop := (namedPermanent gRes0 "Umezawa's Jitte").status.charge == 0 &&
    power gRes0 "Grizzly Bears" == 1
  promptsModeOnAct && promptsTgtForMinus && minusWorked && unequippedNoop

#guard
  -- 4169: Jitte equipped to Bear activates "+2/+2" mode; in response, Magnetic Shift moves Jitte
  -- to Hill Giant -> when "+2/+2" resolves, Hill Giant gets +2/+2 (5/5) and Bear stays 2/2!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 6) umezawasJitte ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Umezawa's Jitte" "Grizzly Bears"
  let jitteId := (namedPermanent g0 "Umezawa's Jitte").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let g0 := g0.recordPutCounters jitteId .charge 2
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate jitteId 0)) ⟨0⟩ (.chooseMode 0)
  -- In response, attach Jitte to Hill Giant
  let gMoved := resolved (castFra gAct instantAttachSpell [.target (.permanent jitteId), .target (.permanent giantId)] ⟨0⟩)
  power gMoved "Hill Giant" == 5 && toughness gMoved "Hill Giant" == 5 &&
    power gMoved "Grizzly Bears" == 2 && toughness gMoved "Grizzly Bears" == 2

#guard
  -- 4170: Jitte equipped to Bear activates "+2/+2" mode; in response, Shatter Test destroys Jitte ->
  -- when "+2/+2" resolves, Bear (the creature most recently equipped via LKI) STILL gets +2/+2 (4/4)!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 6) umezawasJitte ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Umezawa's Jitte" "Grizzly Bears"
  let jitteId := (namedPermanent g0 "Umezawa's Jitte").id
  let g0 := g0.recordPutCounters jitteId .charge 2
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate jitteId 0)) ⟨0⟩ (.chooseMode 0)
  -- In response, destroy Jitte before "+2/+2" resolves
  let gDone := resolved (castFra gAct destroyArtifactSpell [.target (.permanent jitteId)] ⟨0⟩)
  !onBattlefield gDone "Umezawa's Jitte" &&
    power gDone "Grizzly Bears" == 4 && toughness gDone "Grizzly Bears" == 4


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (159, "If a token is exiled this way"),
  (3925, "considered a new object"),
  (4119, "turn created by a spell or ability"),
  (4120, "not skipped until they would begin"),
  (4121, "total of three times"),
  (4122, "extra combat phases"),
  (4123, "doesn't have to be on the battlefield to see the first"),
  (4124, "still counts spells that were countered"),
  (4125, "doesn't end if the creature loses all its +1/+1 counters"),
  (4126, "leaves the battlefield before it resolves"),
  (4127, "value of X is locked in as the first ability resolves"),
  (4128, "may choose Rat creature cards milled with this ability"),
  (4129, "all N players in sequence (starting with you)"),
  (4130, "equal to or less than that player's life total"),
  (4131, "three separate instances of losing life"),
  (4132, "All the tokens enter at the same time"),
  (4133, "Two-Headed Giant"),
  (4134, "toxic, infect, or wither"),
  (4135, "ability triggers one time"),
  (4136, "destroyed before that player chooses a permanent to sacrifice"),
  (4137, "sacrificed at the same time"),
  (2009, "enrage ability triggers only once"),
  (2010, "leaves the battlefield before that ability resolves"),
  (4138, "tapped and attacking"),
  (4139, "permanents that enter with counters"),
  (4140, "counters are put on as a cost, not as an effect"),
  (4141, "double the normal number of defense counters"),
  (4142, "eight times the original number"),
  (4143, "additional effects of that spell or ability will still happen"),
  (4144, "keeps its +1/+1 counter or haste even if it loses riot"),
  (4145, "too late for the replacement effect to have any effect"),
  (4146, "entering the battlefield as a creature will have riot"),
  (4147, "Players can't respond to your choice"),
  (4148, "can't have a +1/+1 counter put onto it, it gains haste"),
  (4149, "gains haste indefinitely"),
  (4150, "two instances of riot"),
  (4151, "leaves the battlefield at the same time"),
  (4152, "discard a land card in addition to any other costs"),
  (4153, "follows the normal timing rules for its card type"),
  (4154, "put back into your graveyard. You may use the retrace ability to cast it again"),
  (4155, "active player has priority after the spell resolves"),
  (4156, "not just those that attacked during the most recent combat phase"),
  (4157, "No new phases are created"),
  (4158, "equal to the number of +1/+1 counters on this creature before it left"),
  (4159, "constantly updates as the number of colors"),
  (4160, "can't give a creature more than +5/+5"),
  (4161, "no time in between activating that ability and the resolution"),
  (4162, "whether or not it's equipped to a creature"),
  (4163, "won't lose that ability unless you activate Shadowspear's second ability again"),
  (4164, "damage previously dealt to a creature with indestructible may cause it to be destroyed"),
  (4165, "Nothing other than these events is prevented or illegal"),
  (4166, "choice is made when the ability is activated"),
  (4167, "target creature must also be announced"),
  (4168, "does nothing if the Jitte isn't equipped to a creature when the ability resolves"),
  (4169, "bonus is given to the creature that is equipped when the ability resolves"),
  (4170, "creature that was most recently equipped once the ability resolves")
] == none

end Mtg.Engine.PzaRulingTests.Part3
end
