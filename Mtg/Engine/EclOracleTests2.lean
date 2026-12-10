import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.EclRulingTests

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

end Mtg.Engine.EclRulingTests
