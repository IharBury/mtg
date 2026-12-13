import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommanderAcorn
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from MbaOracleTests.lean
/-!
# Mystery Booster Commander Edition (Acorn) (MBA) Oracle rulings table invariants

Every official Gatherer judge ruling for *Mystery Booster Commander Edition
(Acorn)* (MBA) is recorded in `uniqueOracleRulings`. Full MBA catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for MBA rulings live in `Mtg.Engine.MbaOracleTests2`,
`Mtg.Engine.MbaOracleTests3`, and
`Mtg.Engine.Tests.MysteryBoosterCommanderAcorn`.
-/

namespace Mtg.Engine.MbaRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueMbaOracleRulingCount == 45
#guard uniqueMbaOracleRulings.all (fun r => (mbaRuling r.id).id == r.id)
#guard uniqueMbaOracleRulings.all (fun r => r.sets.any (· == "mba"))
#guard (uniqueMbaOracleRulings.filter (fun r => r.id ≥ 1924)).size == 40

end Mtg.Engine.MbaRulingTests.Part1

-- Merged from MbaOracleTests2.lean
/-
# Engine behavior for Mystery Booster Commander Edition (Acorn) (MBA) judge rulings (part 2)

Live `Game` checks for official Gatherer Oracle rulings `1946–1963` on MBA cards
(`Pearl Collector`, `Overcooked`, `Sapphire Collector`, `Jet Collector`, and
`Euru, Acorn Scrounger`), tagged with their ids in `uniqueOracleRulings`.
-/

namespace Mtg.Engine.MbaRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbaMain2 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-- Advance strictly past the current step until `p`'s next `precombatMain` with empty stack. -/
private def nextMainOf2 (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "nextMainOf2 fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

/-- Advance strictly past the current step until the next `postcombatMain`. -/
private def nextPostMain (g : Game) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "nextPostMain fuel exhausted"
    | n + 1 =>
      if left && g.step == .postcombatMain && g.pending == .none then g
      else
        let left' := left || g.step != .postcombatMain
        go (applyIdle g) left' n
  go g false 120

/-!
## 1946–1949 — Pearl Collector
-/

#guard (mbaRuling 1946).comment.contains "only at the beginning of the second main phase you have in a turn"
#guard (mbaRuling 1947).comment.contains "haven't gained 4 or more life this turn when your second main phase begins"
#guard (mbaRuling 1948).comment.contains "Perpetual modifications persist beyond zone changes"
#guard (mbaRuling 1949).comment.contains "Multiple instances of lifelink on a single object are redundant"

/- Rulings 1946, 1947:
- 1947: Gaining only 3 life before the 2nd main phase does NOT trigger Pearl
  Collector; gaining additional life during the 2nd main phase doesn't trigger it.
- Normal trigger: gaining 4+ life before the 2nd main phase triggers at the
  beginning of the 2nd main phase, conjures Mox Pearl into hand, and triggers
  only once ever (gaining 4+ life next turn doesn't trigger again).
- 1946: When an extra combat + 3rd main phase occurs, gaining 4 life after the
  2nd main phase does NOT cause Pearl Collector to trigger at the beginning of
  the 3rd main phase. -/
#guard
  let gain3 := fromOracle ["Salve 3", "{W}", "Instant", "You gain 3 life."]
  let gain4 := fromOracle ["Salve 4", "{W}", "Instant", "You gain 4 life."]
  let extraMainSpell := fromOracle ["Extra Assault", "{R}", "Sorcery",
    "After this main phase, there is an additional combat phase followed by an additional main phase."]
  -- 1947: Gain 3 life in main 1 -> no trigger at start of main 2; gain 3 more in main 2 -> still no trigger!
  let gShort := addPermanent mbaMain2 pearlCollector ⟨0⟩ ⟨0⟩
  let gShort := addToHand (addToHand (withWhiteMana gShort ⟨0⟩ 4) gain3 ⟨0⟩) gain3 ⟨0⟩
  let gShort := passBoth (mustApply (mustApply gShort ⟨0⟩ (.cast (handCardNamed gShort ⟨0⟩ "Salve 3").id)) ⟨0⟩ .pay)
  let gShort := skipTo gShort .postcombatMain 40
  let noTrigAt3 := gShort.stack.isEmpty && !inHand gShort ⟨0⟩ "Mox Pearl"
  let gShort := passBoth (mustApply (mustApply gShort ⟨0⟩ (.cast (handCardNamed gShort ⟨0⟩ "Salve 3").id)) ⟨0⟩ .pay)
  let noLateTrig := !inHand gShort ⟨0⟩ "Mox Pearl"
  -- Normal trigger + once-ever: gain 4 life in main 1 -> conjures Mox Pearl in main 2; not again next turn!
  let gOk := addPermanent mbaMain2 pearlCollector ⟨0⟩ ⟨0⟩
  let gOk := addToHand (withWhiteMana gOk ⟨0⟩ 2) gain4 ⟨0⟩
  let gOk := passBoth (mustApply (mustApply gOk ⟨0⟩ (.cast (handCardNamed gOk ⟨0⟩ "Salve 4").id)) ⟨0⟩ .pay)
  let gOk := Idle.settle (skipTo gOk .postcombatMain 40) 20
  let conjuredOnce := inHand gOk ⟨0⟩ "Mox Pearl"
  let gNext := nextMainOf2 gOk ⟨0⟩
  let gNext := addToHand (withWhiteMana gNext ⟨0⟩ 2) gain4 ⟨0⟩
  let gNext := passBoth (mustApply (mustApply gNext ⟨0⟩ (.cast (handCardNamed gNext ⟨0⟩ "Salve 4").id)) ⟨0⟩ .pay)
  let gNext := Idle.settle (skipTo gNext .postcombatMain 40) 20
  let onlyOnce := ((gNext.handObjects ⟨0⟩).filter (·.name == "Mox Pearl")).size == 1
  -- 1946: 3rd main phase! Skip to 2nd main with 0 life gained -> no trigger; cast Extra Assault ->
  -- gain 4 life during extra combat -> advance to 3rd main phase -> MUST NOT trigger!
  let g3rd := addPermanent mbaMain2 pearlCollector ⟨0⟩ ⟨0⟩
  let g3rd := skipTo g3rd .postcombatMain 40 -- 2nd main phase, 0 life gained
  let noTrig2nd := g3rd.stack.isEmpty && !inHand g3rd ⟨0⟩ "Mox Pearl"
  let g3rd := addToHand (withRedMana g3rd ⟨0⟩ 2) extraMainSpell ⟨0⟩
  let g3rd := passBoth (mustApply (mustApply g3rd ⟨0⟩ (.cast (handCardNamed g3rd ⟨0⟩ "Extra Assault").id)) ⟨0⟩ .pay)
  let g3rd := skipTo g3rd .beginningOfCombat 40 -- additional combat phase
  let g3rd := addToHand (withWhiteMana g3rd ⟨0⟩ 2) gain4 ⟨0⟩
  let g3rd := passBoth (mustApply (mustApply g3rd ⟨0⟩ (.cast (handCardNamed g3rd ⟨0⟩ "Salve 4").id)) ⟨0⟩ .pay)
  let g3rd := nextPostMain g3rd -- 3rd main phase!
  let noTrig3rd := g3rd.step == .postcombatMain && g3rd.stack.isEmpty && !inHand g3rd ⟨0⟩ "Mox Pearl"
  noTrigAt3 && noLateTrig && conjuredOnce && onlyOnce && noTrig2nd && noTrig3rd

/- Rulings 1948, 1949:
- 1948: Pearl Collector's `{2}{W}` perpetually grants lifelink to another target
  creature (cannot target itself). That lifelink persists across cleanup/turn
  change, bounce to hand + recast, dying to graveyard + reanimation, and exile
  + flicker return!
- 1949: Multiple instances of lifelink on the same creature are redundant (a 2/2
  dealing 2 combat damage still gains only 2 life). -/
#guard
  let bounceCreat := fromOracle ["Bounce Creature", "{U}", "Instant", "Return target creature to its owner's hand."]
  let destroyCreat := fromOracle ["Kill Creature", "{B}", "Instant", "Destroy target creature."]
  let reanimate := fromOracle ["Rise Again", "{B}", "Sorcery", "Return target creature card from your graveyard to the battlefield."]
  let blink := fromOracle ["Blink Creature", "{W}", "Instant", "Exile target creature you control, then return that card to the battlefield under its owner's control."]
  let g0 := addPermanent (addPermanent mbaMain2 pearlCollector ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 6
  let pc := namedPermanent g0 "Pearl Collector"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- Can't target Pearl Collector itself ("Another target creature")
  let gSelfTry := mustApply g0 ⟨0⟩ (.activate pc.id 0)
  let cantTargetSelf := (gSelfTry.apply ⟨0⟩ (.target (.permanent pc.id))).isOk == false
  -- Grant perpetual lifelink to Grizzly Bears
  let g1 := passBoth (mustApply (mustApply gSelfTry ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let hasLifelinkNow := g1.hasLifelink (namedPermanent g1 "Grizzly Bears")
  -- Persists across turn cleanup
  let gNext := nextMainOf2 g1 ⟨0⟩
  let persistsNextTurn := gNext.hasLifelink (namedPermanent gNext "Grizzly Bears")
  -- Persists across bounce to hand + recast!
  let gBounce := addToHand (withBlueMana (withGreenMana gNext ⟨0⟩ 2) ⟨0⟩ 1) bounceCreat ⟨0⟩
  let gBounce := proposeTargeted gBounce ⟨0⟩ (handCardNamed gBounce ⟨0⟩ "Bounce Creature").id
    (.permanent (namedPermanent gBounce "Grizzly Bears").id)
  let gBounce := passBoth (mustApply gBounce ⟨0⟩ .pay)
  let gBounce := mustApply gBounce ⟨0⟩ (.cast (handCardNamed gBounce ⟨0⟩ "Grizzly Bears").id)
  let gBounce := passBoth (mustApply gBounce ⟨0⟩ .pay)
  let persistsBounce := gBounce.hasLifelink (namedPermanent gBounce "Grizzly Bears")
  -- Persists across dying to graveyard + reanimation!
  let gDie := addToHand (addToHand (withBlackMana gNext ⟨0⟩ 2) destroyCreat ⟨0⟩) reanimate ⟨0⟩
  let gDie := proposeTargeted gDie ⟨0⟩ (handCardNamed gDie ⟨0⟩ "Kill Creature").id
    (.permanent (namedPermanent gDie "Grizzly Bears").id)
  let gDie := passBoth (mustApply gDie ⟨0⟩ .pay)
  let bearGy := graveyardCard gDie ⟨0⟩ "Grizzly Bears"
  let gDie := proposeTargeted gDie ⟨0⟩ (handCardNamed gDie ⟨0⟩ "Rise Again").id (.card bearGy.id)
  let gDie := passBoth (mustApply gDie ⟨0⟩ .pay)
  let persistsDies := gDie.hasLifelink (namedPermanent gDie "Grizzly Bears")
  -- Persists across exile + return to battlefield!
  let gExile := addToHand (withWhiteMana gNext ⟨0⟩ 1) blink ⟨0⟩
  let gExile := proposeTargeted gExile ⟨0⟩ (handCardNamed gExile ⟨0⟩ "Blink Creature").id
    (.permanent (namedPermanent gExile "Grizzly Bears").id)
  let gExile := passBoth (mustApply gExile ⟨0⟩ .pay)
  let persistsExile := gExile.hasLifelink (namedPermanent gExile "Grizzly Bears")
  -- 1949: Activate Pearl Collector a second time on Grizzly Bears (now 2 instances of lifelink)
  -- and attack unblocked -> gains only 2 life (not 4)!
  let gRedund := withWhiteMana g1 ⟨0⟩ 3
  let gRedund := mustApply gRedund ⟨0⟩ (.activate (namedPermanent gRedund "Pearl Collector").id 0)
  let gRedund := mustApply gRedund ⟨0⟩ (.target (.permanent (namedPermanent gRedund "Grizzly Bears").id))
  let gRedund := passBoth (mustApply gRedund ⟨0⟩ .pay)
  let lifeBefore := (gRedund.player ⟨0⟩).life
  let gRedund := attackWith gRedund #["Grizzly Bears"]
  let redundantLifelink := (gRedund.player ⟨0⟩).life == lifeBefore + 2
  cantTargetSelf && hasLifelinkNow && persistsNextTurn && persistsBounce &&
    persistsDies && persistsExile && redundantLifelink

/-!
## 1950–1953 — Overcooked
-/

#guard (mbaRuling 1950).comment.contains "still resolve while Overcooked is on the battlefield"
#guard (mbaRuling 1951).comment.contains "higher than the player's current life total"
#guard (mbaRuling 1952).comment.contains "won't get more powerful if more than two permanents entered"
#guard (mbaRuling 1953).comment.contains "don't need to remain on the battlefield or under your control"

/- Rulings 1950, 1951, 1952, 1953:
- 1950: With Overcooked on battlefield, a spell that gains 3 life and draws a
  card still resolves: player gains 0 life, and still draws the card.
- 1951: Setting life total to a higher number (10 -> 20) does nothing (stays 10)
  while Overcooked is out; setting life total to a lower number (20 -> 10) works.
- 1952: Celebration with 1 nonland (+ a land!) -> creates a Food token, NOT Food
  Fight; with 2 nonlands -> conjures 1 Food Fight; with 3 nonlands -> still
  conjures only 1 Food Fight (not 2!).
- 1953: Two nonlands enter under your control, then one dies and the other
  changes control to opponent -> Celebration STILL conjures Food Fight! -/
#guard
  let gainAndDraw := fromOracle ["Revitalize Test", "{1}{W}", "Instant", "You gain 3 life. Draw a card."]
  let setTo20 := fromOracle ["Set Twenty", "{W}", "Sorcery", "Your life total becomes 20."]
  let setTo10 := fromOracle ["Set Ten", "{B}", "Sorcery", "Your life total becomes 10."]
  let destroyCreat := fromOracle ["Murder Nonland", "{B}", "Instant", "Destroy target creature."]
  let giveControl := fromOracle ["Donate Bear", "{U}", "Sorcery", "Target opponent gains control of target creature you control."]
  let gBase := addPermanent mbaMain2 overcooked ⟨0⟩ ⟨0⟩
  -- 1950: Gain life + draw card resolves -> 0 life gained, 1 card drawn
  let g1950 := addToHand (withWhiteMana gBase ⟨0⟩ 2) gainAndDraw ⟨0⟩
  let handBefore := handSize g1950 ⟨0⟩
  let g1950 := passBoth (mustApply (mustApply g1950 ⟨0⟩ (.cast (handCardNamed g1950 ⟨0⟩ "Revitalize Test").id)) ⟨0⟩ .pay)
  let r1950Ok := (g1950.player ⟨0⟩).life == 20 && handSize g1950 ⟨0⟩ == handBefore -- -1 cast +1 drawn
  -- 1951: Set life lower (20 -> 10) works; then set life higher (10 -> 20) does nothing (stays 10)!
  let g1951 := addToHand (addToHand (withBlackMana (withWhiteMana gBase ⟨0⟩ 1) ⟨0⟩ 1) setTo10 ⟨0⟩) setTo20 ⟨0⟩
  let g1951 := passBoth (mustApply (mustApply g1951 ⟨0⟩ (.cast (handCardNamed g1951 ⟨0⟩ "Set Ten").id)) ⟨0⟩ .pay)
  let loweredOk := (g1951.player ⟨0⟩).life == 10
  let g1951 := passBoth (mustApply (mustApply g1951 ⟨0⟩ (.cast (handCardNamed g1951 ⟨0⟩ "Set Twenty").id)) ⟨0⟩ .pay)
  let higherBlockedOk := (g1951.player ⟨0⟩).life == 10
  -- 1952a: 1 nonland + 1 land entered -> Food token, NOT Food Fight
  let g1Non := enterPermanent (enterPermanent gBase grizzlyBears ⟨0⟩) plains ⟨0⟩
  let g1Non := passBoth (skipTo g1Non .end 40)
  let oneNonlandGivesFood := !onBattlefield g1Non "Food Fight" &&
    (g1Non.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g1Non.hasSubtype o .food)
  -- 1952b: 3 nonlands entered -> still exactly 1 Food Fight, 0 Food tokens
  let g3Non := enterPermanent (enterPermanent (enterPermanent gBase grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩
  let g3Non := passBoth (skipTo g3Non .end 40)
  let threeNonlandsGivesOneFF := ((g3Non.permanentsOf ⟨0⟩).filter (·.name == "Food Fight")).size == 1 &&
    !(g3Non.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g3Non.hasSubtype o .food)
  -- 1953: 2 nonlands enter, then one dies and one changes control to opponent -> STILL conjures Food Fight!
  let bearA := fromOracle ["Bear Alpha", "{1}{G}", "Creature — Bear", "2/2"]
  let bearB := fromOracle ["Bear Beta", "{1}{G}", "Creature — Bear", "2/2"]
  let g1953 := enterPermanent (enterPermanent gBase bearA ⟨0⟩) bearB ⟨0⟩
  let g1953 := addToHand (addToHand (withBlackMana (withBlueMana g1953 ⟨0⟩ 1) ⟨0⟩ 1) destroyCreat ⟨0⟩) giveControl ⟨0⟩
  let g1953 := proposeTargeted g1953 ⟨0⟩ (handCardNamed g1953 ⟨0⟩ "Murder Nonland").id
    (.permanent (namedPermanent g1953 "Bear Alpha").id)
  let g1953 := passBoth (mustApply g1953 ⟨0⟩ .pay)
  let g1953 := mustApply g1953 ⟨0⟩ (.cast (handCardNamed g1953 ⟨0⟩ "Donate Bear").id)
  let g1953 := mustApply g1953 ⟨0⟩ (.target (.player ⟨1⟩))
  let g1953 := mustApply g1953 ⟨0⟩ (.target (.permanent (namedPermanent g1953 "Bear Beta").id))
  let g1953 := passBoth (mustApply g1953 ⟨0⟩ .pay)
  let departedAndDonated := !onBattlefield g1953 "Bear Alpha" &&
    g1953.controllerOf (namedPermanent g1953 "Bear Beta") == some ⟨1⟩
  let g1953 := passBoth (skipTo g1953 .end 40)
  let r1953Ok := departedAndDonated && onBattlefield g1953 "Food Fight"
  r1950Ok && loweredOk && higherBlockedOk && oneNonlandGivesFood && threeNonlandsGivesOneFF && r1953Ok

/-!
## 1954–1958 — Sapphire Collector
-/

#guard (mbaRuling 1954).comment.contains "doesn't matter whether Sapphire Collector was on the battlefield when your first noncreature spell was cast"
#guard (mbaRuling 1955).comment.contains "still choose the value of X as part of casting the spell and pay that cost"
#guard (mbaRuling 1956).comment.contains "can't pay any alternative costs"
#guard (mbaRuling 1957).comment.contains "multiple instances of flashback, you may choose any of its flashback costs"
#guard (mbaRuling 1958).comment.contains "card with no mana cost gains flashback, it has no flashback cost"

/- Rulings 1954, 1955:
- 1954: Cast 1st noncreature spell BEFORE Sapphire Collector enters, then enter
  Sapphire Collector, then cast 2nd noncreature spell -> triggers & conjures
  Mox Sapphire! If Sapphire Collector enters AFTER 2nd noncreature spell, a 3rd
  does NOT trigger it. Also triggers only once ever.
- 1955: Grant flashback to an `{X}{R}` burn spell in graveyard -> cast with
  flashback choosing `X = 3` and paying `{3}{R}` -> deals 3 damage & exiles. -/
#guard
  let opt := fromOracle ["Mini Opt", "{U}", "Instant", "Draw a card."]
  let xBurn := fromOracle ["Blaze Test", "{X}{R}", "Sorcery", "Blaze Test deals X damage to any target."]
  -- 1954a: 1st noncreature spell before Sapphire Collector enters, 2nd while on battlefield -> Mox Sapphire!
  let g1 := addToHand (addToHand (withBlueMana mbaMain2 ⟨0⟩ 4) opt ⟨0⟩) opt ⟨0⟩
  let g1 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay)
  let g1 := addPermanent g1 sapphireCollector ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay) 20
  let triggeredLateEntry := inHand g1 ⟨0⟩ "Mox Sapphire"
  -- Once-ever: casting 2 noncreature spells next turn does NOT conjure a second Mox Sapphire!
  let gOnce := nextMainOf2 g1 ⟨0⟩
  let gOnce := addToHand (addToHand (withBlueMana gOnce ⟨0⟩ 4) opt ⟨0⟩) opt ⟨0⟩
  let gOnce := Idle.settle (mustApply (mustApply gOnce ⟨0⟩ (.cast (handCardNamed gOnce ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay) 20
  let gOnce := Idle.settle (mustApply (mustApply gOnce ⟨0⟩ (.cast (handCardNamed gOnce ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay) 20
  let onlyOnce := ((gOnce.handObjects ⟨0⟩).filter (·.name == "Mox Sapphire")).size == 1
  -- 1954b: 2 noncreature spells cast BEFORE Sapphire Collector enters, then 3rd -> does NOT trigger!
  let gMissed := addToHand (addToHand (addToHand (withBlueMana mbaMain2 ⟨0⟩ 4) opt ⟨0⟩) opt ⟨0⟩) opt ⟨0⟩
  let gMissed := passBoth (mustApply (mustApply gMissed ⟨0⟩ (.cast (handCardNamed gMissed ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay)
  let gMissed := passBoth (mustApply (mustApply gMissed ⟨0⟩ (.cast (handCardNamed gMissed ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay)
  let gMissed := addPermanent gMissed sapphireCollector ⟨0⟩ ⟨0⟩
  let gMissed := Idle.settle (mustApply (mustApply gMissed ⟨0⟩ (.cast (handCardNamed gMissed ⟨0⟩ "Mini Opt").id)) ⟨0⟩ .pay) 20
  let missedSecondNoTrig := !inHand gMissed ⟨0⟩ "Mox Sapphire"
  -- 1955: X spell granted flashback -> choose X = 3, pay {3}{R}, deals 3 damage, exiled!
  let gX := addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩
  let gX := addToGraveyard gX xBurn ⟨0⟩
  let gX := withRedMana (withBlueMana gX ⟨0⟩ 3) ⟨0⟩ 4
  let sc := namedPermanent gX "Sapphire Collector"
  let blazeGy := graveyardCard gX ⟨0⟩ "Blaze Test"
  let gX := mustApply gX ⟨0⟩ (.activate sc.id 0)
  let gX := mustApply gX ⟨0⟩ (.target (.card blazeGy.id))
  let gX := passBoth (mustApply gX ⟨0⟩ .pay)
  let gX := mustApply gX ⟨0⟩ (.cast blazeGy.id)
  let gX := mustApply gX ⟨0⟩ (.chooseX 3)
  let gX := mustApply gX ⟨0⟩ (.target (.player ⟨1⟩))
  let gX := Idle.settle (mustApply gX ⟨0⟩ .pay) 20
  let xFlashbackOk := (gX.player ⟨1⟩).life == 17 && !(exiledCopies gX "Blaze Test").isEmpty
  triggeredLateEntry && onlyOnce && missedSecondNoTrig && xFlashbackOk

/- Rulings 1956, 1957, 1958:
- 1956: Casting via flashback allows optional additional costs (Kicker),
  requires mandatory additional costs ("As an additional cost to cast this
  spell, sacrifice a creature"), and forbids paying other alternative costs.
- 1957: A card with printed `Flashback {4}{R}` granted a second flashback
  `{1}{R}` by Sapphire Collector prompts `.flashbackCost` so the player can
  choose either flashback cost (`{1}{R}` or `{4}{R}`).
- 1958: A sorcery card with NO mana cost (`ManaCost.empty`) granted flashback
  has no flashback cost and cannot be cast from the graveyard. -/
#guard
  let kickedSpell := fromOracle ["Kick Shrink", "{B}", "Sorcery", "Kicker {1}",
    "Target creature gets -2/-2 until end of turn. If this spell was kicked, that creature gets -6/-6 until end of turn instead."]
  let bigTarget := fromOracle ["Big Beast", "{3}{G}", "Creature — Beast", "4/4"]
  let sacSpell := fromOracle ["Sac Draw", "{B}", "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature.", "Draw two cards."]
  let altSpell := fromOracle ["Alt Spell", "{2}{W}", "Instant",
    "You may sacrifice a nontoken white creature rather than pay this spell's mana cost.",
    "You gain 2 life."]
  let whiteBear := fromOracle ["White Knight Test", "{W}", "Creature — Human", "2/2"]
  let dualFbSpell := fromOracle ["Dual Flash", "{1}{R}", "Sorcery",
    "Dual Flash deals 2 damage to any target.", "Flashback {4}{R}"]
  let noManaCostSpell : CardDef :=
    { (fromOracle ["Ancestral Vision Test", "{U}", "Sorcery", "Draw three cards."]) with
      manaCost := ManaCost.empty }
  -- 1956a: Kicker CAN be paid when casting via Sapphire Collector's flashback (kicked -6/-6 kills 4/4)!
  let gKick := addPermanent (addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩) bigTarget ⟨1⟩ ⟨1⟩
  let gKick := addToGraveyard gKick kickedSpell ⟨0⟩
  let gKick := withBlackMana (withBlueMana gKick ⟨0⟩ 3) ⟨0⟩ 2
  let kGy := graveyardCard gKick ⟨0⟩ "Kick Shrink"
  let gKick := passBoth (mustApply (mustApply (mustApply gKick ⟨0⟩
    (.activate (namedPermanent gKick "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card kGy.id))) ⟨0⟩ .pay)
  let gKick := mustApply gKick ⟨0⟩ (.cast kGy.id)
  let gKick := mustApply gKick ⟨0⟩ (.announceKicker true) -- pay kicker {1}
  let gKick := mustApply gKick ⟨0⟩ (.target (.permanent (namedPermanent gKick "Big Beast").id))
  let gKick := Idle.settle (mustApply gKick ⟨0⟩ .pay) 20
  let kickerWithFbOk := !onBattlefield gKick "Big Beast" && !(exiledCopies gKick "Kick Shrink").isEmpty
  -- 1956b: Mandatory sacrifice additional cost MUST be paid (works by sacrificing Sapphire Collector)!
  let gSacNo := addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩
  let gSacNo := addToGraveyard gSacNo sacSpell ⟨0⟩
  let gSacNo := withBlackMana (withBlueMana gSacNo ⟨0⟩ 3) ⟨0⟩ 2
  let sGy := graveyardCard gSacNo ⟨0⟩ "Sac Draw"
  let gSacNo := passBoth (mustApply (mustApply (mustApply gSacNo ⟨0⟩
    (.activate (namedPermanent gSacNo "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card sGy.id))) ⟨0⟩ .pay)
  let handBeforeSac := handSize gSacNo ⟨0⟩
  let gSacYes := mustApply gSacNo ⟨0⟩ (.cast sGy.id)
  let gSacYes := mustApply gSacYes ⟨0⟩ .pay
  let gSacYes := Idle.settle (mustApply gSacYes ⟨0⟩ (.sacrifice (namedPermanent gSacYes "Sapphire Collector").id)) 20
  let mandatorySacOk := !onBattlefield gSacYes "Sapphire Collector" &&
    handSize gSacYes ⟨0⟩ == handBeforeSac + 2 && !(exiledCopies gSacYes "Sac Draw").isEmpty
  -- 1956c: Alternative cost CANNOT be paid with flashback (0 white mana + nontoken white creature
  -- cannot pay alt cost to cast Alt Spell via flashback!).
  let gAlt := addPermanent (addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩) whiteBear ⟨0⟩ ⟨0⟩
  let gAlt := addToGraveyard gAlt altSpell ⟨0⟩
  let gAlt := withBlueMana gAlt ⟨0⟩ 3
  let aGy := graveyardCard gAlt ⟨0⟩ "Alt Spell"
  let gAlt := passBoth (mustApply (mustApply (mustApply gAlt ⟨0⟩
    (.activate (namedPermanent gAlt "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card aGy.id))) ⟨0⟩ .pay)
  let gAltCast := mustApply gAlt ⟨0⟩ (.cast aGy.id)
  let gAltRev := mustApply gAltCast ⟨0⟩ .pay
  let noAltOfferedWithFb := gAltCast.pending == .activateManaAbilities ⟨0⟩ &&
    gAltRev.stack.isEmpty && (gAltRev.player ⟨0⟩).life == 20 &&
    onBattlefield gAltRev "White Knight Test"
  -- 1957: Dual Flash has printed Flashback {4}{R} + Sapphire Collector grants Flashback {1}{R}.
  -- Casting prompts `.flashbackCost` with both options; choosing {1}{R} pays only {1}{R}!
  let gDual := addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩
  let gDual := addToGraveyard gDual dualFbSpell ⟨0⟩
  let gDual := withRedMana (withBlueMana gDual ⟨0⟩ 3) ⟨0⟩ 2 -- exactly {1}{R}, NOT enough for {4}{R}!
  let dGy := graveyardCard gDual ⟨0⟩ "Dual Flash"
  let gDual := passBoth (mustApply (mustApply (mustApply gDual ⟨0⟩
    (.activate (namedPermanent gDual "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card dGy.id))) ⟨0⟩ .pay)
  let gDual := mustApply gDual ⟨0⟩ (.cast dGy.id)
  let (promptedTwoFb, cheapIdx) := match gDual.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.flashbackCost opts)) =>
      let idx := (List.range opts.size).find? (fun i => (opts[i]! : CostSpec).mana == ManaCost.ofGenericAndColors 1 [.red])
      (opts.size == 2 && idx.isSome, idx.getD 0)
    | _ => (false, 0)
  let gDual := mustApply gDual ⟨0⟩ (.chooseMode cheapIdx)
  let gDual := mustApply gDual ⟨0⟩ (.target (.player ⟨1⟩))
  let gDual := Idle.settle (mustApply gDual ⟨0⟩ .pay) 20
  let dualFbOk := promptedTwoFb && (gDual.player ⟨1⟩).life == 18 && !(exiledCopies gDual "Dual Flash").isEmpty
  -- 1958: Card with NO mana cost granted flashback CANNOT be cast from graveyard!
  let gNoCost := addPermanent mbaMain2 sapphireCollector ⟨0⟩ ⟨0⟩
  let gNoCost := addToGraveyard gNoCost noManaCostSpell ⟨0⟩
  let gNoCost := withBlueMana gNoCost ⟨0⟩ 5
  let nGy := graveyardCard gNoCost ⟨0⟩ "Ancestral Vision Test"
  let gNoCost := passBoth (mustApply (mustApply (mustApply gNoCost ⟨0⟩
    (.activate (namedPermanent gNoCost "Sapphire Collector").id 0)) ⟨0⟩ (.target (.card nGy.id))) ⟨0⟩ .pay)
  let noManaCostUncastable := (gNoCost.apply ⟨0⟩ (.cast nGy.id)).isOk == false
  kickerWithFbOk && mandatorySacOk && noAltOfferedWithFb && dualFbOk && noManaCostUncastable

/-!
## 1959–1962 — Jet Collector
-/

#guard (mbaRuling 1959).comment.contains "only at the beginning of the second main phase you have in a turn"
#guard (mbaRuling 1960).comment.contains "aren't four or more cards in your graveyard when your second main phase begins"
#guard (mbaRuling 1961).comment.contains "since the ability already triggered, it won't trigger again in your future second main phases"
#guard (mbaRuling 1962).comment.contains "X is 0 for the purpose of determining its mana value"

/- Rulings 1959, 1960, 1961, 1962:
- 1960: With only 3 cards in graveyard at start of 2nd main -> does NOT trigger;
  adding a 4th card during 2nd main does NOT trigger it retroactively.
- 1959: With 3 cards in gy at start of 2nd main, casting an extra-combat +
  3rd-main spell puts a 4th card into graveyard, yet at the beginning of the
  3rd main phase Jet Collector does NOT trigger!
- 1961: With 4 cards in graveyard at start of 2nd main -> Jet Collector
  triggers! Exiling a graveyard card in response makes the intervening-if fail
  on resolution (no Mox Jet conjured), AND because the ability already triggered
  once, on the NEXT turn's 2nd main phase with 4+ cards in graveyard it does NOT
  trigger again!
- 1962: A creature card in graveyard with `{X}{G}` mana cost has MV 1 (X = 0),
  so Jet Collector returns it with `X = 1` (`{1}{B}`), and rejects `X = 0` / `X = 2`. -/
#guard
  let extraMainSpell := fromOracle ["Extra Main Gy", "{R}", "Sorcery",
    "After this main phase, there is an additional combat phase followed by an additional main phase."]
  let gyExiler := fromOracle ["Relic Exiler", "{1}", "Artifact",
    "{T}: Exile target card from your graveyard."]
  let xHydra := fromOracle ["X Hydra", "{X}{G}", "Creature — Hydra", "1/1"]
  -- 1960 & 1959: 3 cards in gy at 2nd main -> no trigger; casting Extra Main Gy puts 4th card in gy,
  -- yet neither during 2nd main nor at start of 3rd main does Jet Collector trigger!
  let g3 := addPermanent mbaMain2 jetCollector ⟨0⟩ ⟨0⟩
  let g3 := addToGraveyard (addToGraveyard (addToGraveyard g3 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let g3 := skipTo g3 .postcombatMain 40
  let noTrigAt3Gy := g3.stack.isEmpty && !inHand g3 ⟨0⟩ "Mox Jet"
  let g3 := addToHand (withRedMana g3 ⟨0⟩ 2) extraMainSpell ⟨0⟩
  let g3 := passBoth (mustApply (mustApply g3 ⟨0⟩ (.cast (handCardNamed g3 ⟨0⟩ "Extra Main Gy").id)) ⟨0⟩ .pay)
  let fourCardsNow := (g3.player ⟨0⟩).graveyard.size == 4 && !inHand g3 ⟨0⟩ "Mox Jet"
  let g3 := nextPostMain g3 -- 3rd main phase with 4 cards in gy!
  let noTrig3rdMain := g3.step == .postcombatMain && g3.stack.isEmpty && !inHand g3 ⟨0⟩ "Mox Jet"
  -- 1961: 4 cards in gy at 2nd main -> triggers; exile 1 gy card in response -> fails on resolution (no Mox Jet),
  -- AND does NOT trigger again on next turn's 2nd main even with 4+ cards in gy!
  let gF := addPermanent (addPermanent mbaMain2 jetCollector ⟨0⟩ ⟨0⟩) gyExiler ⟨0⟩ ⟨0⟩
  let gF := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard gF plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩
  let gF := skipTo gF .postcombatMain 40
  let trigAt4 := gF.stack.size == 1
  let exiler := namedPermanent gF "Relic Exiler"
  let gF := mustApply gF ⟨0⟩ (.activate exiler.id 0)
  let gF := mustApply gF ⟨0⟩ (.target (.card (graveyardCard gF ⟨0⟩ "Plains").id))
  let gF := Idle.settle gF 20 -- Relic Exiler exiles Plains (3 left in gy), then Jet Collector trigger fizzles!
  let fizzledNoMox := (gF.player ⟨0⟩).graveyard.size == 3 && !inHand gF ⟨0⟩ "Mox Jet"
  -- Advance to Player 0's NEXT turn 2nd main with 4 cards in graveyard -> MUST NOT trigger again!
  let gFNext := addToGraveyard gF forest ⟨0⟩
  let gFNext := skipTo (nextMainOf2 gFNext ⟨0⟩) .postcombatMain 40
  let spentOnceEver := (gFNext.player ⟨0⟩).graveyard.size >= 4 &&
    gFNext.stack.isEmpty && !inHand gFNext ⟨0⟩ "Mox Jet"
  -- 1962: X Hydra ({X}{G}) has MV 1 in graveyard -> X=0 rejected, X=2 rejected, X=1 returns it with finality counter!
  let gHydra := addPermanent mbaMain2 jetCollector ⟨0⟩ ⟨0⟩
  let gHydra := addToGraveyard gHydra xHydra ⟨0⟩
  let gHydra := withBlackMana gHydra ⟨0⟩ 4
  let jc := namedPermanent gHydra "Jet Collector"
  let hydraGy := graveyardCard gHydra ⟨0⟩ "X Hydra"
  let x0Rejected := ((mustApply (mustApply gHydra ⟨0⟩ (.activate jc.id 0)) ⟨0⟩ (.chooseX 0)).apply
    ⟨0⟩ (.target (.card hydraGy.id))).isOk == false
  let x2Rejected := ((mustApply (mustApply gHydra ⟨0⟩ (.activate jc.id 0)) ⟨0⟩ (.chooseX 2)).apply
    ⟨0⟩ (.target (.card hydraGy.id))).isOk == false
  let gHydraOk := mustApply (mustApply (mustApply gHydra ⟨0⟩ (.activate jc.id 0)) ⟨0⟩ (.chooseX 1))
    ⟨0⟩ (.target (.card hydraGy.id))
  let gHydraOk := passBoth (mustApply gHydraOk ⟨0⟩ .pay)
  let hydraReturned := onBattlefield gHydraOk "X Hydra" &&
    (namedPermanent gHydraOk "X Hydra").status.counterCount .finality == 1
  noTrigAt3Gy && fourCardsNow && noTrig3rdMain && trigAt4 &&
    fizzledNoMox && spentOnceEver && x0Rejected && x2Rejected && hydraReturned

/-!
## 1963 — Euru, Acorn Scrounger
-/

#guard (mbaRuling 1963).comment.contains "don't have enough cards in your graveyard or a Food on the battlefield, you can't choose to forage"

/- Ruling 1963: When Euru enters and you have fewer than 3 cards in your
graveyard (here 2) and control no Food, you cannot choose to forage: the ETB
resolves automatically without conjuring Chitterspitter. -/
#guard
  let g := addToGraveyard (addToGraveyard mbaMain2 plains ⟨0⟩) island ⟨0⟩
  let g := mshEnter g euruAcornScrounger
  let g := passBoth g -- Euru's ETB resolves immediately since neither forage option is payable
  g.pending == .none && !onBattlefield g "Chitterspitter" &&
    (g.player ⟨0⟩).graveyard.size == 2 && g.log.any (·.contains "can't forage")

end Mtg.Engine.MbaRulingTests.Part2

-- Merged from MbaOracleTests3.lean
/-
# Engine behavior for Mystery Booster Commander Edition (Acorn) (MBA) judge rulings (part 3)

Live `Game` checks for shared rulings `383–387` and new rulings `1924–1945`
(general conjure rules, `Case of the Lost Witness`, `Emerald Collector`, and
`Oracle of the Alpha`), tagged with their ids in `uniqueOracleRulings`.

Table invariants live in `Mtg.Engine.MbaOracleTests`; rulings `1946–1963`
(`Pearl Collector`, `Overcooked`, `Sapphire Collector`, `Jet Collector`, and
`Euru, Acorn Scrounger`) live in `Mtg.Engine.MbaOracleTests2`.
-/

namespace Mtg.Engine.MbaRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbaMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-- Advance strictly past the current step until `p`'s next `precombatMain` with empty stack. -/
private def nextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "nextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240


/-!
## 383–385, 387 — Finality counters (`Jet Collector`)
-/

#guard (mbaRuling 383).comment.contains "Finality counters aren't keyword counters"
#guard (mbaRuling 384).comment.contains "zones other than the graveyard from the battlefield"
#guard (mbaRuling 385).comment.contains "Finality counters work on any permanent"
#guard (mbaRuling 387).comment.contains "Multiple finality counters on a single permanent are redundant"

/- Rulings 383, 384, 385, 387:
- 383: Jet Collector returns Grizzly Bears with a finality counter; even after
  Bears loses all abilities, dying exiles it instead of going to the graveyard.
- 384: Returning a permanent with a finality counter from battlefield to hand
  puts it into hand normally (not exile).
- 385: A noncreature permanent (artifact) with a finality counter is exiled
  when destroyed instead of going to the graveyard.
- 387: Multiple finality counters on one permanent are redundant (still exiled
  once when it would die). -/
#guard
  let destroyCreat := fromOracle ["Murder Bear", "{B}", "Instant", "Destroy target creature."]
  let loseAb := fromOracle ["Strip Abilities", "{U}", "Instant", "Target creature loses all abilities until end of turn."]
  let bounceCreat := fromOracle ["Bounce Bear", "{U}", "Instant", "Return target creature to its owner's hand."]
  let destroyArt := fromOracle ["Smash Relic", "{G}", "Instant", "Destroy target artifact."]
  let simpleRelic := fromOracle ["Relic Box", "{1}", "Artifact"]
  -- Jet Collector returns Grizzly Bears (MV 2) with a finality counter using X = 2 ({2}{B}).
  let g0 := addPermanent mbaMain jetCollector ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard g0 grizzlyBears ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 3
  let jc := namedPermanent g0 "Jet Collector"
  let bearGy := graveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.activate jc.id 0)
  let g1 := mustApply g1 ⟨0⟩ (.chooseX 2)
  let g1 := mustApply g1 ⟨0⟩ (.target (.card bearGy.id))
  let g1 := passBoth (mustApply g1 ⟨0⟩ .pay)
  let bear1 := namedPermanent g1 "Grizzly Bears"
  let hasFinality := bear1.status.counterCount .finality == 1
  -- Ruling 383: strip all abilities from Bears, then destroy it -> exiled!
  let g383 := addToHand (addToHand (withBlueMana (withBlackMana g1 ⟨0⟩ 1) ⟨0⟩ 1) loseAb ⟨0⟩) destroyCreat ⟨0⟩
  let g383 := proposeTargeted g383 ⟨0⟩ (handCardNamed g383 ⟨0⟩ "Strip Abilities").id (.permanent bear1.id)
  let g383 := passBoth (mustApply g383 ⟨0⟩ .pay)
  let g383 := proposeTargeted g383 ⟨0⟩ (handCardNamed g383 ⟨0⟩ "Murder Bear").id (.permanent bear1.id)
  let g383 := passBoth (mustApply g383 ⟨0⟩ .pay)
  let exiledAfterLoseAb := !(exiledCopies g383 "Grizzly Bears").isEmpty &&
    !((g383.player ⟨0⟩).graveyard.any fun id => (g383.object! id).name == "Grizzly Bears")
  -- Ruling 384: bounce Bears with finality counter -> goes to hand, NOT exile!
  let g384 := addToHand (withBlueMana g1 ⟨0⟩ 1) bounceCreat ⟨0⟩
  let g384 := proposeTargeted g384 ⟨0⟩ (handCardNamed g384 ⟨0⟩ "Bounce Bear").id (.permanent bear1.id)
  let g384 := passBoth (mustApply g384 ⟨0⟩ .pay)
  let bouncedToHand := inHand g384 ⟨0⟩ "Grizzly Bears" && (exiledCopies g384 "Grizzly Bears").isEmpty
  -- Ruling 385: noncreature artifact with a finality counter -> exiled when destroyed!
  let g385 := addPermanent mbaMain simpleRelic ⟨0⟩ ⟨0⟩
  let relic := namedPermanent g385 "Relic Box"
  let g385 := g385.recordPutCounters relic.id .finality 1 (byPlayer := some ⟨0⟩)
  let g385 := addToHand (withGreenMana g385 ⟨0⟩ 1) destroyArt ⟨0⟩
  let g385 := proposeTargeted g385 ⟨0⟩ (handCardNamed g385 ⟨0⟩ "Smash Relic").id (.permanent relic.id)
  let g385 := passBoth (mustApply g385 ⟨0⟩ .pay)
  let artifactExiled := !(exiledCopies g385 "Relic Box").isEmpty
  -- Ruling 387: two finality counters on Bears -> redundant, still exiled once.
  let g387 := g1.recordPutCounters bear1.id .finality 1 (byPlayer := some ⟨0⟩)
  let twoCounters := (namedPermanent g387 "Grizzly Bears").status.counterCount .finality == 2
  let g387 := addToHand (withBlackMana g387 ⟨0⟩ 1) destroyCreat ⟨0⟩
  let g387 := proposeTargeted g387 ⟨0⟩ (handCardNamed g387 ⟨0⟩ "Murder Bear").id (.permanent bear1.id)
  let g387 := passBoth (mustApply g387 ⟨0⟩ .pay)
  let redundantOk := twoCounters && (exiledCopies g387 "Grizzly Bears").size == 1
  hasFinality && exiledAfterLoseAb && bouncedToHand && artifactExiled && redundantOk

/-!
## 1924–1928 — General Conjure rules
-/

#guard (mbaRuling 1924).comment.contains "Gatherer.Wizards.com"
#guard (mbaRuling 1925).comment.contains "owner is the player who was instructed to conjure it"
#guard (mbaRuling 1926).comment.contains "Overcooked can conjure Food Fight"
#guard (mbaRuling 1927).comment.contains "Conjured cards are not tokens"
#guard (mbaRuling 1928).comment.contains "indistinguishable from other cards in your deck"

/- Rulings 1924, 1925, 1926, 1927, 1928:
- 1924 & 1926: Overcooked conjures Food Fight onto the battlefield with its
  official Gatherer characteristics even though Food Fight wasn't in either deck.
- 1925: The player instructed to conjure a card is its owner — when Player 1
  controls a Perforator Crocodile (even one owned by Player 0), Player 1 owns
  the conjured Stab Wound!
- 1927 & 1928: Conjured cards are NOT tokens (`isToken == false`) and persist
  across zone changes (battlefield -> graveyard -> hand -> library) without
  ceasing to exist to state-based actions. -/
#guard
  let destroyEnch := fromOracle ["Disenchant Test", "{W}", "Instant", "Destroy target enchantment."]
  let regrow := fromOracle ["Regrow Test", "{G}", "Sorcery", "Return target card from your graveyard to your hand."]
  let hillGiant := fromOracle ["Hill Giant Test", "{3}{R}", "Creature — Giant", "4/4"]
  -- 1924, 1926, 1927: Overcooked celebration conjures non-token Food Fight
  let g0 := addPermanent mbaMain overcooked ⟨0⟩ ⟨0⟩
  let g0 := enterPermanent g0 grizzlyBears ⟨0⟩
  let g0 := enterPermanent g0 grizzlyBears ⟨0⟩
  let g1 := passBoth (skipTo g0 .end 40)
  let ff := namedPermanent g1 "Food Fight"
  let ffNotToken := !ff.printed.isToken && ff.owner == ⟨0⟩ && g1.isEnchantment ff
  -- Move conjured Food Fight battlefield -> graveyard -> hand: persists as a real card!
  let g2 := nextMainOf g1 ⟨0⟩
  let g2 := addToHand (withWhiteMana g2 ⟨0⟩ 1) destroyEnch ⟨0⟩
  let g2 := proposeTargeted g2 ⟨0⟩ (handCardNamed g2 ⟨0⟩ "Disenchant Test").id (.permanent ff.id)
  let g2 := passBoth (mustApply g2 ⟨0⟩ .pay)
  let ffInGy := (g2.player ⟨0⟩).graveyard.any fun id =>
    let o := g2.object! id; o.name == "Food Fight" && !o.printed.isToken
  let ffGyObj := graveyardCard g2 ⟨0⟩ "Food Fight"
  let g3 := addToHand (withGreenMana g2 ⟨0⟩ 1) regrow ⟨0⟩
  let g3 := proposeTargeted g3 ⟨0⟩ (handCardNamed g3 ⟨0⟩ "Regrow Test").id (.card ffGyObj.id)
  let g3 := passBoth (mustApply g3 ⟨0⟩ .pay)
  let ffInHand := inHand g3 ⟨0⟩ "Food Fight" && !(handCardNamed g3 ⟨0⟩ "Food Fight").printed.isToken
  -- 1925: Player 1 controls a Perforator Crocodile owned by Player 0 -> Stab Wound is owned by Player 1!
  let gOwn := addPermanent mbaMain hillGiant ⟨0⟩ ⟨0⟩
  let (gOwn, crocObj) := gOwn.allocObject perforatorCrocodile ⟨0⟩ (.outside ⟨0⟩) none
  let (gOwn, newCrocId) := gOwn.putOntoBattlefield crocObj.id ⟨1⟩ (summoningSick := false)
  let gOwn := Idle.settle (gOwn.afterPermanentEnters (gOwn.object! newCrocId)) 20
  let stab := namedPermanent gOwn "Stab Wound"
  let ownerIsConjurer := stab.owner == ⟨1⟩ && gOwn.controllerOf stab == some ⟨1⟩ && !stab.printed.isToken
  -- 1928: Case of the Lost Witness conjures 4 Fblthps into hidden library zone as regular non-token cards.
  let gLib := mbaMain
  let libBefore := (gLib.player ⟨0⟩).library.size
  let gLib := Idle.settle (enterPermanent gLib caseOfTheLostWitness ⟨0⟩) 20
  let fblthpsInLib := ((gLib.player ⟨0⟩).library.filter fun id =>
    let o := gLib.object! id; o.name == "Fblthp, the Lost" && !o.printed.isToken && o.owner == ⟨0⟩).size
  let fblthpInHand := if inHand gLib ⟨0⟩ "Fblthp, the Lost" then 1 else 0
  let hiddenZoneOk := fblthpsInLib + fblthpInHand == 4 &&
    (gLib.player ⟨0⟩).library.size == libBefore + 3
  ffNotToken && ffInGy && ffInHand && ownerIsConjurer && hiddenZoneOk

/-!
## 386, 1929–1936 — Case of the Lost Witness
-/

#guard (mbaRuling 386).comment.contains "you can't look at the next one until you're done paying"
#guard (mbaRuling 1929).comment.contains "if [condition] and this Case is not solved, it becomes solved"
#guard (mbaRuling 1930).comment.contains "As long as this Case is solved"
#guard (mbaRuling 1931).comment.contains "check for their condition twice"
#guard (mbaRuling 1932).comment.contains "stays solved until it leaves the battlefield"
#guard (mbaRuling 1933).comment.contains "don't lose their other abilities when they become solved"
#guard (mbaRuling 1934).comment.contains "not part of a permanent's copiable values"
#guard (mbaRuling 1935).comment.contains "look at the top card of your library whenever you want"
#guard (mbaRuling 1936).comment.contains "pay all costs and follow all timing restrictions"

/- Rulings 1929, 1930, 1931, 1932, 1933, 1934:
- 1929 & 1931: Without a legendary Homunculus at end step, To Solve doesn't trigger.
  With Fblthp on battlefield at end step, To Solve triggers; if Fblthp is removed
  in response, intervening-if fails on resolution and the Case stays unsolved.
  If Fblthp stays on battlefield, Case becomes solved, and on the next end step
  To Solve does NOT trigger again because it is already solved.
- 1930 & 1932: Once solved, Case stays solved even after Fblthp leaves, until the
  Case itself leaves the battlefield (bouncing and re-entering resets `solved`).
- 1933: A solved Case retains its other abilities (static + ETB on fresh copy).
- 1934: Solved is NOT copiable — a permanent copying a solved Case is unsolved,
  while a solved Case becoming a copy of another Case stays solved. -/
#guard
  let fblthp := NamedConjuredCard.fblthpTheLost.toCardDef
  let destroyCreat := fromOracle ["Kill Homunculus", "{B}", "Instant", "Destroy target creature."]
  let bounceEnch := fromOracle ["Bounce Case", "{U}", "Instant", "Return target enchantment to its owner's hand."]
  let otherCase := fromOracle ["Other Case", "{1}{W}", "Enchantment — Case",
    "To solve — You control a legendary Homunculus.",
    "Solved — Creatures you control get +1/+1."]
  -- 1931 (trigger check): no legendary Homunculus -> does not trigger at end step
  let gNo := addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩
  let gNoEnd := skipTo gNo .end 40
  let noTriggerWithoutHom := gNoEnd.stack.isEmpty && !(namedPermanent gNoEnd "Case of the Lost Witness").status.solved &&
    !gNoEnd.canLookAtLibraryTop ⟨0⟩
  -- 1931 (resolution check): Fblthp present at end step -> triggers; remove Fblthp in response -> does NOT solve!
  let gKill := addToHand (addPermanent (addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩) fblthp ⟨0⟩ ⟨0⟩) destroyCreat ⟨0⟩
  let gKill := skipTo gKill .end 40
  let triggeredAtEnd := gKill.stack.size == 1
  let gKill := withBlackMana gKill ⟨0⟩ 1
  let fblId := (namedPermanent gKill "Fblthp, the Lost").id
  let gKill := proposeTargeted gKill ⟨0⟩ (handCardNamed gKill ⟨0⟩ "Kill Homunculus").id (.permanent fblId)
  let gKill := mustApply gKill ⟨0⟩ .pay
  let gKill := Idle.settle gKill 20
  let fizzledOnRes := triggeredAtEnd && !(namedPermanent gKill "Case of the Lost Witness").status.solved
  -- 1929 & 1930: Fblthp survives -> Case becomes solved and enables lookAtLibraryTop!
  let gSol := addPermanent (addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩) fblthp ⟨0⟩ ⟨0⟩
  let gSol := Idle.settle (skipTo gSol .end 40) 20
  let caseSol := namedPermanent gSol "Case of the Lost Witness"
  let becameSolved := caseSol.status.solved && gSol.canLookAtLibraryTop ⟨0⟩
  -- 1932: Kill Fblthp after solving -> Case STAYS solved!
  let gStill := addToHand (withBlackMana gSol ⟨0⟩ 1) destroyCreat ⟨0⟩
  let gStill := proposeTargeted gStill ⟨0⟩ (handCardNamed gStill ⟨0⟩ "Kill Homunculus").id
    (.permanent (namedPermanent gStill "Fblthp, the Lost").id)
  let gStill := Idle.settle (mustApply gStill ⟨0⟩ .pay) 20
  let staysSolvedAfterFblLeaves := (namedPermanent gStill "Case of the Lost Witness").status.solved &&
    !onBattlefield gStill "Fblthp, the Lost"
  -- 1929: Already solved Case does NOT trigger To Solve again on your next end step!
  let gNextEnd := skipTo (nextMainOf gSol ⟨0⟩) .end 40
  let noRetriggerWhenSolved := gNextEnd.stack.isEmpty &&
    (namedPermanent gNextEnd "Case of the Lost Witness").status.solved
  -- 1932 & 1933: Bounce solved Case and re-enter -> no longer solved, and ETB triggers again!
  let gBounce := nextMainOf gSol ⟨0⟩
  let gBounce := addToHand (withBlueMana gBounce ⟨0⟩ 3) bounceEnch ⟨0⟩
  let gBounce := proposeTargeted gBounce ⟨0⟩ (handCardNamed gBounce ⟨0⟩ "Bounce Case").id
    (.permanent (namedPermanent gBounce "Case of the Lost Witness").id)
  let gBounce := Idle.settle (mustApply gBounce ⟨0⟩ .pay) 20
  let libBeforeRe := (gBounce.player ⟨0⟩).library.size
  let gBounce := mustApply gBounce ⟨0⟩ (.cast (handCardNamed gBounce ⟨0⟩ "Case of the Lost Witness").id)
  let gBounce := Idle.settle (mustApply gBounce ⟨0⟩ .pay) 20
  let resetAndEtbOk := !(namedPermanent gBounce "Case of the Lost Witness").status.solved &&
    (gBounce.player ⟨0⟩).library.size == libBeforeRe + 3
  -- 1934: Copy of a solved Case is NOT solved; solved Case copying another Case STAYS solved (and grants +1/+1)!
  let gCopy := addPermanent gSol grizzlyBears ⟨0⟩ ⟨0⟩
  let copyTarget := namedPermanent gCopy "Grizzly Bears"
  let gCopy1 := gCopy.createEffect (.copy copyTarget.id caseOfTheLostWitness)
  let copyNotSolved := !(gCopy1.object! copyTarget.id).status.solved
  let gCopy2 := gCopy.createEffect (.copy caseSol.id otherCase)
  let solvedCopyStaysSolved := (gCopy2.object! caseSol.id).status.solved &&
    gCopy2.power (namedPermanent gCopy2 "Grizzly Bears") == 3
  noTriggerWithoutHom && fizzledOnRes && becameSolved && staysSolvedAfterFblLeaves &&
    noRetriggerWhenSolved && resetAndEtbOk && copyNotSolved && solvedCopyStaysSolved

/- Rulings 386, 1935, 1936:
- 1935: Solved Case of the Lost Witness lets you look at the top card of your
  library even while your opponent has priority (doesn't use the stack).
- 386: While casting the top card of your library (before paying), you cannot
  look at the new top card (`canLookAtLibraryTop == false`); once paid, you can.
- 1936: You pay all costs and obey normal timing restrictions when playing lands
  or casting spells from top of library (can play a land during main with empty
  stack, counts as your land play; can't play a 2nd land or play a land on
  opponent's turn; can cast noncreature sorcery on own main, NOT on opponent's
  turn; CAN cast instant from top on opponent's turn). -/
#guard
  let fblthp := NamedConjuredCard.fblthpTheLost.toCardDef
  let topSorcery := fromOracle ["Top Sorcery", "{U}", "Sorcery", "Draw a card."]
  let topInstant := fromOracle ["Top Instant", "{U}", "Instant", "Draw a card."]
  -- Set up a solved Case on Player 0's main phase
  let g0 := addPermanent (addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩) fblthp ⟨0⟩ ⟨0⟩
  let g0 := Idle.settle (skipTo g0 .end 40) 20
  let g0 := nextMainOf g0 ⟨0⟩
  -- 1935: Can look at top card even when Player 1 has priority!
  let gOppPrio := mustApply g0 ⟨0⟩ .pass
  let canLookWithoutPriority := gOppPrio.priority == ⟨1⟩ && gOppPrio.canLookAtLibraryTop ⟨0⟩
  -- 386: Casting top card hides the next top card until paying finishes!
  let gCast := addToLibraryTop (addToLibraryTop (withBlueMana g0 ⟨0⟩ 2) plains ⟨0⟩) topSorcery ⟨0⟩
  let topId := (gCast.player ⟨0⟩).library.back!
  let gProposed := mustApply gCast ⟨0⟩ (.cast topId)
  let hiddenWhileCasting := gProposed.castingFromTop && !gProposed.canLookAtLibraryTop ⟨0⟩
  let gPaid := mustApply gProposed ⟨0⟩ .pay
  let visibleAfterPaying := !gPaid.castingFromTop && gPaid.canLookAtLibraryTop ⟨0⟩
  let gResolved := passBoth gPaid
  let noncreatureCastWorked := !((gResolved.player ⟨0⟩).graveyard.filter fun id => (gResolved.object! id).name == "Top Sorcery").isEmpty
  -- 1936 (lands): Can play land from top of library once on main phase, NOT a second land!
  let gLand := addToLibraryTop (addToLibraryTop g0 island ⟨0⟩) plains ⟨0⟩
  let topLand1 := (gLand.player ⟨0⟩).library.back!
  let gLand1 := mustApply gLand ⟨0⟩ (.playLand topLand1)
  let playedTopLand := onBattlefield gLand1 "Plains"
  let topLand2 := (gLand1.player ⟨0⟩).library.back!
  let secondLandBlocked := (gLand1.apply ⟨0⟩ (.playLand topLand2)).isOk == false
  -- 1936 (timing on opponent's turn): Sorcery from top rejected, Instant from top legal!
  let gOppTurn := nextMainOf g0 ⟨1⟩
  let gOppTurn := mustApply gOppTurn ⟨1⟩ .pass -- Player 0 gets priority on Player 1's turn
  let gOppTurn := withBlueMana gOppTurn ⟨0⟩ 2
  let gOppSorc := addToLibraryTop gOppTurn topSorcery ⟨0⟩
  let sorcBlockedOnOppTurn := (gOppSorc.apply ⟨0⟩ (.cast (gOppSorc.player ⟨0⟩).library.back!)).isOk == false
  let gOppInst := addToLibraryTop gOppTurn topInstant ⟨0⟩
  let instId := (gOppInst.player ⟨0⟩).library.back!
  let gOppInst := passBoth (mustApply (mustApply gOppInst ⟨0⟩ (.cast instId)) ⟨0⟩ .pay)
  let instAllowedOnOppTurn := (gOppInst.player ⟨0⟩).graveyard.any fun id => (gOppInst.object! id).name == "Top Instant"
  canLookWithoutPriority && hiddenWhileCasting && visibleAfterPaying && noncreatureCastWorked &&
    playedTopLand && secondLandBlocked && sorcBlockedOnOppTurn && instAllowedOnOppTurn

/-!
## 1937–1941 — Emerald Collector
-/

#guard (mbaRuling 1937).comment.contains "doesn't matter whether Emerald Collector was on the battlefield when the first or second card was drawn"
#guard (mbaRuling 1938).comment.contains "after you've drawn and looked at all the cards and finished resolving"
#guard (mbaRuling 1939).comment.contains "without specifically using the word \"draw,\" it's not a card drawn"
#guard (mbaRuling 1940).comment.contains "overwrites all previous effects that set its power or toughness"
#guard (mbaRuling 1941).comment.contains "modify Emerald Collector's power and/or toughness without setting those values"

/- Rulings 1937, 1938, 1939:
- 1937: Draw 2 cards BEFORE Emerald Collector enters, then enter Emerald Collector,
  then draw 3rd card -> triggers and conjures Mox Emerald! Conversely, if Emerald
  Collector enters AFTER 3 cards were already drawn, drawing a 4th does NOT trigger.
  Also triggers only once ever (3rd draw next turn does not trigger again).
- 1938: Ancestral Recall (draw 3 cards at once) triggers Emerald Collector after
  the 3rd draw, and the trigger goes on the stack AFTER Ancestral Recall finishes
  resolving (all 3 cards already in hand).
- 1939: Putting a card into hand without "draw" (e.g. bounce/regrowth) does NOT
  count as a drawn card. -/
#guard
  let draw1 := fromOracle ["Cantrip Test", "{U}", "Sorcery", "Draw a card."]
  let regrow := fromOracle ["Regrow Hand", "{G}", "Sorcery", "Return target card from your graveyard to your hand."]
  let ancRecall := NamedConjuredCard.ancestralRecall.toCardDef
  -- 1937a: Draw 2 cards BEFORE Emerald Collector enters, then enter Emerald Collector, then draw 3rd -> Mox Emerald!
  let g1 := addToHand (addToHand (addToHand (withBlueMana mbaMain ⟨0⟩ 4) draw1 ⟨0⟩) draw1 ⟨0⟩) draw1 ⟨0⟩
  let g1 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) -- draw 1
  let g1 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) -- draw 2
  let g1 := addPermanent g1 emeraldCollector ⟨0⟩ ⟨0⟩
  let g1 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast (handCardNamed g1 ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) -- draw 3 -> trigger on stack
  let g1 := Idle.settle g1 20
  let triggeredLateEntry := inHand g1 ⟨0⟩ "Mox Emerald"
  -- Once-ever check: on Player 0's next turn, draw 2 more (total 3 with draw step) -> still only 1 Mox Emerald!
  let gOnce := nextMainOf g1 ⟨0⟩
  let gOnce := addToHand (addToHand (withBlueMana gOnce ⟨0⟩ 3) draw1 ⟨0⟩) draw1 ⟨0⟩
  let gOnce := Idle.settle (mustApply (mustApply gOnce ⟨0⟩ (.cast (handCardNamed gOnce ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20
  let gOnce := Idle.settle (mustApply (mustApply gOnce ⟨0⟩ (.cast (handCardNamed gOnce ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20
  let onlyOnceEver := ((gOnce.handObjects ⟨0⟩).filter (·.name == "Mox Emerald")).size == 1
  -- 1937b: Draw 3 cards BEFORE Emerald Collector enters, then draw 4th -> does NOT trigger!
  let gLate := addToHand (addToHand (withBlueMana mbaMain ⟨0⟩ 4) ancRecall ⟨0⟩) draw1 ⟨0⟩
  let gLate := proposeTargeted gLate ⟨0⟩ (handCardNamed gLate ⟨0⟩ "Ancestral Recall").id (.player ⟨0⟩)
  let gLate := passBoth (mustApply gLate ⟨0⟩ .pay) -- 3 cards drawn without Emerald Collector
  let gLate := addPermanent gLate emeraldCollector ⟨0⟩ ⟨0⟩
  let gLate := Idle.settle (mustApply (mustApply gLate ⟨0⟩ (.cast (handCardNamed gLate ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20
  let missedThirdNoTrigger := !inHand gLate ⟨0⟩ "Mox Emerald"
  -- 1938: Multi-draw (Ancestral Recall) -> all 3 cards drawn before trigger resolves!
  let gMulti := addPermanent mbaMain emeraldCollector ⟨0⟩ ⟨0⟩
  let gMulti := addToHand (withBlueMana gMulti ⟨0⟩ 2) ancRecall ⟨0⟩
  let handBefore := handSize gMulti ⟨0⟩
  let gMulti := proposeTargeted gMulti ⟨0⟩ (handCardNamed gMulti ⟨0⟩ "Ancestral Recall").id (.player ⟨0⟩)
  let gMulti := passBoth (mustApply gMulti ⟨0⟩ .pay) -- Recall resolves; Emerald Collector trigger now on stack!
  let afterRecallHand := handSize gMulti ⟨0⟩ == handBefore - 1 + 3 && gMulti.stack.size == 1 && !inHand gMulti ⟨0⟩ "Mox Emerald"
  let gMulti := passBoth gMulti -- trigger resolves -> Mox Emerald conjured!
  let multiDrawOk := afterRecallHand && inHand gMulti ⟨0⟩ "Mox Emerald"
  -- 1939: Putting a card into hand without "draw" does NOT count as the 3rd draw!
  let gNoDraw := addPermanent mbaMain emeraldCollector ⟨0⟩ ⟨0⟩
  let gNoDraw := addToGraveyard gNoDraw grizzlyBears ⟨0⟩
  let gNoDraw := addToHand (addToHand (addToHand (withMana (withBlueMana gNoDraw ⟨0⟩ 2) ⟨0⟩ .green 2) draw1 ⟨0⟩) draw1 ⟨0⟩) regrow ⟨0⟩
  let gNoDraw := Idle.settle (mustApply (mustApply gNoDraw ⟨0⟩ (.cast (handCardNamed gNoDraw ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20 -- draw 1
  let gNoDraw := Idle.settle (mustApply (mustApply gNoDraw ⟨0⟩ (.cast (handCardNamed gNoDraw ⟨0⟩ "Cantrip Test").id)) ⟨0⟩ .pay) 20 -- draw 2
  let bearGy := graveyardCard gNoDraw ⟨0⟩ "Grizzly Bears"
  let gNoDraw := proposeTargeted gNoDraw ⟨0⟩ (handCardNamed gNoDraw ⟨0⟩ "Regrow Hand").id (.card bearGy.id)
  let gNoDraw := Idle.settle (mustApply gNoDraw ⟨0⟩ .pay) 20 -- puts into hand, NOT a draw!
  let putToHandNotDraw := inHand gNoDraw ⟨0⟩ "Grizzly Bears" && !inHand gNoDraw ⟨0⟩ "Mox Emerald"
  triggeredLateEntry && onlyOnceEver && missedThirdNoTrigger && multiDrawOk && putToHandNotDraw

/- Rulings 1940, 1941:
- 1940: Emerald Collector's `{2}{G}` (base P/T 4/4) overwrites an earlier base
  P/T setter (1/1), and is overwritten by a later base P/T setter (2/2).
- 1941: +3/+3 modifiers and +1/+1 counters apply in Layers 7c regardless of
  whether they were applied before or after activating `{2}{G}`. -/
#guard
  let g0 := addPermanent mbaMain emeraldCollector ⟨0⟩ ⟨0⟩
  let ec := namedPermanent g0 "Emerald Collector"
  -- Apply earlier 1/1 setter, +3/+3 modifier, and a +1/+1 counter BEFORE activating {2}{G}:
  let g1 := g0.createEffect (.setBasePTUntilEot ec.id (1, 1))
  let g1 := g1.createEffect (.pump ec.id 3 3)
  let g1 := g1.recordPutCounters ec.id .plusOnePlusOne 1 (byPlayer := some ⟨0⟩)
  -- Before {2}{G}: base 1/1 + 3/3 + 1/1 = 5/5
  let beforeOk := g1.power (namedPermanent g1 "Emerald Collector") == 5 &&
    g1.toughness (namedPermanent g1 "Emerald Collector") == 5
  -- Activate {2}{G}: base becomes 4/4 (overwriting 1/1), while +3/+3 and +1/+1 still apply -> 8/8!
  let g2 := withGreenMana g1 ⟨0⟩ 3
  let g2 := passBoth (mustApply (mustApply g2 ⟨0⟩ (.activate ec.id 0)) ⟨0⟩ .pay)
  let afterActOk := g2.power (namedPermanent g2 "Emerald Collector") == 8 &&
    g2.toughness (namedPermanent g2 "Emerald Collector") == 8
  -- Apply a LATER base P/T 2/2 setter -> overwrites 4/4 to 2/2, plus +3/+3 and +1/+1 -> 6/6!
  let g3 := g2.createEffect (.setBasePTUntilEot ec.id (2, 2))
  let afterLaterSetOk := g3.power (namedPermanent g3 "Emerald Collector") == 6 &&
    g3.toughness (namedPermanent g3 "Emerald Collector") == 6
  beforeOk && afterActOk && afterLaterSetOk

/-!
## 1942–1945 — Oracle of the Alpha
-/

#guard (mbaRuling 1942).comment.contains "Ancestral Recall, Black Lotus, Mox Emerald, Mox Jet, Mox Pearl, Mox Ruby, Mox Sapphire, Timetwister, and Time Walk"
#guard (mbaRuling 1943).comment.contains "Yargle, Glutton of Urborg"
#guard (mbaRuling 1944).comment.contains "does not need to obey format legality"
#guard (mbaRuling 1945).comment.contains "objects from outside the game"

/- Rulings 1942, 1943, 1944, 1945:
When Oracle of the Alpha enters, it conjures all 9 Power Nine cards (and NOT
Yargle, Glutton of Urborg) as non-token cards owned by its controller into their
library and shuffles. Also verifies its attack scry 1 trigger. -/
#guard
  let libBefore := (mbaMain.player ⟨0⟩).library.size
  let g := Idle.settle (enterPermanent mbaMain oracleOfTheAlpha ⟨0⟩) 20
  let libObjs := (g.player ⟨0⟩).library.map g.object!
  let expected := #[
    "Ancestral Recall", "Black Lotus", "Mox Emerald", "Mox Jet",
    "Mox Pearl", "Mox Ruby", "Mox Sapphire", "Timetwister", "Time Walk"
  ]
  let allNinePresent := expected.all fun nm =>
    libObjs.any fun o => o.name == nm && !o.printed.isToken && o.owner == ⟨0⟩
  let noYargle := !libObjs.any (·.name == "Yargle, Glutton of Urborg")
  let sizeIncreasedBy9 := (g.player ⟨0⟩).library.size == libBefore + 9
  -- Attack trigger: scry 1
  let ora := namedPermanent g "Oracle of the Alpha"
  let gAtk := skipToPending g .declareAttackers 40
  let gAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[ora.id] (some ⟨1⟩))
  let gAtk := passBoth gAtk -- scry 1 trigger resolves
  let scryPending := match gAtk.pending with | .scry ⟨0⟩ 1 _ => true | _ => false
  let gAtk := keepScry gAtk
  allNinePresent && noYargle && sizeIncreasedBy9 && scryPending && gAtk.pending == .none

end Mtg.Engine.MbaRulingTests.Part3
