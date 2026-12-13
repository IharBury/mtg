import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.PromoCards
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from PrmOracleTests.lean
/-!
# Promo Cards (PRM) Oracle rulings table invariants

Every official Gatherer judge ruling for *Promo Cards* (PRM) is recorded in
`uniqueOracleRulings`. Full PRM catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for PRM rulings live in `Mtg.Engine.PrmOracleTests2`
and `Mtg.Engine.Tests.PromoCards`.
-/

namespace Mtg.Engine.PrmRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniquePrmOracleRulingCount == 84
#guard uniquePrmOracleRulings.all (fun r => (prmRuling r.id).id == r.id)
#guard uniquePrmOracleRulings.all (fun r => r.sets.any (· == "prm"))
#guard (uniquePrmOracleRulings.filter (fun r => r.id ≥ 2518)).size == 28

end Mtg.Engine.PrmRulingTests.Part1

-- Merged from PrmOracleTests2.lean
/-
# Engine behavior for Promo Cards (PRM) judge rulings (part 2)

Live `Game` checks for all 28 new official Gatherer Oracle rulings on PRM cards:
- `Peter Parker` // `Amazing Spider-Man` (`2518–2524`): MDFC front/back-face legality and
  characteristics outside the stack/battlefield, back-face casting, front-face transform,
  and web-slinging alternative-cost exclusivity, sorcery timing, 601.2g-then-601.2h mana-creature
  return, and LTB trigger ordering.
- `Day of Black Sun` (`2525`): creatures losing abilities before destruction suppress dies/LTB
  triggers while graveyard "put into a graveyard from anywhere" triggers still fire.
- `Iroh, Grand Lotus` (`2526–2530`): Firebending N uses the stack, retains `{R}` across combat
  steps through end of combat (while non-firebending mana empties between steps) and empties in
  postcombat main, multiple instances trigger separately, plus static flashback grants during
  your turn (mana cost for non-Lesson instants/sorceries, `{1}` for Lessons).
- `J. Jonah Jameson` (`2531–2535`): suspect grants menace and "can't block", losing abilities
  removes both while keeping suspected status, suspected is not copiable, re-suspecting is a
  no-op, and multiple creatures may be suspected simultaneously.
- `Katara, the Fearless` (`2536–2540`): doubles Ally triggered abilities (including keyword
  triggers), leaves replacement effects unaffected, allows independent choices per trigger,
  doubles triggers on simultaneous entry, and stacks additively (two Kataras = 3 triggers, not 4).
- `Spicy Oatmeal Pizza`, `Courier of Comestibles`, `Unlucky Cabbage Merchant` (`2541–2545`):
  illegal target prevents Pizza's self-damage, Food refers to any Food artifact (not just tokens),
  and illegal targets on Food-token-creating effects create no tokens.
-/

namespace Mtg.Engine.PrmRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def prmMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2518–2520 — `Peter Parker` // `Amazing Spider-Man` (MDFC rules) -/

#guard (prmRuling 2518).comment.contains "characteristics of the face you're playing"
#guard (prmRuling 2519).comment.contains "any face that fits the criteria"
#guard (prmRuling 2520).comment.contains "only the characteristics of its front face"

/- Rulings 2518 & 2520:
1. Outside the stack/battlefield (hand & graveyard), `Peter Parker` has ONLY front-face
   characteristics (MV 2, white, 0/1).
2. Casting the front face creates a 2/1 green Spider token with reach, and activating
   `{1}{G}{W}{U}` at sorcery speed transforms him into `Amazing Spider-Man` (4/4, reach, vigilance).
3. Casting the back face (`Action.castBackFace`) pays `{1}{G}{W}{U}`, has MV 4 / G/W/U / 4/4 /
   reach / vigilance on the stack and battlefield, does NOT trigger Peter Parker's ETB Spider,
   and reverts to front-face `Peter Parker` (MV 2, white) when sent to the graveyard. -/
#guard
  let g0 := addToHand (everyColor prmMain ⟨0⟩ 4) peterParker ⟨0⟩
  let ppHand := handCardNamed g0 ⟨0⟩ "Peter Parker"
  let handFrontOnly := g0.objectManaValue ppHand == 2 &&
    (g0.colors ppHand).contains .white && !(g0.colors ppHand).contains .green &&
    !(g0.colors ppHand).contains .blue
  -- Branch A: cast front face -> creates 2/1 green Spider with reach; transform -> Amazing Spider-Man
  let gA1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ppHand.id)) ⟨0⟩ .pay) 30
  let spiderOk := (gA1.permanentsOf ⟨0⟩).any fun o =>
    gA1.hasSubtype o .spider && o.printed.isToken && gA1.power o == 2 && gA1.toughness o == 1 &&
      (gA1.currentKeywords o).any (· == Keyword.reach)
  let ppPerm := namedPermanent gA1 "Peter Parker"
  let gA2 := Idle.settle (mustApply (mustApply gA1 ⟨0⟩ (.activate ppPerm.id 0)) ⟨0⟩ .pay) 30
  let transformedOk := onBattlefield gA2 "Amazing Spider-Man" && !onBattlefield gA2 "Peter Parker" &&
    let asm := namedPermanent gA2 "Amazing Spider-Man"
    gA2.power asm == 4 && gA2.toughness asm == 4 &&
      (gA2.currentKeywords asm).any (· == Keyword.reach) &&
      (gA2.currentKeywords asm).any (· == Keyword.vigilance)
  -- Branch B: cast back face (`Action.castBackFace`) directly
  let gB1 := mustApply (mustApply g0 ⟨0⟩ (.castBackFace ppHand.id)) ⟨0⟩ .pay
  let stackObj := gB1.object! gB1.stack.back!.objectId
  let backOnStackOk := gB1.name stackObj == "Amazing Spider-Man" &&
    gB1.objectManaValue stackObj == 4 &&
    (gB1.colors stackObj).contains .green && (gB1.colors stackObj).contains .white &&
    (gB1.colors stackObj).contains .blue
  let gB2 := Idle.settle gB1 30
  let noSpiderToken := !(gB2.permanentsOf ⟨0⟩).any (fun o => gB2.hasSubtype o .spider && o.printed.isToken)
  let asmBf := namedPermanent gB2 "Amazing Spider-Man"
  let backOnBfOk := gB2.power asmBf == 4 && gB2.toughness asmBf == 4 &&
    (gB2.currentKeywords asmBf).any (· == Keyword.reach) &&
    (gB2.currentKeywords asmBf).any (· == Keyword.vigilance)
  -- Destroy Amazing Spider-Man -> in graveyard it reverts to front face Peter Parker (MV 2, white only)
  let gB3 := (gB2.move asmBf.id (.graveyard ⟨0⟩) none).1
  let gyObj := namedGraveyardCard gB3 ⟨0⟩ "Peter Parker"
  let gyFrontOnly := gB3.objectManaValue gyObj == 2 &&
    (gB3.colors gyObj).contains .white && !(gB3.colors gyObj).contains .green
  handFrontOnly && spiderOk && transformedOk && backOnStackOk && noSpiderToken && backOnBfOk && gyFrontOnly

/-! ## 2521–2524 — `Amazing Spider-Man` (Web-slinging) -/

#guard (prmRuling 2521).comment.contains "alternative cost"
#guard (prmRuling 2522).comment.contains "normal timing rules"
#guard (prmRuling 2523).comment.contains "tap a creature with a mana ability"
#guard (prmRuling 2524).comment.contains "resolve before that spell"

/- Rulings 2523 & 2524 (`Amazing Spider-Man` web-slinging):
1. `Llanowar Elves` starts UNTAPPED (and P0 only has `{W}{U}`, no `{G}`).
2. Casting colored legendary `Iroh, Grand Lotus` (`{3}{G}{U}{R}`) offers web-slinging `{G}{W}{U}`.
3. Accepting web-slinging lets P0 tap `Llanowar Elves` for `{G}` at 601.2g, then return that
   newly tapped `Llanowar Elves` to hand at 601.2h!
4. `Super Shredder`'s LTB trigger from returning `Llanowar Elves` goes on the stack ABOVE
   `Iroh, Grand Lotus` and resolves FIRST (making Super Shredder 2/2 before Iroh enters)!
5. Non-legendary colored creatures (`Grizzly Bears`) and colorless legendary spells do NOT
   receive web-slinging from `Amazing Spider-Man`. -/
#guard
  let colorlessLegend := fromOracle ["Colorless Relic", "{5}", "Legendary Artifact"]
  let g0 := addPermanent (addPermanent (addPermanent prmMain amazingSpiderMan ⟨0⟩ ⟨0⟩)
    superShredder ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (withBlueMana g0 ⟨0⟩ 1) ⟨0⟩ 1
  let g0 := addToHand (addToHand (addToHand g0 irohGrandLotus ⟨0⟩) grizzlyBears ⟨0⟩) colorlessLegend ⟨0⟩
  let elf := namedPermanent g0 "Llanowar Elves"
  let iroh := handCardNamed g0 ⟨0⟩ "Iroh, Grand Lotus"
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let relic := handCardNamed g0 ⟨0⟩ "Colorless Relic"
  -- Non-legendary creature & colorless legendary artifact do NOT prompt web-slinging
  let bearNoWs := (mustApply g0 ⟨0⟩ (.cast bear.id)).pending == .activateManaAbilities ⟨0⟩
  let relicNoWs := (mustApply g0 ⟨0⟩ (.cast relic.id)).pending == .activateManaAbilities ⟨0⟩
  -- Colored legendary Iroh prompts web-slinging even while Llanowar Elves is still untapped!
  let g1 := mustApply g0 ⟨0⟩ (.cast iroh.id)
  let promptedWs := g1.pending == .chooseAlternativeCast ⟨0⟩ .webSlinging
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  -- At 601.2g, tap Llanowar Elves for {G} to complete {G}{W}{U}
  let g3 := mustApply g2 ⟨0⟩ (.tapForMana elf.id (.colored .green))
  -- At 601.2h, pay mana then return the newly tapped Llanowar Elves to P0's hand
  let g4 := mustApply g3 ⟨0⟩ .pay
  let g5 := mustApply g4 ⟨0⟩ (.choosePermanents #[elf.id])
  -- Llanowar Elves is in hand; Super Shredder's LTB trigger is on stack ABOVE Iroh!
  let elfReturned := !onBattlefield g5 "Llanowar Elves" &&
    (g5.handObjects ⟨0⟩).any (·.name == "Llanowar Elves")
  let stackOrderOk := g5.stack.size == 2 &&
    topOfStack g5 == "Super Shredder's ability" &&
    (g5.object! g5.stack[0]!.objectId).name == "Iroh, Grand Lotus"
  -- Resolve top of stack (Super Shredder's trigger): Super Shredder becomes 2/2 BEFORE Iroh resolves!
  let g6 := passBoth g5
  let shredderBeforeIroh := g6.stack.size == 1 && !onBattlefield g6 "Iroh, Grand Lotus" &&
    g6.power (namedPermanent g6 "Super Shredder") == 2
  -- Resolve Iroh
  let g7 := Idle.settle g6 20
  bearNoWs && relicNoWs && promptedWs && elfReturned && stackOrderOk &&
    shredderBeforeIroh && onBattlefield g7 "Iroh, Grand Lotus"

/- Rulings 2521 & 2522 (`Amazing Spider-Man`):
1. Normal sorcery timing: cannot cast a legendary creature with web-slinging while a spell is on the stack.
2. Additional costs (tax `{1}` from a static cost-increase permanent) must still be paid on top of `{G}{W}{U}`.
3. Alternative-cost exclusivity: casting a colored legendary sorcery from graveyard via `Iroh`'s
   flashback does NOT offer web-slinging! -/
#guard
  let taxPerm := fromOracle ["Taxing Sphere", "{2}", "Artifact",
    "Creature spells your opponents cast cost {2} more to cast."]
  let legSorc := fromOracle ["Heroic Decree", "{4}{W}", "Legendary Sorcery", "You gain 2 life."]
  -- 2522: sorcery timing while Shock is on stack
  let g0 := addPermanent (addPermanent (everyColor prmMain ⟨0⟩ 4) amazingSpiderMan ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.record (GameEvent.tapped g0.turnNumber (g0.snapshot (g0.object! bearId)) true (cause := .turnBased .untapAll))
  let g0 := addToHand (addToHand g0 shock ⟨0⟩) irohGrandLotus ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let ir := handCardNamed g0 ⟨0⟩ "Iroh, Grand Lotus"
  let gOnStack := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let sorceryTimingOk := !(gOnStack.apply ⟨0⟩ (.cast ir.id)).isOk
  -- 2521a: tax {2} still applies to web-slinging {G}{W}{U} (exact {G}{W}{U} fails to pay, {2}{G}{W}{U} succeeds!)
  let gTax := addPermanent (addPermanent (addPermanent prmMain amazingSpiderMan ⟨0⟩ ⟨0⟩)
    taxPerm ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let tbId := (namedPermanent gTax "Grizzly Bears").id
  let gTax := gTax.record (GameEvent.tapped gTax.turnNumber (gTax.snapshot (gTax.object! tbId)) true (cause := .turnBased .untapAll))
  let gTaxExact := addToHand (withGreenMana (withWhiteMana (withBlueMana gTax ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1)
    irohGrandLotus ⟨0⟩
  let irTax := handCardNamed gTaxExact ⟨0⟩ "Iroh, Grand Lotus"
  let gTaxProp := mustApply (mustApply gTaxExact ⟨0⟩ (.cast irTax.id)) ⟨0⟩ (.announceAlternativeCast true)
  let gTaxRev := mustApply gTaxProp ⟨0⟩ .pay
  let taxCannotPayOnlyGWU := gTaxRev.stack.isEmpty && !onBattlefield gTaxRev "Iroh, Grand Lotus"
  let gTaxEnough := withGreenMana gTaxExact ⟨0⟩ 2
  let gTaxOk := mustApply (mustApply (mustApply (mustApply gTaxEnough ⟨0⟩ (.cast irTax.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[tbId])
  let taxPaidOk := onBattlefield (Idle.settle gTaxOk 20) "Iroh, Grand Lotus"
  -- 2521b: casting a colored legendary sorcery via Iroh's flashback does NOT offer web-slinging!
  let gFb := addPermanent (addPermanent (addPermanent (everyColor prmMain ⟨0⟩ 5)
    amazingSpiderMan ⟨0⟩ ⟨0⟩) irohGrandLotus ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let fbBearId := (namedPermanent gFb "Grizzly Bears").id
  let gFb := gFb.record (GameEvent.tapped gFb.turnNumber (gFb.snapshot (gFb.object! fbBearId)) true (cause := .turnBased .untapAll))
  let gFb := addToGraveyard gFb legSorc ⟨0⟩
  let lsGy := graveyardCard gFb ⟨0⟩ "Heroic Decree"
  let gFbProp := mustApply gFb ⟨0⟩ (.cast lsGy.id)
  let noWsWithFlashback := gFbProp.pending == .activateManaAbilities ⟨0⟩
  sorceryTimingOk && taxCannotPayOnlyGWU && taxPaidOk && noWsWithFlashback

/-! ## 2525 — `Day of Black Sun` -/

#guard (prmRuling 2525).comment.contains "put into the graveyard from anywhere"

/- Ruling 2525 (`Day of Black Sun`):
Casting `Day of Black Sun` with `X = 2`:
- A 2-MV creature with `Indestructible` and `"When this creature dies, you gain 5 life."`
  loses all abilities first, IS destroyed, and its dies trigger does NOT trigger.
- A 2-MV creature with `"When this card is put into a graveyard from anywhere, you gain 3 life."`
  is also destroyed, and its graveyard trigger STILL triggers (+3 life)!
- A 3-MV creature (`Hill Giant` / 3-MV Bear) is unaffected and survives! -/
#guard
  let diesCre := fromOracle [
    "Dies Watcher", "{1}{W}", "Creature — Bear", "2/2",
    "Indestructible",
    "When this creature dies, you gain 5 life."
  ]
  let fromAnywhereCre := fromOracle [
    "Graveyard Echo", "{1}{G}", "Creature — Spirit", "2/2",
    "When this card is put into a graveyard from anywhere, you gain 3 life."
  ]
  let bigCre := fromOracle ["Three Drop", "{2}{G}", "Creature — Beast", "3/3"]
  let g0 := addPermanent (addPermanent (addPermanent prmMain diesCre ⟨1⟩ ⟨1⟩)
    fromAnywhereCre ⟨1⟩ ⟨1⟩) bigCre ⟨1⟩ ⟨1⟩
  let g0 := addToHand (withBlackMana g0 ⟨0⟩ 4) dayOfBlackSun ⟨0⟩
  let dobs := handCardNamed g0 ⟨0⟩ "Day of Black Sun"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dobs.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  !onBattlefield g1 "Dies Watcher" && inGraveyard g1 ⟨1⟩ "Dies Watcher" &&
    !onBattlefield g1 "Graveyard Echo" && inGraveyard g1 ⟨1⟩ "Graveyard Echo" &&
    onBattlefield g1 "Three Drop" &&
    -- P1 gained 3 life (from Graveyard Echo), NOT 5 or 8 (Dies Watcher did NOT trigger)!
    (g1.player ⟨1⟩).life == 23

/-! ## 2526–2530 — `Iroh, Grand Lotus` (Firebending & Static Flashback) -/

#guard (prmRuling 2526).comment.contains "Until end of combat, you don't lose this mana"
#guard (prmRuling 2527).comment.contains "leave combat and go to your second main phase"
#guard (prmRuling 2528).comment.contains "still be lost as normal when moving between steps"
#guard (prmRuling 2529).comment.contains "Multiple instances of firebending"
#guard (prmRuling 2530).comment.contains "aren't mana abilities"

/- Rulings 2526–2530 (`Iroh, Grand Lotus` Firebending):
1. Attacking with `Iroh, Grand Lotus` puts Firebending 2 onto the stack (NOT a mana ability, 2530).
2. Resolving it adds `{R}{R}` that survives `declareAttackers` → `declareBlockers` →
   `combatDamage` → `endOfCombat` (2526–2527), while `{R}` tapped from a `Mountain` empties
   at the end of `declareAttackers` (2528).
3. In `endOfCombat` (after combat damage has been dealt), the firebending `{R}{R}` can cast
   `Shock` (2527); in a parallel branch where it isn't spent, entering `postcombatMain`
   empties it (2527).
4. Multiple instances of firebending on the same creature trigger separately (2529). -/
#guard
  let g0 := addPermanent (addPermanent prmMain irohGrandLotus ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 shock ⟨0⟩
  let irohId := (namedPermanent g0 "Iroh, Grand Lotus").id
  let mtnId := (namedPermanent g0 "Mountain").id
  let gAtk0 := passBoth (skipTo g0 .beginningOfCombat 80)
  let gAtk1 := mustApply gAtk0 ⟨0⟩ (.declareAttackers #[irohId])
  -- 2530: Firebending 2 uses the stack!
  let onStackOk := gAtk1.step == .declareAttackers && gAtk1.stack.size == 1
  let gAtk2 := Idle.settle gAtk1 20
  let fbAdded := (gAtk2.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- Also tap Mountain for 1 regular {R} during declareAttackers (total 3 {R})
  let gAtk3 := mustApply gAtk2 ⟨0⟩ (.tapForMana mtnId (.colored .red))
  let totalThree := (gAtk3.player ⟨0⟩).manaPool.get (.colored .red) == 3
  -- Advance to declareBlockers: Mountain's {R} empties (2528), Firebending's 2 {R} survive!
  let gBlk0 := passBoth gAtk3
  let gBlk1 := mustApply gBlk0 ⟨1⟩ (.declareBlockers #[])
  let keptInBlockers := gBlk1.step == .declareBlockers &&
    (gBlk1.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- Advance through combatDamage to endOfCombat: Iroh deals 5 combat damage (P1 -> 15) and 2 {R} survive!
  let gEoc := passBoth (passBoth gBlk1)
  let keptInEndOfCombat := gEoc.step == .endOfCombat && (gEoc.player ⟨1⟩).life == 15 &&
    (gEoc.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- Branch A: cast Shock in endOfCombat using firebending mana (P1 -> 13)!
  let sh := handCardNamed gEoc ⟨0⟩ "Shock"
  let gSpent := Idle.settle (mustApply (proposeTargeted gEoc ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let spentInEocOk := (gSpent.player ⟨1⟩).life == 13 &&
    (gSpent.player ⟨0⟩).manaPool.get (.colored .red) == 1
  -- Branch B: advance from endOfCombat to postcombatMain -> firebending mana empties!
  let gMain2 := passBoth gEoc
  let emptiedInMain2 := gMain2.step == .postcombatMain &&
    (gMain2.player ⟨0⟩).manaPool.get (.colored .red) == 0
  -- 2529: Multiple instances of firebending on the same creature trigger separately!
  let dualFbCre := fromOracle [
    "Dual Firebender", "{3}{R}", "Creature — Human Monk", "3/3",
    "Firebending 2",
    "Firebending 1"
  ]
  let gMulti0 := addPermanent prmMain dualFbCre ⟨0⟩ ⟨0⟩
  let dfbId := (namedPermanent gMulti0 "Dual Firebender").id
  let gMulti1 := mustApply (passBoth (skipTo gMulti0 .beginningOfCombat 80)) ⟨0⟩ (.declareAttackers #[dfbId])
  let gMulti2 :=
    match gMulti1.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gMulti1 ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gMulti1
  let multiTwoTriggers := gMulti2.stack.size == 2
  let gMulti3 := Idle.settle gMulti2 20
  let multiAddedThree := (gMulti3.player ⟨0⟩).manaPool.get (.colored .red) == 3
  onStackOk && fbAdded && totalThree && keptInBlockers && keptInEndOfCombat &&
    spentInEocOk && emptiedInMain2 && multiTwoTriggers && multiAddedThree

/- `Iroh, Grand Lotus` static flashback abilities:
1. During your turn, non-Lesson instant/sorcery in graveyard (`Shock`) has flashback = mana cost `{R}`.
2. During your turn, Lesson card in graveyard (`{3}{R}` Lesson) has flashback `{1}`.
3. During opponent's turn, P0 CANNOT cast `Shock` from graveyard via Iroh.
4. A non-Lesson sorcery in graveyard with printed `Flashback {4}{R}` prompts `.flashbackCost`
   so P0 can choose between its mana cost `{1}{R}` and its printed flashback `{4}{R}`. -/
#guard
  let testLesson := fromOracle ["Fire Lesson", "{3}{R}", "Sorcery — Lesson", "Fire Lesson deals 2 damage to target player."]
  let printedFb := fromOracle [
    "Dual Flash", "{1}{R}", "Sorcery",
    "Dual Flash deals 2 damage to target player.",
    "Flashback {4}{R}"
  ]
  let g0 := addPermanent (withRedMana prmMain ⟨0⟩ 4) irohGrandLotus ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 shock ⟨0⟩) testLesson ⟨0⟩) printedFb ⟨0⟩
  -- 1. Cast Shock from graveyard for {R} during P0's turn -> deals 2, exiled!
  let shGy := graveyardCard g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ shGy.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let nonLessonOk := (g1.player ⟨1⟩).life == 18 && !(exiledCopies g1 "Shock").isEmpty &&
    (g1.player ⟨0⟩).manaPool.get (.colored .red) == 3
  -- 2. Cast Lesson ({3}{R}) from graveyard for flashback {1} during P0's turn -> deals 2, exiled!
  let lesGy := graveyardCard g1 ⟨0⟩ "Fire Lesson"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ lesGy.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let lessonOk := (g2.player ⟨1⟩).life == 16 && !(exiledCopies g2 "Fire Lesson").isEmpty &&
    (g2.player ⟨0⟩).manaPool.get (.colored .red) == 2
  -- 3. Card with printed Flashback {4}{R} + Iroh's mana-cost flashback {1}{R} prompts choice!
  let dfGy := graveyardCard g2 ⟨0⟩ "Dual Flash"
  let g3 := mustApply g2 ⟨0⟩ (.cast dfGy.id)
  let (twoFbOpts, cheapIdx) := match g3.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.flashbackCost opts)) =>
      let idx := (List.range opts.size).find? (fun i =>
        (opts[i]! : CostSpec).mana == ManaCost.ofGenericAndColors 1 [.red])
      (opts.size == 2 && idx.isSome, idx.getD 0)
    | _ => (false, 0)
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.chooseMode cheapIdx))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 20
  let multiFbOk := twoFbOpts && (g4.player ⟨1⟩).life == 14 && !(exiledCopies g4 "Dual Flash").isEmpty
  -- 4. During opponent's turn, P0 CANNOT cast Shock from graveyard using Iroh's flashback!
  let gOpp0 := addToGraveyard (addPermanent prmMain irohGrandLotus ⟨0⟩ ⟨0⟩) shock ⟨0⟩
  let gOpp1 := skipTo (skipTo gOpp0 .end 40) .precombatMain 60
  let gOpp2 := mustApply (withRedMana gOpp1 ⟨0⟩ 2) ⟨1⟩ .pass
  let shOppGy := graveyardCard gOpp2 ⟨0⟩ "Shock"
  let cantOnOppTurn := gOpp2.activePlayer == ⟨1⟩ && gOpp2.priority == ⟨0⟩ &&
    !(gOpp2.apply ⟨0⟩ (.cast shOppGy.id)).isOk
  nonLessonOk && lessonOk && multiFbOk && cantOnOppTurn

/-! ## 2531–2535 — `J. Jonah Jameson` (Suspect — CR 701.60) -/

#guard (prmRuling 2531).comment.contains "gains menace and \"This creature can't block\""
#guard (prmRuling 2532).comment.contains "won't stop being suspected"
#guard (prmRuling 2533).comment.contains "isn't a copiable value"
#guard (prmRuling 2534).comment.contains "already suspected, suspecting it again won't have any effect"
#guard (prmRuling 2535).comment.contains "no limit to the number of creatures that can be suspected"

/- Rulings 2531–2535 (`J. Jonah Jameson`):
1. ETB suspects `Grizzly Bears`: becomes suspected, gains `menace` and can't block (2531),
   and attacking with it triggers JJJ's menace trigger to create a Treasure token!
2. Making the suspected creature lose all abilities removes `menace` and "can't block",
   while `status.suspected` remains `true` (2532)!
3. `Clone` entering as a copy of the suspected creature is NOT suspected and lacks menace (2533)!
4. Suspecting an already suspected creature is a no-op (2534), and suspecting a second creature
   keeps BOTH creatures suspected simultaneously (2535)! -/
#guard
  let humbleSpell := fromOracle [
    "Humble Test", "{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]
  let suspectSpell := fromOracle [
    "Accuse", "{R}", "Sorcery",
    "Suspect target creature."
  ]
  let g0 := addPermanent (addPermanent (everyColor prmMain ⟨0⟩ 5)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (addToHand g0 jJonahJameson ⟨0⟩)
    humbleSpell ⟨0⟩) suspectSpell ⟨0⟩) clone ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let jjj := handCardNamed g0 ⟨0⟩ "J. Jonah Jameson"
  -- Cast J. Jonah Jameson -> ETB targets Grizzly Bears
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast jjj.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 20
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let suspectedOk := bear2.status.suspected &&
    (g2.currentKeywords bear2).any (· == Keyword.menace) &&
    !g2.mayDeclareAsBlocker bear2
  -- 2533: Clone copying suspected Grizzly Bears is NOT suspected and has no menace!
  let cl := handCardNamed g2 ⟨0⟩ "Clone"
  let gCl1 := passBoth (mustApply (mustApply g2 ⟨0⟩ (.cast cl.id)) ⟨0⟩ .pay)
  let gCl2 := match gCl1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      let pick := cs.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopy && c.grantor == some bear2.id) |>.getD cs[0]!
      Idle.settle (mustApply gCl1 ⟨0⟩ (.chooseReplacement pick)) 20
    | _ => Idle.settle gCl1 20
  let copiedBears := (gCl2.permanentsOf ⟨0⟩).filter (fun o => gCl2.name o == "Grizzly Bears")
  let cloneNotSuspected := copiedBears.size == 2 &&
    copiedBears.any (fun o => o.id != bear2.id && !o.status.suspected &&
      !(gCl2.currentKeywords o).any (· == Keyword.menace) && gCl2.mayDeclareAsBlocker o)
  -- 2534 & 2535: Suspecting Grizzly Bears again is a no-op; suspecting Hill Giant leaves both suspected!
  let sus1 := handCardNamed g2 ⟨0⟩ "Accuse"
  let gReSus := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ sus1.id (.permanent bear2.id)) ⟨0⟩ .pay) 20
  let reSusStillOk := (namedPermanent gReSus "Grizzly Bears").status.suspected &&
    (namedPermanent gReSus "Grizzly Bears").status.suspectedEventIdx == bear2.status.suspectedEventIdx
  let giant := namedPermanent gReSus "Hill Giant"
  let gBoth0 := addToHand gReSus suspectSpell ⟨0⟩
  let sus2 := handCardNamed gBoth0 ⟨0⟩ "Accuse"
  let gBoth := Idle.settle (mustApply (proposeTargeted gBoth0 ⟨0⟩ sus2.id (.permanent giant.id)) ⟨0⟩ .pay) 20
  let bothSuspected := (namedPermanent gBoth "Grizzly Bears").status.suspected &&
    (namedPermanent gBoth "Hill Giant").status.suspected
  -- Attacking with suspected Grizzly Bears triggers JJJ -> creates a Treasure token!
  let gAtk := Idle.settle (mustApply (passBoth (skipTo g2 .beginningOfCombat 80))
    ⟨0⟩ (.declareAttackers #[bear2.id])) 20
  let treasureCreated := (gAtk.permanentsOf ⟨0⟩).any (fun o =>
    gAtk.hasSubtype o .treasure && o.printed.isToken)
  -- 2532: Losing all abilities removes menace & can't-block while status.suspected remains true!
  let hum := handCardNamed g2 ⟨0⟩ "Humble Test"
  let gHum := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ hum.id (.permanent bear2.id)) ⟨0⟩ .pay) 20
  let bearHum := namedPermanent gHum "Grizzly Bears"
  let loseAbilKeepsSuspected := bearHum.status.suspected &&
    !(gHum.currentKeywords bearHum).any (· == Keyword.menace) && gHum.mayDeclareAsBlocker bearHum
  suspectedOk && cloneNotSuspected && reSusStillOk && bothSuspected &&
    treasureCreated && loseAbilKeepsSuspected

/-! ## 2536–2540 — `Katara, the Fearless` -/

#guard (prmRuling 2536).comment.contains "keyword abilities, such as prowess, are triggered abilities"
#guard (prmRuling 2537).comment.contains "Replacement effects are unaffected"
#guard (prmRuling 2538).comment.contains "made separately for each instance"
#guard (prmRuling 2539).comment.contains "entering at the same time as Katara"
#guard (prmRuling 2540).comment.contains "trigger three times, not four"

/- Rulings 2536–2540 (`Katara, the Fearless`):
1. 2536: Keyword triggered abilities of Allies you control (`Iroh`'s Firebending 2) trigger twice (+4 `{R}`).
2. 2537: Replacement effects (`enters with a +1/+1 counter`) on an Ally are NOT doubled (only 1 counter).
3. 2538: Targeted Ally trigger makes independent target choices for each trigger instance!
4. 2539: `Behold the Sinister Six!` returning `Katara` and an Ally simultaneously doubles the Ally's ETB!
5. 2540: Controlling TWO copies of `Katara, the Fearless` triggers an Ally's trigger 3 times, NOT 4! -/
#guard
  let allyRepl := fromOracle [
    "Counter Ally", "{1}{G}", "Creature — Human Ally", "1/1",
    "This creature enters with a +1/+1 counter on it."
  ]
  let allyPing := fromOracle [
    "Ping Ally", "{1}{R}", "Creature — Human Ally", "1/1",
    "When this creature enters, it deals 1 damage to any target."
  ]
  -- 2536: Katara doubles Iroh's Firebending 2 -> adds 4 {R}
  let gFb0 := addPermanent (addPermanent prmMain kataraTheFearless ⟨0⟩ ⟨0⟩) irohGrandLotus ⟨0⟩ ⟨0⟩
  let irohId := (namedPermanent gFb0 "Iroh, Grand Lotus").id
  let gFb1 := Idle.settle (mustApply (passBoth (skipTo gFb0 .beginningOfCombat 80))
    ⟨0⟩ (.declareAttackers #[irohId])) 20
  let keywordDoubledOk := (gFb1.player ⟨0⟩).manaPool.get (.colored .red) == 4
  -- 2537: Replacement effect (enters with a +1/+1 counter) is NOT doubled!
  let gRep0 := addPermanent (addToHand (withGreenMana prmMain ⟨0⟩ 2) allyRepl ⟨0⟩)
    kataraTheFearless ⟨0⟩ ⟨0⟩
  let ar := handCardNamed gRep0 ⟨0⟩ "Counter Ally"
  let gRep1 := Idle.settle (mustApply (mustApply gRep0 ⟨0⟩ (.cast ar.id)) ⟨0⟩ .pay) 20
  let replNotDoubled := (namedPermanent gRep1 "Counter Ally").status.counterCount .plusOnePlusOne == 1
  -- 2538: Separate targets chosen for each of the two ETB triggers (one at P1, one at Grizzly Bears)
  let gSep0 := addPermanent (addPermanent (addToHand (withRedMana prmMain ⟨0⟩ 2) allyPing ⟨0⟩)
    kataraTheFearless ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bearOpp := namedPermanent gSep0 "Grizzly Bears"
  let ap := handCardNamed gSep0 ⟨0⟩ "Ping Ally"
  let gSep1 := passBoth (mustApply (mustApply gSep0 ⟨0⟩ (.cast ap.id)) ⟨0⟩ .pay)
  -- Order the two waiting triggers, then choose two DIFFERENT targets!
  let gSep2 := match gSep1.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gSep1 ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gSep1
  let gSep3 := mustApply gSep2 ⟨0⟩ (.target (.player ⟨1⟩))
  let gSep4 := Idle.settle (mustApply gSep3 ⟨0⟩ (.target (.permanent bearOpp.id))) 20
  let independentTargetsOk := (gSep4.player ⟨1⟩).life == 19 &&
    (namedPermanent gSep4 "Grizzly Bears").status.damage == 1
  -- 2539: Simultaneous entry via Behold the Sinister Six! (Katara + Ping Ally enter together -> 2 triggers!)
  let gSim0 := addToGraveyard (addToGraveyard (addToHand (withBlackMana prmMain ⟨0⟩ 7)
    beholdTheSinisterSix ⟨0⟩) kataraTheFearless ⟨0⟩) allyPing ⟨0⟩
  let bss := handCardNamed gSim0 ⟨0⟩ "Behold the Sinister Six!"
  let katGy := graveyardCard gSim0 ⟨0⟩ "Katara, the Fearless"
  let apGy := graveyardCard gSim0 ⟨0⟩ "Ping Ally"
  let gSim1 := passBoth (mustApply (mustApply (mustApply gSim0 ⟨0⟩ (.cast bss.id))
    ⟨0⟩ (.targets #[.card katGy.id, .card apGy.id])) ⟨0⟩ .pay)
  let gSim2 := match gSim1.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gSim1 ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gSim1
  let gSim3 := Idle.settle (mustApply (mustApply gSim2 ⟨0⟩ (.target (.player ⟨1⟩)))
    ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let simultaneousOk := onBattlefield gSim3 "Katara, the Fearless" &&
    onBattlefield gSim3 "Ping Ally" && (gSim3.player ⟨1⟩).life == 18
  -- 2540: Two copies of Katara (with legend rule disabled) trigger Firebending 2 THREE times (6 {R}), not four!
  let gTwo0 := (addPermanent (addPermanent (addPermanent prmMain
    kataraTheFearless ⟨0⟩ ⟨0⟩) kataraTheFearless ⟨0⟩ ⟨0⟩)
    irohGrandLotus ⟨0⟩ ⟨0⟩).createEffect (.legendRuleOffThisTurn ⟨0⟩)
  let irohId2 := (namedPermanent gTwo0 "Iroh, Grand Lotus").id
  let gTwo1 := Idle.settle (mustApply (passBoth (skipTo gTwo0 .beginningOfCombat 80))
    ⟨0⟩ (.declareAttackers #[irohId2])) 30
  let twoKatarasThreeTriggers := (gTwo1.player ⟨0⟩).manaPool.get (.colored .red) == 6
  keywordDoubledOk && replNotDoubled && independentTargetsOk &&
    simultaneousOk && twoKatarasThreeTriggers

/-! ## 2541–2545 — `Spicy Oatmeal Pizza`, `Courier of Comestibles`, `Unlucky Cabbage Merchant` -/

#guard (prmRuling 2541).comment.contains "won't be dealt damage"
#guard (prmRuling 2542).comment.contains "any Food artifact, not just a Food artifact token"
#guard (prmRuling 2543).comment.contains "won't create any Food tokens"
#guard (prmRuling 2544).comment.contains "don't eat the cards"
#guard (prmRuling 2545).comment.contains "any Food artifact, not just a Food artifact token"

/- Rulings 2541, 2542, 2543, & 2545:
1. `Spicy Oatmeal Pizza` ETB deals 4 damage to target and 3 damage to you.
2. If the ETB target becomes illegal before resolution (e.g. destroyed in response by `Shock`),
   the ability fails to resolve and you are NOT dealt 3 damage (2541)!
3. Sacrificing non-token Food artifact `Spicy Oatmeal Pizza` to its own ability triggers
   `Unlucky Cabbage Merchant`'s `"Whenever you sacrifice a Food"` trigger (2542 & 2545)!
4. A targeted Food-token-creating spell whose target becomes illegal creates no Food tokens (2543)! -/
#guard
  -- 1. Legal target: P1 takes 4 (16), P0 takes 3 (17)
  let g0 := addToHand (withRedMana prmMain ⟨0⟩ 3) spicyOatmealPizza ⟨0⟩
  let sop := handCardNamed g0 ⟨0⟩ "Spicy Oatmeal Pizza"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sop.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let legalTargetOk := (g2.player ⟨1⟩).life == 16 && (g2.player ⟨0⟩).life == 17 &&
    onBattlefield g2 "Spicy Oatmeal Pizza"
  -- 2. Illegal target (Grizzly Bears killed by Shock in response) -> P0 stays at 20 life (2541)!
  let gIll0 := addPermanent (addToHand (addToHand (withRedMana prmMain ⟨0⟩ 4)
    spicyOatmealPizza ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent gIll0 "Grizzly Bears"
  let sopIll := handCardNamed gIll0 ⟨0⟩ "Spicy Oatmeal Pizza"
  let shIll := handCardNamed gIll0 ⟨0⟩ "Shock"
  let gIll1 := passBoth (mustApply (mustApply gIll0 ⟨0⟩ (.cast sopIll.id)) ⟨0⟩ .pay)
  let gIll2 := mustApply gIll1 ⟨0⟩ (.target (.permanent bear.id))
  -- Respond to Pizza ETB trigger with Shock targeting Grizzly Bears
  let gIll3 := Idle.settle (mustApply (proposeTargeted gIll2 ⟨0⟩ shIll.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let illegalNoSelfDamage := !onBattlefield gIll3 "Grizzly Bears" && (gIll3.player ⟨0⟩).life == 20
  -- 3. Sacrificing non-token Spicy Oatmeal Pizza triggers Unlucky Cabbage Merchant (2542 / 2545)!
  let gFood0 := addPermanent (addPermanent (withRedMana prmMain ⟨0⟩ 2)
    spicyOatmealPizza ⟨0⟩ ⟨0⟩) unluckyCabbageMerchant ⟨0⟩ ⟨0⟩
  let pizza := namedPermanent gFood0 "Spicy Oatmeal Pizza"
  let gFood1 := mustApply (mustApply gFood0 ⟨0⟩ (.activate pizza.id 0)) ⟨0⟩ .pay
  -- Merchant's trigger is on stack ABOVE Pizza's life-gain ability!
  let nonTokenFoodTriggered := gFood1.stack.size == 2 &&
    topOfStack gFood1 == "Unlucky Cabbage Merchant's ability"
  -- 4. Targeted Food-token-creating spell with illegal target creates NO Food tokens (2543)!
  let targetedFoodSpell := fromOracle [
    "Bake Target", "{1}{B}", "Instant",
    "Destroy target creature. Create a Food token."
  ]
  let gTf0 := addPermanent (addToHand (addToHand (everyColor prmMain ⟨0⟩ 4)
    targetedFoodSpell ⟨0⟩) shock ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bearTf := namedPermanent gTf0 "Grizzly Bears"
  let bt := handCardNamed gTf0 ⟨0⟩ "Bake Target"
  let shTf := handCardNamed gTf0 ⟨0⟩ "Shock"
  let gTf1 := mustApply (proposeTargeted gTf0 ⟨0⟩ bt.id (.permanent bearTf.id)) ⟨0⟩ .pay
  let gTf2 := Idle.settle (mustApply (proposeTargeted gTf1 ⟨0⟩ shTf.id (.permanent bearTf.id)) ⟨0⟩ .pay) 30
  let illegalNoFoodToken := !(gTf2.permanentsOf ⟨0⟩).any (fun o => gTf2.hasSubtype o .food && o.printed.isToken)
  legalTargetOk && illegalNoSelfDamage && nonTokenFoodTriggered && illegalNoFoodToken

end Mtg.Engine.PrmRulingTests.Part2
