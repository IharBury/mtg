import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from EosOracleTests.lean
/-!
# Edge of Eternities Bonus Sheet (EOS) Oracle rulings table invariants

Every official Gatherer judge ruling for *Edge of Eternities Bonus Sheet* (EOS)
is recorded in `uniqueOracleRulings`. Full EOS catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for EOS rulings live in `Mtg.Engine.EosOracleTests2`,
`Mtg.Engine.EosOracleTests3`, and `Mtg.Engine.Tests.EdgeOfEternitiesBonusSheet`.
-/

namespace Mtg.Engine.EosRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueEosOracleRulingCount == 73
#guard uniqueEosOracleRulings.all (fun r => (eosRuling r.id).id == r.id)
#guard uniqueEosOracleRulings.all (fun r => r.sets.any (· == "eos"))
#guard (uniqueEosOracleRulings.filter (fun r => r.id ≥ 5421)).size == 50

end Mtg.Engine.EosRulingTests.Part1

-- Merged from EosOracleTests2.lean
/-
# Engine behavior for Edge of Eternities Bonus Sheet (EOS) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for official Gatherer EOS Oracle
rulings `5421–5445` (plus shared EOS rulings `437`, `1272`, `1571`, `2064`, and
`5121`):
- **`Sunken Citadel`** (`5421`, `5470`): `"Land sources"` includes land
  permanents on the battlefield and land cards in hand/graveyard; two mana may
  be spent on one ability or split across two different abilities.
- **`Thespian's Stage`** (`5422`, `5449`, `5458`, `5466`): copies copiable
  values only (unanimated land, no counters), does not untap, skips ETB triggers
  and enters-with/as-enters replacements, loses `{T}: Add {C}`, and keeps its
  own `{2}, {T}` copy ability indefinitely.
- **`Meteor Crater`** (`5423`, `5460`): lands are colorless; cannot produce
  colorless mana; adds mana of any color among colored permanents you control.
- **`Mystifying Maze`** (`5424`, `5427`, `5464`): exiles an opponent's
  attacking creature (including one attacking a planeswalker or another player)
  and returns it tapped at the beginning of the next end step even if Mystifying
  Maze leaves the battlefield.
- **`Blast Zone`** (`5425`, `1272`, `5121`): `{X}{X}` requires paying `2 * X`;
  LKI charge counters after sacrificing itself destroy matching nonland
  permanents, with `{X}` in mana cost treated as 0 and non-copy tokens having
  mana value 0.
- **`Echoing Deeps`** (`5426`, `5430`, `5443`): declining enters untapped;
  copying a land card in a graveyard enters tapped as a copy of the printed land
  card with subtype `Cave` in addition, triggering copied ETB abilities and
  applying copied `"enters with"` / `"as enters"` replacements.
- **`Wandering Fumarole`** (`5428`, `5431`, `5432`, `5457`): Layer 7d P/T
  switching applies after all other P/T modifiers (such as `+2/+0`), switching
  twice restores original P/T, and nonlethal marked damage becomes lethal after
  switching.
- **`Blinkmoth Nexus`** (`5429`, `5442`, `1571`): summoning sickness prevents
  attacking and `{T}` abilities; can target itself with `+1/+1` once animated;
  activating after blocking does not remove it from combat.
- **`Contested War Zone`** (`5434`, `5446`, `5461`, `5465`): combat-damage
  control change does not tap or untap it, `"you"` follows its current
  controller, and `{1}, {T}` buffs all attacking creatures.
- **`Celestial Colonnade`** (`5435`, `5451`): tapping for mana after attacking
  does not remove it from combat, and tapping to pay an attack tax still lets it
  attack.
- **`Endless Sands`** (`5436`, `5445`, `2064`): linked exile returns exiled
  creature cards (not tokens or animated lands), and leaving and returning
  creates a new object with no access to previously exiled cards.
- **`Power Depot`** (`5437`, `5454`, `5463`, `5468`): enters with a `+1/+1`
  counter as a land, modular triggers on dying regardless of card types (and
  uses LKI `+1/+1` count when killed as a creature by minus-one/minus-one counters), cannot
  be cast as a spell, and its restricted mana cannot pay non-battlefield
  artifact card abilities.
- **`Gemstone Caverns`** (`5438`, `437`): non-starting-player pregame placement
  with a luck counter and hand exile; multiple copies survive pregame until
  Turn 1 upkeep SBA legend rule; produces `{C}` without a luck counter and any
  color with one.
- **`Inventors' Fair`** (`5444`, `5450`, `5467`): upkeep intervening-if checks
  three artifacts on trigger and resolution (allowing different artifacts).
-/

namespace Mtg.Engine.EosRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eosMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrEos2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesEos2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 5421, 5470 — `Sunken Citadel` (land sources in any zone; splitting two mana) -/

#guard (eosRuling 5421).comment.contains "\"Land sources\" include any objects with the card type land"
#guard (eosRuling 5470).comment.contains "spend the two mana added by the last ability on the same ability or on two different abilities"

#guard
  -- 5421 & 5470: Sunken Citadel chooses red as it enters tapped; tapping its second ability adds
  -- {R}{R} spendable on battlefield land abilities AND land cards in hand (cycling), split across
  -- two different abilities, and NOT spendable on a creature spell or creature ability!
  let cyclingLand : CardDef := fromOracle [
    "Cycle Dune",
    "Land",
    "{T}: Add {R}.",
    "Cycling {R}"
  ]
  let g0 := addToHand eosMain2 sunkenCitadel ⟨0⟩
  let scCard := handCardNamed g0 ⟨0⟩ "Sunken Citadel"
  let g1 := mustApply g0 ⟨0⟩ (.playLand scCard.id)
  -- Choose red as Sunken Citadel enters tapped
  let g2 :=
    match g1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .asEntersChooseColor .red) with
      | some rid => mustApply g1 ⟨0⟩ (.chooseReplacement rid)
      | none => g1
    | _ => g1
  let sc := namedPermanent g2 "Sunken Citadel"
  let enteredTappedRed := sc.status.tapped && sc.status.chosenColor == some .red
  let g3 := setTapped g2 sc.id false
  let g3 := addToHand (addPermanent g3 desertedTemple ⟨0⟩ ⟨0⟩) cyclingLand ⟨0⟩
  let g3 := addPermanent g3 mountain ⟨0⟩ ⟨0⟩
  let g3 := setTapped g3 (namedPermanent g3 "Mountain").id true
  -- Activate Sunken Citadel's second mana ability (index 1) -> {R}{R} for land sources
  let g4 := mustApply g3 ⟨0⟩ (.activateManaAbility sc.id 1 #[.colored .red, .colored .red] #[])
  let pool := (g4.player ⟨0⟩).manaPool
  let cantPaySpell := !pool.canPay (ManaCost.ofColor .red) (ManaSpend.forSpell (types := #[.instant]))
  let cantPayCreatureAb := !pool.canPay (ManaCost.ofColor .red)
    (ManaSpend.forAbility (sourceTypes := #[.creature]) (sourceOnBattlefield := true))
  let canPayHandLand := pool.canPay (ManaCost.ofColor .red)
    (ManaSpend.forAbility (sourceTypes := #[.land]) (sourceOnBattlefield := false))
  -- Split the {R}{R}: spend {R} on Deserted Temple ({1}, {T}: Untap Mountain) and {R} on cycling Cycle Dune from hand!
  let dt := namedPermanent g4 "Deserted Temple"
  let mtn := namedPermanent g4 "Mountain"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.activate dt.id 1)) ⟨0⟩ (.target (.permanent mtn.id))) ⟨0⟩ .pay) 40
  let cyc := handCardNamed g5 ⟨0⟩ "Cycle Dune"
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.activate cyc.id (abIdx g5 cyc "Draw a card"))) ⟨0⟩ .pay) 40
  let splitWorked := !(namedPermanent g6 "Mountain").status.tapped && inGraveyard g6 ⟨0⟩ "Cycle Dune"
  enteredTappedRed && cantPaySpell && cantPayCreatureAb && canPayHandLand && splitWorked

/-! ## 5422, 5449, 5458, 5466 — `Thespian's Stage` (copiable values, no ETB/counters, indefinite, stays tapped) -/

#guard (eosRuling 5422).comment.contains "Thespian's Stage will become just the \"unanimated\" land"
#guard (eosRuling 5449).comment.contains "No enters-the-battlefield abilities of the land Thespian's Stage is copying will trigger"
#guard (eosRuling 5458).comment.contains "The permanent will no longer have the first ability of Thespian's Stage"
#guard (eosRuling 5466).comment.contains "Thespian's Stage doesn't become untapped when it becomes a copy"

#guard
  -- 5422, 5458, 5466: Animate Celestial Colonnade into a 4/4 Elemental creature, then copy it with
  -- Thespian's Stage: Stage becomes an unanimated Celestial Colonnade (not a creature!), stays tapped,
  -- loses `{T}: Add {C}`, gains `{T}: Add {W} or {U}` & animate, and keeps `{2}, {T}` copy ability!
  let g0 := addPermanent (addPermanent eosMain2 thespiansStage ⟨0⟩ ⟨0⟩) celestialColonnade ⟨0⟩ ⟨0⟩
  let g0 := everyColor g0 ⟨0⟩ 10
  let col0 := namedPermanent g0 "Celestial Colonnade"
  let stg0 := namedPermanent g0 "Thespian's Stage"
  -- Animate Celestial Colonnade (index 1)
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate col0.id 1)) ⟨0⟩ .pay) 40
  let colIsCreature := g1.isCreature (g1.object! col0.id)
  -- Activate Thespian's Stage (index 1) targeting animated Celestial Colonnade
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate stg0.id 1)) ⟨0⟩ (.target (.permanent col0.id))) ⟨0⟩ .pay) 40
  let stg2 := g2.object! stg0.id
  let notCreature := !g2.isCreature stg2
  let stillTapped := stg2.status.tapped
  let namedCol := g2.name stg2 == "Celestial Colonnade"
  let manaTypes := g2.intrinsicLandMana stg2
  let lostColorlessGainedWU := !manaTypes.contains .colorless && manaTypes.contains (.colored .white) && manaTypes.contains (.colored .blue)
  -- Keeps its own copy ability (3 activated abilities total: {T}: Add W/U, {3}{W}{U}: animate, {2}{T}: copy)
  let keptCopyAb := (g2.activatedAbilitiesOf stg2).size == 3
  -- 5449: Copying Blast Zone does NOT give Thespian's Stage a charge counter; copying Lotus Field does NOT trigger sacrifice!
  let gB0 := addPermanent (addPermanent eosMain2 thespiansStage ⟨0⟩ ⟨0⟩) blastZone ⟨0⟩ ⟨0⟩
  let gB0 := addPermanent (everyColor gB0 ⟨0⟩ 6) lotusField ⟨0⟩ ⟨0⟩
  let stgB := namedPermanent gB0 "Thespian's Stage"
  let bzB := namedPermanent gB0 "Blast Zone"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB0 ⟨0⟩ (.activate stgB.id 1)) ⟨0⟩ (.target (.permanent bzB.id))) ⟨0⟩ .pay) 40
  let noChargeCounter := (gB1.object! stgB.id).status.charge == 0
  let gB2 := setTapped gB1 stgB.id false
  let lfB := namedPermanent gB2 "Lotus Field"
  -- Re-copy Lotus Field using the preserved copy ability (last activated ability)
  let copyIdx := (gB2.activatedAbilitiesOf (gB2.object! stgB.id)).size - 1
  let gB3 := Idle.settle (mustApply (mustApply (mustApply gB2 ⟨0⟩ (.activate stgB.id copyIdx)) ⟨0⟩ (.target (.permanent lfB.id))) ⟨0⟩ .pay) 40
  let noEtbSacrifice := gB3.name (gB3.object! stgB.id) == "Lotus Field" && gB3.battlefield.size == 3
  colIsCreature && notCreature && stillTapped && namedCol && lostColorlessGainedWU && keptCopyAb && noChargeCounter && noEtbSacrifice

/-! ## 5423, 5460 — `Meteor Crater` (lands are colorless; can't produce colorless; colored permanent colors) -/

#guard (eosRuling 5423).comment.contains "Almost all lands are colorless"
#guard (eosRuling 5460).comment.contains "Meteor Crater's ability can't produce colorless mana"

#guard
  -- 5423 & 5460: With only lands (colorless), Meteor Crater produces NO mana and cannot add {C}.
  -- With Grizzly Bears (green), Meteor Crater produces {G} (and still cannot produce {C} or {U}).
  let g0 := addPermanent (addPermanent eosMain2 meteorCrater ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let mc0 := namedPermanent g0 "Meteor Crater"
  let noneWithOnlyLands := (g0.intrinsicLandMana mc0).isEmpty &&
    isErrEos2 (g0.apply ⟨0⟩ (.tapForMana mc0.id .colorless))
  let g1 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let mc1 := namedPermanent g1 "Meteor Crater"
  let onlyGreen := g1.intrinsicLandMana mc1 == #[.colored .green] &&
    isErrEos2 (g1.apply ⟨0⟩ (.tapForMana mc1.id .colorless))
  let g2 := mustApply g1 ⟨0⟩ (.tapForMana mc1.id (.colored .green))
  let addedGreen := (g2.player ⟨0⟩).manaPool.get (.colored .green) == 1
  noneWithOnlyLands && onlyGreen && addedGreen

/-! ## 5424, 5427, 5464 — `Mystifying Maze` (attacking opponent's creature; returns even if Maze leaves) -/

#guard (eosRuling 5424).comment.contains "continues to be an attacking creature through the end of combat step"
#guard (eosRuling 5427).comment.contains "returned to the battlefield even if Mystifying Maze is no longer on the battlefield"
#guard (eosRuling 5464).comment.contains "doesn't have to be attacking you. It can be attacking a planeswalker"

#guard
  -- 5427: Opponent attacks with Grizzly Bears; Player 0 exiles it with Mystifying Maze, then
  -- Strip Mine destroys Mystifying Maze before the end step; Grizzly Bears still returns tapped at end step!
  let g0 := addPermanent (addPermanent (addPermanent eosMain2 mystifyingMaze ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) stripMine ⟨0⟩ ⟨0⟩
  let g1 := skipToPending g0 .declareAttackers 40
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bears1.id])
  -- Pass priority from Player 0 to Player 1 in declare attackers step, then supply mana for Mystifying Maze
  let g3 := everyColor (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ 6
  let maze := namedPermanent g3 "Mystifying Maze"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨1⟩ (.activate maze.id 1)) ⟨1⟩ (.target (.permanent bears1.id))) ⟨1⟩ .pay) 40
  let exiledNow := !onBattlefield g4 "Grizzly Bears" && inExile g4 "Grizzly Bears"
  -- Player 0 sacrifices Strip Mine to destroy Mystifying Maze before the end step!
  let sm := namedPermanent g4 "Strip Mine"
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.activate sm.id 1)) ⟨0⟩ (.target (.permanent maze.id))) 40
  let mazeGone := !onBattlefield g5 "Mystifying Maze"
  -- Advance to end step and settle delayed return trigger!
  let g6 := Idle.settle (skipTo g5 .end 60) 40
  let returnedTapped := onBattlefield g6 "Grizzly Bears" && (namedPermanent g6 "Grizzly Bears").status.tapped
  exiledNow && mazeGone && returnedTapped

/-! ## 5425, 1272, 5121 — `Blast Zone` (`{X}{X}` = `2*X`; LKI charge counters; MV 0 for `{X}` & tokens) -/

#guard (eosRuling 5425).comment.contains "An activation cost of {X}{X} means that you pay twice X"
#guard (eosRuling 1272).comment.contains "X is 0 for the purpose of determining its mana value"
#guard (eosRuling 5121).comment.contains "Every token has mana value 0 unless it is copying something"

#guard
  -- 5425: Blast Zone enters with 1 charge counter. Activating `{X}{X}, {T}` with X = 1 costs {2}
  -- (not {1}!), putting 1 charge counter on Blast Zone (total 2). Sacrificing Blast Zone destroys
  -- Grizzly Bears (MV 2) while leaving Hill Giant (MV 4), a 0-MV token, and Lands untouched!
  let g0 := addToHand eosMain2 blastZone ⟨0⟩
  let bzCard := handCardNamed g0 ⟨0⟩ "Blast Zone"
  let g1 := mustApply g0 ⟨0⟩ (.playLand bzCard.id)
  let bz1 := namedPermanent g1 "Blast Zone"
  let enteredWith1 := bz1.status.charge == 1
  -- With only {1} mana, choosing X = 1 for {X}{X} reverses (cannot pay {2})!
  let gOnly1 := withRedMana g1 ⟨0⟩ 1
  let gProp1 := mustApply (mustApply gOnly1 ⟨0⟩ (.activate bz1.id 1)) ⟨0⟩ (.chooseX 1)
  let cantPaySingle :=
    match gProp1.apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gRev => gRev.log.any (fun s => mentions s "reversed") && gRev.stack.isEmpty
  -- With {2} mana, X = 1 pays {2} and puts 1 charge counter (total 2)
  let g2 := withRedMana g1 ⟨0⟩ 2
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate bz1.id 1)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay) 40
  let nowTwo := (namedPermanent g3 "Blast Zone").status.charge == 2
  -- Add targets: Grizzly Bears (MV 2), Hill Giant (MV 4), 1/1 token (MV 0), Mountain (Land)
  let tokDef : CardDef := { grizzlyBears with name := "Zero Token", manaCost := ManaCost.empty, isToken := true }
  let g4 := addPermanent (addPermanent (addPermanent (addPermanent g3 grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) tokDef ⟨1⟩ ⟨1⟩) mountain ⟨1⟩ ⟨1⟩
  let bz4 := namedPermanent g4 "Blast Zone"
  let g4 := withRedMana (setTapped g4 bz4.id false) ⟨0⟩ 3
  -- Activate `{3}, {T}, Sacrifice Blast Zone`: uses LKI charge count = 2!
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.activate bz4.id 2)) ⟨0⟩ .pay) 40
  let destroyedMV2Only := !onBattlefield g5 "Grizzly Bears" &&
    onBattlefield g5 "Hill Giant" && onBattlefield g5 "Zero Token" && onBattlefield g5 "Mountain"
  enteredWith1 && cantPaySingle && nowTwo && destroyedMV2Only

/-! ## 5426, 5430, 5443 — `Echoing Deeps` (decline enters untapped; copy GY land tapped + Cave + ETB/counters) -/

#guard (eosRuling 5426).comment.contains "Any \"enters\" abilities of the copied land card will trigger when Echoing Deeps enters"
#guard (eosRuling 5430).comment.contains "Echoing Deeps copies exactly what was printed on the original land card"
#guard (eosRuling 5443).comment.contains "choose to have Echoing Deeps not copy anything, it enters the battlefield untapped"

#guard
  -- 5443: Declining to copy a graveyard land lets Echoing Deeps enter UNTAPPED!
  let gDecl0 := addToGraveyard (addToHand eosMain2 echoingDeeps ⟨0⟩) blastZone ⟨1⟩
  let edDecl := handCardNamed gDecl0 ⟨0⟩ "Echoing Deeps"
  let gDecl1 := mustApply gDecl0 ⟨0⟩ (.playLand edDecl.id)
  let gDecl2 :=
    match gDecl1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .declineEntersAsCopy) with
      | some rid => mustApply gDecl1 ⟨0⟩ (.chooseReplacement rid)
      | none => gDecl1
    | _ => gDecl1
  let declinedUntapped := onBattlefield gDecl2 "Echoing Deeps" &&
    !(namedPermanent gDecl2 "Echoing Deeps").status.tapped
  -- 5426 & 5430: Copying Blast Zone in opponent's graveyard enters TAPPED, as a Cave, WITH a charge counter!
  let gCopy0 := addToGraveyard (addToHand eosMain2 echoingDeeps ⟨0⟩) blastZone ⟨1⟩
  let edCopy := handCardNamed gCopy0 ⟨0⟩ "Echoing Deeps"
  let gCopy1 := mustApply gCopy0 ⟨0⟩ (.playLand edCopy.id)
  let gCopy2 :=
    match gCopy1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .entersAsCopy) with
      | some rid => mustApply gCopy1 ⟨0⟩ (.chooseReplacement rid)
      | none => gCopy1
    | _ => gCopy1
  let bzCopy := namedPermanent gCopy2 "Blast Zone"
  let copiedTappedCaveCounter := bzCopy.status.tapped &&
    gCopy2.hasSubtype bzCopy .cave && bzCopy.status.charge == 1
  -- 5426: Copying Lotus Field in graveyard triggers its ETB "sacrifice two lands" ability!
  let gLf0 := addPermanent (addPermanent (addToGraveyard (addToHand eosMain2 echoingDeeps ⟨0⟩) lotusField ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let edLf := handCardNamed gLf0 ⟨0⟩ "Echoing Deeps"
  let gLf1 := mustApply gLf0 ⟨0⟩ (.playLand edLf.id)
  let gLf2 :=
    match gLf1.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun c => c.kind == .entersAsCopy) with
      | some rid => mustApply gLf1 ⟨0⟩ (.chooseReplacement rid)
      | none => gLf1
    | _ => gLf1
  let lfTriggered := gLf2.stack.size == 1 && onBattlefield gLf2 "Lotus Field" &&
    gLf2.hasSubtype (namedPermanent gLf2 "Lotus Field") .cave
  declinedUntapped && copiedTappedCaveCounter && lfTriggered

/-! ## 5428, 5431, 5432, 5457 — `Wandering Fumarole` (Layer 7d P/T switch, double switch, lethal damage) -/

#guard (eosRuling 5428).comment.contains "nonlethal damage dealt to a creature may become lethal if you switch its power and toughness"
#guard (eosRuling 5431).comment.contains "switch Wandering Fumarole's power and toughness, then give it +2/+0 later in the turn, it's a 4/3 creature"
#guard (eosRuling 5432).comment.contains "target a 1/2 creature then give it +2/+0 later in the turn, it's a 2/3 creature"
#guard (eosRuling 5457).comment.contains "Switching a creature's power and toughness twice"

#guard
  -- 5431, 5457, 5428: Animate Wandering Fumarole (1/4), switch P/T -> 4/1, then apply +2/+0 -> 4/3
  -- (Layer 7c before 7d!), switch again -> 3/4, and verify 2 damage dealt while 1/4 becomes lethal after switch to 4/1!
  let g0 := everyColor (addPermanent eosMain2 wanderingFumarole ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let wf0 := namedPermanent g0 "Wandering Fumarole"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate wf0.id 1)) ⟨0⟩ .pay) 40
  let is14 := g1.power (g1.object! wf0.id) == 1 && g1.toughness (g1.object! wf0.id) == 4
  -- Activate granted "{0}: Switch power and toughness" (ability index 2)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activate wf0.id 2)) 40
  let is41 := g2.power (g2.object! wf0.id) == 4 && g2.toughness (g2.object! wf0.id) == 1
  -- Give +2/+0 after switching -> Layer 7c makes it 3/4, then Layer 7d switches to 4/3!
  let g3 := g2.createEffect (.pump wf0.id 2 0)
  let is43 := g3.power (g3.object! wf0.id) == 4 && g3.toughness (g3.object! wf0.id) == 3
  -- Switch a second time -> back to 3/4!
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.activate wf0.id 2)) 40
  let is34 := g4.power (g4.object! wf0.id) == 3 && g4.toughness (g4.object! wf0.id) == 4
  -- 5428: Shock (2 damage) on 1/4 Wandering Fumarole is nonlethal; switching P/T to 4/1 makes it lethal!
  let gD0 := everyColor (addToHand g1 shock ⟨0⟩) ⟨0⟩ 2
  let sh := handCardNamed gD0 ⟨0⟩ "Shock"
  let gD1 := Idle.settle (mustApply (proposeTargeted gD0 ⟨0⟩ sh.id (.permanent wf0.id)) ⟨0⟩ .pay) 40
  let survivedAt14 := onBattlefield gD1 "Wandering Fumarole"
  let gD2 := Idle.settle (mustApply gD1 ⟨0⟩ (.activate wf0.id 2)) 40
  let diedAfterSwitch := !onBattlefield gD2 "Wandering Fumarole" && inGraveyard gD2 ⟨0⟩ "Wandering Fumarole"
  is14 && is41 && is43 && is34 && survivedAt14 && diedAfterSwitch

/-! ## 5429, 5442, 1571 — `Blinkmoth Nexus` & animated creature-land summoning sickness -/

#guard (eosRuling 5429).comment.contains "Blinkmoth Nexus can be the target of its last ability after activating its middle ability"
#guard (eosRuling 5442).comment.contains "won't be able to activate its {T} abilities or attack with it that turn"
#guard (eosRuling 1571).comment.contains "won’t be able to activate its mana ability or attack with it that turn"

#guard
  -- 5442 & 1571: Playing Blinkmoth Nexus this turn and animating it gives it summoning sickness
  -- (cannot tap for mana or attack this turn).
  let gS0 := everyColor (addToHand eosMain2 blinkmothNexus ⟨0⟩) ⟨0⟩ 4
  let bnCard := handCardNamed gS0 ⟨0⟩ "Blinkmoth Nexus"
  let gS1 := mustApply gS0 ⟨0⟩ (.playLand bnCard.id)
  let bn1 := namedPermanent gS1 "Blinkmoth Nexus"
  let gS2 := Idle.settle (mustApply (mustApply gS1 ⟨0⟩ (.activate bn1.id 1)) ⟨0⟩ .pay) 40
  let cantTapSick := isErrEos2 (gS2.apply ⟨0⟩ (.tapForMana bn1.id .colorless))
  let gSAtk := skipToPending gS2 .declareAttackers 40
  let cantAttackSick := isErrEos2 (gSAtk.apply ⟨0⟩ (.declareAttackers #[bn1.id]))
  -- 5429: On a later turn (not summoning sick), Blinkmoth Nexus can animate, block Grizzly Bears,
  -- then tap itself to give itself +1/+1 (becoming 2/2) and stay in combat to trade with 2/2 Bears!
  let gC0 := readyCreaturesEos2 (addPermanent (addPermanent eosMain2 grizzlyBears ⟨0⟩ ⟨0⟩) blinkmothNexus ⟨1⟩ ⟨1⟩)
  let gC1 := skipToPending gC0 .declareAttackers 40
  let bears := namedPermanent gC1 "Grizzly Bears"
  let gC2 := mustApply gC1 ⟨0⟩ (.declareAttackers #[bears.id])
  let gC3 := everyColor (mustApply gC2 ⟨0⟩ .pass) ⟨1⟩ 4
  let bnC := namedPermanent gC3 "Blinkmoth Nexus"
  -- Player 1 animates Blinkmoth Nexus into a 1/1 Blinkmoth artifact creature with flying
  let gC4 := Idle.settle (mustApply (mustApply gC3 ⟨1⟩ (.activate bnC.id 1)) ⟨1⟩ .pay) 40
  let gC5 := skipToPending gC4 .declareBlockers 40
  -- Player 1 blocks Grizzly Bears with Blinkmoth Nexus
  let gC6 := mustApply gC5 ⟨1⟩ (.declareBlockers #[(bnC.id, bears.id)])
  -- Player 0 passes in declare blockers; Player 1 activates Blinkmoth Nexus's last ability targeting itself!
  let gC7 := everyColor (mustApply gC6 ⟨0⟩ .pass) ⟨1⟩ 4
  let gC8 := Idle.settle (mustApply (mustApply (mustApply gC7 ⟨1⟩ (.activate bnC.id 2)) ⟨1⟩ (.target (.permanent bnC.id))) ⟨1⟩ .pay) 40
  let buffed22 := gC8.power (gC8.object! bnC.id) == 2 && gC8.toughness (gC8.object! bnC.id) == 2
  -- Proceed through combat damage: both 2/2 Bears and 2/2 Blinkmoth Nexus die (Nexus was NOT removed from combat!)
  let gC9 := skipTo gC8 .postcombatMain 60
  let tradedInCombat := !onBattlefield gC9 "Grizzly Bears" && !onBattlefield gC9 "Blinkmoth Nexus" && life gC9 ⟨1⟩ == 20
  cantTapSick && cantAttackSick && buffed22 && tradedInCombat

/-! ## 5434, 5435, 5451 — `Contested War Zone` & `Celestial Colonnade` -/

#guard (eosRuling 5434).comment.contains "Gaining control of Contested War Zone doesn't cause it to tap or untap"
#guard (eosRuling 5435).comment.contains "attack with it and tap it to pay for that cost. It will still attack in this case"
#guard (eosRuling 5451).comment.contains "Once Celestial Colonnade has attacked, tapping it for mana won't remove it from combat"

#guard
  -- 5434: Contested War Zone starts tapped under Player 1; Player 0's Grizzly Bears deals combat
  -- damage to Player 1 -> Player 0 gains control of Contested War Zone and it remains tapped!
  let gW0 := readyCreaturesEos2 (addPermanent (addPermanent eosMain2 grizzlyBears ⟨0⟩ ⟨0⟩) contestedWarZone ⟨1⟩ ⟨1⟩)
  let wz0 := namedPermanent gW0 "Contested War Zone"
  let gW0 := gW0.becomeTapped wz0
  let gW1 := skipToPending gW0 .declareAttackers 40
  let bears := namedPermanent gW1 "Grizzly Bears"
  let gW2 := skipTo (mustApply gW1 ⟨0⟩ (.declareAttackers #[bears.id])) .postcombatMain 60
  let wz2 := namedPermanent gW2 "Contested War Zone"
  let stolenStillTapped := gW2.controllerOf wz2 == some ⟨0⟩ && wz2.status.tapped
  -- 5451: Celestial Colonnade (vigilance) attacks untapped, then taps for {W} during combat and still deals 4 damage!
  let gCol0 := readyCreaturesEos2 (everyColor (addPermanent eosMain2 celestialColonnade ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
  let col := namedPermanent gCol0 "Celestial Colonnade"
  let gCol1 := Idle.settle (mustApply (mustApply gCol0 ⟨0⟩ (.activate col.id 1)) ⟨0⟩ .pay) 40
  let gCol2 := skipToPending gCol1 .declareAttackers 40
  let gCol3 := mustApply gCol2 ⟨0⟩ (.declareAttackers #[col.id])
  let untappedAttacking := !(gCol3.object! col.id).status.tapped
  let gCol4 := mustApply gCol3 ⟨0⟩ (.tapForMana col.id (.colored .white))
  let gCol5 := skipTo gCol4 .postcombatMain 60
  let stillDealt4 := life gCol5 ⟨1⟩ == 16
  stolenStillTapped && untappedAttacking && stillDealt4

/-! ## 5436, 5445, 2064 — `Endless Sands` (linked exile, leaving resets link, non-creature cards don't return) -/

#guard (eosRuling 5436).comment.contains "considered a new object without access to the cards exiled by the old object"
#guard (eosRuling 5445).comment.contains "won't return that token or card from exile"
#guard (eosRuling 2064).comment.contains "Desert is a land subtype with no special meaning"

#guard
  -- 5445: Exile both Grizzly Bears (creature card) and an animated Mutavault (land card, not a creature card
  -- in exile) with Endless Sands. Sacrificing Endless Sands returns Grizzly Bears and leaves Mutavault in exile!
  let g0 := readyCreaturesEos2 (everyColor (addPermanent (addPermanent (addPermanent eosMain2 endlessSands ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) mutavault ⟨0⟩ ⟨0⟩) ⟨0⟩ 10)
  let es := namedPermanent g0 "Endless Sands"
  let bears := namedPermanent g0 "Grizzly Bears"
  let mv := namedPermanent g0 "Mutavault"
  -- Exile Grizzly Bears with Endless Sands
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate es.id 1)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  -- Untap Endless Sands, animate Mutavault, exile Mutavault with Endless Sands
  let g2 := setTapped g1 es.id false
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate mv.id 1)) ⟨0⟩ .pay) 40
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate es.id 1)) ⟨0⟩ (.target (.permanent mv.id))) ⟨0⟩ .pay) 40
  -- Untap and activate Endless Sands's last ability ({4}, {T}, Sacrifice)
  let g5 := setTapped g4 es.id false
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.activate es.id 2)) ⟨0⟩ .pay) 40
  let returnedBearsOnly := onBattlefield g6 "Grizzly Bears" && !onBattlefield g6 "Mutavault" && inExile g6 "Mutavault"
  -- 5436: If Endless Sands leaves and returns as a new object, sacrificing the new object does NOT return old exiled cards!
  let gL0 := everyColor (addPermanent (addPermanent eosMain2 endlessSands ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 10
  let esL := namedPermanent gL0 "Endless Sands"
  let bearsL := namedPermanent gL0 "Grizzly Bears"
  let gL1 := Idle.settle (mustApply (mustApply (mustApply gL0 ⟨0⟩ (.activate esL.id 1)) ⟨0⟩ (.target (.permanent bearsL.id))) ⟨0⟩ .pay) 40
  -- Bounce Endless Sands to hand and replay it (new object!)
  let (gL2, esHandId) := gL1.move esL.id (.hand ⟨0⟩)
  let gL3 := mustApply gL2 ⟨0⟩ (.playLand esHandId)
  let esNew := namedPermanent gL3 "Endless Sands"
  let gL4 := Idle.settle (mustApply (mustApply gL3 ⟨0⟩ (.activate esNew.id 2)) ⟨0⟩ .pay) 40
  let lostInDunes := !onBattlefield gL4 "Grizzly Bears" && inExile gL4 "Grizzly Bears"
  returnedBearsOnly && lostInDunes

/-! ## 5437, 5454, 5463, 5468 — `Power Depot` (Artifact Land, Modular 1, LKI minus-one/minus-one, restricted mana) -/

#guard (eosRuling 5437).comment.contains "modular will put a number of +1/+1 counters on the target artifact creature"
#guard (eosRuling 5454).comment.contains "Power Depot is a land, so it can only be played as a land. It cannot be cast as a spell"
#guard (eosRuling 5463).comment.contains "can't be spent to activate abilities of artifact cards in other zones"
#guard (eosRuling 5468).comment.contains "enters the battlefield with a +1/+1 counter, which does nothing while it's a land"

#guard
  -- 5454 & 5468: Power Depot cannot be cast as a spell; played as a land it enters tapped with a +1/+1
  -- counter (Modular 1); when destroyed as a noncreature Artifact Land, Modular triggers and moves its +1/+1
  -- counter onto target artifact creature!
  let artBot : CardDef := fromOracle ["Test Bot", "{2}", "Artifact Creature — Construct", "2/2"]
  let g0 := addPermanent (addToHand eosMain2 powerDepot ⟨0⟩) artBot ⟨0⟩ ⟨0⟩
  let pdCard := handCardNamed g0 ⟨0⟩ "Power Depot"
  let cantCast := isErrEos2 (g0.apply ⟨0⟩ (.cast pdCard.id))
  let g1 := mustApply g0 ⟨0⟩ (.playLand pdCard.id)
  let pd1 := namedPermanent g1 "Power Depot"
  let enteredWithCounter := pd1.status.tapped && pd1.status.plusOnePlusOne == 1
  -- 5463: Power Depot's second mana ability pays for artifact spells and battlefield artifact abilities,
  -- NOT artifact cards in hand/graveyard (e.g. cycling/unearth)!
  let g2 := setTapped g1 pd1.id false
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility pd1.id 1 #[.colored .blue] #[])
  let pool := (g3.player ⟨0⟩).manaPool
  let manaRestrictionOk :=
    pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forSpell (types := #[.artifact])) &&
    pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forAbility (sourceTypes := #[.artifact]) (sourceOnBattlefield := true)) &&
    !pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forAbility (sourceTypes := #[.artifact]) (sourceOnBattlefield := false)) &&
    !pool.canPay (ManaCost.ofColor .blue) (ManaSpend.forSpell (types := #[.creature]))
  -- Destroy Power Depot with Strip Mine -> Modular trigger targets Test Bot and puts 1 +1/+1 counter on it!
  let g4 := addPermanent g3 stripMine ⟨0⟩ ⟨0⟩
  let sm := namedPermanent g4 "Strip Mine"
  let bot := namedPermanent g4 "Test Bot"
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.activate sm.id 1)) ⟨0⟩ (.target (.permanent pd1.id))
  let g6 := passBoth g5
  -- Modular trigger asks for target artifact creature (Test Bot), then optional accept!
  let g7 := passBoth (mustApply g6 ⟨0⟩ (.target (.permanent bot.id)))
  let g8 := Idle.settle (mustApply g7 ⟨0⟩ .accept) 40
  let modularMovedCounter := (namedPermanent g8 "Test Bot").status.plusOnePlusOne == 1
  -- 5437: If animated Power Depot (with a +1/+1 counter) dies to lethal -1/-1 counters simultaneously
  -- via SBA, LKI still sees its +1/+1 counter and Modular moves 1 +1/+1 counter onto Test Bot!
  let animLand : CardDef := fromOracle [
    "Animate Land Test",
    "{G}",
    "Instant",
    "Target land becomes a 1/1 creature until end of turn. It's still a land."
  ]
  let putNegTwo : CardDef := fromOracle [
    "Wither Touch",
    "{B}",
    "Instant",
    "Put two -1/-1 counters on target creature."
  ]
  let gN0 := everyColor (addToHand (addToHand (addPermanent (addToHand eosMain2 powerDepot ⟨0⟩) artBot ⟨0⟩ ⟨0⟩) animLand ⟨0⟩) putNegTwo ⟨0⟩) ⟨0⟩ 4
  let pdNCard := handCardNamed gN0 ⟨0⟩ "Power Depot"
  let gN1 := mustApply gN0 ⟨0⟩ (.playLand pdNCard.id)
  let pdN := namedPermanent gN1 "Power Depot"
  let botN := namedPermanent gN1 "Test Bot"
  let animCard := handCardNamed gN1 ⟨0⟩ "Animate Land Test"
  let gN2 := Idle.settle (mustApply (proposeTargeted gN1 ⟨0⟩ animCard.id (.permanent pdN.id)) ⟨0⟩ .pay) 40
  let negCard := handCardNamed gN2 ⟨0⟩ "Wither Touch"
  -- Put two -1/-1 counters on 2/2 (1/1 + 1 +1/+1 counter) Power Depot -> toughness 0 & counter cancellation simultaneously!
  let gN3 := passBoth (mustApply (proposeTargeted gN2 ⟨0⟩ negCard.id (.permanent pdN.id)) ⟨0⟩ .pay)
  let gN4 := passBoth (mustApply gN3 ⟨0⟩ (.target (.permanent botN.id)))
  let gN5 := Idle.settle (mustApply gN4 ⟨0⟩ .accept) 40
  let lkiModularWorked := !onBattlefield gN5 "Power Depot" && (namedPermanent gN5 "Test Bot").status.plusOnePlusOne == 1
  cantCast && enteredWithCounter && manaRestrictionOk && modularMovedCounter && lkiModularWorked

/-! ## 5438, 437 — `Gemstone Caverns` (non-starting player pregame, luck counter + hand exile, legend rule at Turn 1 upkeep) -/

#guard (eosRuling 5438).comment.contains "legend rule\" won't put the extras into that player's graveyard until just before the starting player gets priority"
#guard (eosRuling 437).comment.contains "starting player takes all such actions first in any order"

#guard
  -- 437 & 5438: Player 0 (starting player) with Gemstone Caverns in hand gets NO pregame offer.
  -- Player 1 (non-starting player) with TWO Gemstone Caverns and two Forests in hand puts BOTH
  -- Gemstone Caverns onto the battlefield with luck counters, exiling two cards from hand;
  -- when Turn 1 begins, SBA legend rule puts one Gemstone Caverns into Player 1's graveyard
  -- before Player 0 gets priority in the upkeep step!
  let g0 := emptyHand (emptyHand afterDraw ⟨0⟩) ⟨1⟩
  let g0 := addToHand g0 gemstoneCaverns ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (addToHand g0 gemstoneCaverns ⟨1⟩) gemstoneCaverns ⟨1⟩) forest ⟨1⟩) mountain ⟨1⟩
  let g0 := g0.change (.awaitingOpeningBegin true)
  let g1 := g0.applyOpeningHandActions
  -- Starting player (0) was skipped; prompt is for Player 1!
  let p1PromptedFirst :=
    match g1.pending with
    | .resolutionChoice ⟨1⟩ (.chooseBool _ _ _ _ (.beginOnBattlefield ids) _ _) => ids.size == 2
    | _ => false
  -- Player 1 accepts first Gemstone Caverns, then exiles Forest from hand
  let g2 := mustApply g1 ⟨1⟩ .accept
  let forestId := (handCardNamed g2 ⟨1⟩ "Forest").id
  let g3 := mustApply g2 ⟨1⟩ (.choosePermanents #[forestId])
  -- Player 1 accepts second Gemstone Caverns, then exiles Mountain from hand
  let g4 := mustApply g3 ⟨1⟩ .accept
  let mtnId := (handCardNamed g4 ⟨1⟩ "Mountain").id
  let g5 := mustApply g4 ⟨1⟩ (.choosePermanents #[mtnId])
  -- Both entered during pregame, then Turn 1 began and legend-rule SBA prompted Player 1 to choose which to keep!
  let bothExiled := inExile g5 "Forest" && inExile g5 "Mountain"
  let legendRuleAtUpkeep :=
    match g5.pending with
    | .chooseLegend ⟨1⟩ _ ids => ids.size == 2
    | _ => false
  let g6 :=
    match g5.pending with
    | .chooseLegend ⟨1⟩ _ ids =>
      match ids[0]? with
      | some keepId => mustApply g5 ⟨1⟩ (.keepLegend keepId)
      | none => g5
    | _ => g5
  let oneCavernsWithLuck :=
    (g6.battlefield.filter (fun o => o.name == "Gemstone Caverns")).size == 1 &&
    inGraveyard g6 ⟨1⟩ "Gemstone Caverns" &&
    (namedPermanent g6 "Gemstone Caverns").status.luck == 1
  -- Conditional mana + Reflecting Pool: with luck counter -> any color (not {C}); without -> {C} only!
  let gM0 := addPermanent (addPermanent eosMain2 gemstoneCaverns ⟨0⟩ ⟨0⟩) reflectingPool ⟨0⟩ ⟨0⟩
  let gc0 := namedPermanent gM0 "Gemstone Caverns"
  let rp0 := namedPermanent gM0 "Reflecting Pool"
  let rp0Out := (gM0.manaAbilityDefs rp0)[0]!.output.producibleTypes
  let noLuckOnlyC := gM0.intrinsicLandMana gc0 == #[.colorless] &&
    rp0Out == #[.colorless] &&
    ((mustApply gM0 ⟨0⟩ (.tapForMana rp0.id .colorless)).player ⟨0⟩).manaPool.get .colorless == 1 &&
    ((mustApply gM0 ⟨0⟩ (.tapForMana rp0.id (.colored .blue))).player ⟨0⟩).manaPool.get (.colored .blue) == 0
  let gM1 := gM0.addCounters gc0 .luck 1
  let gc1 := namedPermanent gM1 "Gemstone Caverns"
  let rp1 := namedPermanent gM1 "Reflecting Pool"
  let rp1Out := (gM1.manaAbilityDefs rp1)[0]!.output.producibleTypes
  let withLuckAnyColor := !(gM1.intrinsicLandMana gc1).contains .colorless &&
    (gM1.intrinsicLandMana gc1).size == 5 &&
    rp1Out.size == 5 && !rp1Out.contains .colorless &&
    ((mustApply gM1 ⟨0⟩ (.tapForMana rp1.id (.colored .blue))).player ⟨0⟩).manaPool.get (.colored .blue) == 1 &&
    ((mustApply gM1 ⟨0⟩ (.tapForMana rp1.id .colorless)).player ⟨0⟩).manaPool.get .colorless == 0
  let gM2 := mustApply gM1 ⟨0⟩ (.tapForMana gc1.id (.colored .blue))
  let tappedForBlue := (gM2.player ⟨0⟩).manaPool.get (.colored .blue) == 1
  p1PromptedFirst && bothExiled && legendRuleAtUpkeep && oneCavernsWithLuck &&
    noLuckOnlyC && withLuckAnyColor && tappedForBlue

/-! ## 5444, 5450, 5467, 1451 — `Inventors' Fair` (upkeep intervening-if & activation check) -/

#guard (eosRuling 5444).comment.contains "If you control three artifacts as the ability resolves, you gain 1 life"
#guard (eosRuling 5450).comment.contains "If you don't control three or more artifacts, it won't trigger"
#guard (eosRuling 5467).comment.contains "checked only as you activate it. It's not checked again as the ability resolves"
#guard (eosRuling 1451).comment.contains "story spotlights"

#guard
  -- 5450 & 5444: With 2 artifacts, Inventors' Fair does not trigger at upkeep.
  -- With 3 artifacts, it triggers and gains 1 life!
  let art1 : CardDef := fromOracle ["Tiny Rock A", "{1}", "Artifact"]
  let art2 : CardDef := fromOracle ["Tiny Rock B", "{1}", "Artifact"]
  let art3 : CardDef := fromOracle ["Tiny Rock C", "{1}", "Artifact"]
  let gTwo := addPermanent (addPermanent (addPermanent eosMain2 inventorsFair ⟨0⟩ ⟨0⟩) art1 ⟨0⟩ ⟨0⟩) art2 ⟨0⟩ ⟨0⟩
  let gTwoNext :=
    let g1 := skipTo (passBoth gTwo) .upkeep 120
    let g2 := if g1.activePlayer == ⟨1⟩ then skipTo (passBoth g1) .upkeep 120 else g1
    Idle.settle g2 40
  let noGainAt2 := life gTwoNext ⟨0⟩ == 20
  let gThree := addPermanent gTwo art3 ⟨0⟩ ⟨0⟩
  -- Advance to Player 0's next upkeep and resolve
  let gThreeNext :=
    let g1 := skipTo (passBoth gThree) .upkeep 120
    let g2 := if g1.activePlayer == ⟨1⟩ then skipTo (passBoth g1) .upkeep 120 else g1
    Idle.settle g2 40
  let gainedAt3 := life gThreeNext ⟨0⟩ == 21
  -- 5467: Tutor activation checks 3 artifacts only on activation (losing one in response still resolves)!
  let smashArt : CardDef := fromOracle ["Test Shatter", "{R}", "Instant", "Destroy target artifact."]
  let gAct0 := addToHand (addToLibraryTop (everyColor gThree ⟨0⟩ 8) art1 ⟨0⟩) smashArt ⟨0⟩
  let fair := namedPermanent gAct0 "Inventors' Fair"
  let rockA := namedPermanent gAct0 "Tiny Rock A"
  let gAct1 := mustApply (mustApply gAct0 ⟨0⟩ (.activate fair.id 1)) ⟨0⟩ .pay
  -- Respond by destroying one artifact so Player 0 controls only 2 artifacts when tutor resolves!
  let shCard := handCardNamed gAct1 ⟨0⟩ "Test Shatter"
  let gAct1b := passBoth (mustApply (proposeTargeted gAct1 ⟨0⟩ shCard.id (.permanent rockA.id)) ⟨0⟩ .pay)
  let onlyTwoLeft := (gAct1b.permanentsOf ⟨0⟩ |>.filter gAct1b.isArtifact).size == 2
  let gAct2 := passBoth gAct1b
  let foundId := ((gAct2.player ⟨0⟩).library.filter fun id => (gAct2.object! id).name == "Tiny Rock A")[0]!
  let gAct3 := Idle.settle (mustApply gAct2 ⟨0⟩ (.choosePermanents #[foundId])) 40
  let tutoredArtifact := onlyTwoLeft && inHand gAct3 ⟨0⟩ "Tiny Rock A"
  noGainAt2 && gainedAt3 && tutoredArtifact

end Mtg.Engine.EosRulingTests.Part2

-- Merged from EosOracleTests3.lean
/-
# Engine behavior for Edge of Eternities Bonus Sheet (EOS) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for official Gatherer EOS Oracle
rulings `5433`, `5439–5441`, `5446–5448`, `5452–5453`, `5455–5456`, `5459`,
`5461–5462`, `5465`, and `5469` (plus shared EOS rulings `784`, `844`,
`957–961`, `1286`, `2845–2846`, `3826`, `4516–4519`, and `4537–4538`):
- **`Mirrorpool`** (`5433`, `5439`, `5440`, `5441`, `5447`, `5459`, `5469`,
  `784`, `844`, `1286`): copying untargeted/targeted instants & sorceries on the
  stack without casting them, retargeting copies, copying creature copiable
  values only (ignoring counters/tapped/buffs, preserving copy-of-copy, triggering
  ETB).
- **`Contested War Zone`** (`5446`, `5461`, `5465`): `{1}, {T}` buffs all
  attacking creatures including opponents', and `"you"` tracks the current
  controller.
- **`Shambling Vent`** (`5448`): activating twice grants redundant lifelink
  (only gains damage once).
- **`Bonders' Enclave`** (`5452`, `5453`): activation checks creature with
  power 4+ only on activation, not on resolution (removing the 4-power creature
  in response still draws a card!).
- **`Terrain Generator`** (`5455`, `5456`): putting a basic land onto the
  battlefield tapped is optional and does not consume your land play for the turn.
- **`Eldrazi Temple`** (`5462`): `{C}{C}` pays for colorless Eldrazi spells and
  activated abilities of battlefield colorless Eldrazi, NOT colored Eldrazi or
  Eldrazi cards in hand/graveyard.
- **Shared EOS reprint rulings**: `Reflecting Pool` (`957–961` including
  `Power Depot` and `Plaza of Heroes`), `Scavenger Grounds` (`2845–2846`),
  `Lotus Field` (`3826`), `Nesting Grounds` (`4516–4519`), and `Raging Ravine`
  (`4537–4538`).
-/

namespace Mtg.Engine.EosRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eosMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrEos3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesEos3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 5433, 5439, 5440, 5441, 5447, 5459, 5469, 784, 844, 1286 — `Mirrorpool` -/

#guard (eosRuling 5433).comment.contains "token copies exactly what's printed on the original creature and nothing else"
#guard (eosRuling 5439).comment.contains "enters the battlefield as a copy of whatever that creature is copying"
#guard (eosRuling 5440).comment.contains "If the copied spell has an X whose value was determined as it was cast"
#guard (eosRuling 5441).comment.contains "If the copied spell is modal"
#guard (eosRuling 5447).comment.contains "can target (and copy) any instant or sorcery spell, not just one with targets"
#guard (eosRuling 5459).comment.contains "The copy is created on the stack, so it's not cast"
#guard (eosRuling 5469).comment.contains "You can't choose to pay any additional costs for the copy"
#guard (eosRuling 784).comment.contains "Any enters abilities of the copied creature will trigger when the token enters"
#guard (eosRuling 844).comment.contains "The copy will have the same targets as the spell it's copying unless you choose new ones"
#guard (eosRuling 1286).comment.contains "If the copied creature has {X} in its mana cost, X is 0"

#guard
  -- 5447 & 5459: Mirrorpool copies an untargeted instant ("Draw a card.") on the stack without
  -- triggering a cast watcher; Player 0 draws 2 cards total (original + copy) and cast watcher fires once!
  let castWatcher : CardDef := fromOracle [
    "Spell Watcher", "{1}{U}", "Creature — Wizard", "1/1",
    "Whenever you cast an instant or sorcery spell, you gain 1 life."
  ]
  let cantrip : CardDef := fromOracle ["Simple Draw", "{U}", "Instant", "Draw a card."]
  let g0 := addPermanent (addPermanent (addToHand eosMain3 cantrip ⟨0⟩) mirrorpool ⟨0⟩ ⟨0⟩) castWatcher ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (withMana (everyColor g0 ⟨0⟩ 4) ⟨0⟩ .blue 2) mountain ⟨0⟩) forest ⟨0⟩
  -- Add {C} mana for Mirrorpool's {2}{C} cost
  let g0 := g0.addMana ⟨0⟩ .colorless 2
  let mp := namedPermanent g0 "Mirrorpool"
  let dr := handCardNamed g0 ⟨0⟩ "Simple Draw"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast dr.id)) ⟨0⟩ .pay
  let spellId := g1.stack[0]!.objectId
  -- Activate Mirrorpool's spell-copy ability (index 1) targeting Simple Draw on the stack
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate mp.id 1)) ⟨0⟩ (.target (.card spellId))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  let drewTwoCastOnce := handSize g3 ⟨0⟩ == 2 && life g3 ⟨0⟩ == 21
  -- 5433 & 784: Mirrorpool copies a tapped, buffed ETB creature with +1/+1 counters -> token enters
  -- untapped with 0 counters, base P/T, and triggers the copied creature's ETB ability!
  let etbBear : CardDef := fromOracle [
    "Life Bear", "{1}{G}", "Creature — Bear", "2/2",
    "When this creature enters, you gain 3 life."
  ]
  let gC0 := addPermanent (addPermanent eosMain3 mirrorpool ⟨0⟩ ⟨0⟩) etbBear ⟨0⟩ ⟨0⟩
  let gC0 := gC0.addMana ⟨0⟩ .colorless 5
  let lb0 := namedPermanent gC0 "Life Bear"
  let gC0 := gC0.becomeTapped (gC0.addCounters lb0 .plusOnePlusOne 3 |>.object! lb0.id)
  let mpC := namedPermanent gC0 "Mirrorpool"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.activate mpC.id 2)) ⟨0⟩ (.target (.permanent lb0.id))) ⟨0⟩ .pay) 40
  let lbToks := gC1.battlefield.filter (fun o => o.name == "Life Bear" && o.printed.isToken)
  let tokenCleanAndEtbFired :=
    match lbToks[0]? with
    | some tok => !tok.status.tapped && tok.status.plusOnePlusOne == 0 && gC1.power tok == 2 && life gC1 ⟨0⟩ == 23
    | none => false
  drewTwoCastOnce && tokenCleanAndEtbFired

/-! ## 5446, 5461, 5465 — `Contested War Zone` (all attacking creatures; `"you"` follows controller) -/

#guard (eosRuling 5446).comment.contains "last ability to resolve will determine who ends up controlling Contested War Zone"
#guard (eosRuling 5461).comment.contains "affects all attacking creatures, not just those you control"
#guard (eosRuling 5465).comment.contains "always refers to the permanent's current controller"

#guard
  -- 5461: Opponent's attacking Grizzly Bears ALSO gets +1/+0 when Player 1 activates Contested War Zone!
  let g0 := readyCreaturesEos3 (addPermanent (addPermanent eosMain3 grizzlyBears ⟨0⟩ ⟨0⟩) contestedWarZone ⟨1⟩ ⟨1⟩)
  let g1 := skipToPending g0 .declareAttackers 40
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bears.id])
  let g3 := everyColor (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ 3
  let wz := namedPermanent g3 "Contested War Zone"
  let g4 := passBoth (mustApply (mustApply g3 ⟨1⟩ (.activate wz.id 1)) ⟨1⟩ .pay)
  let buffedOppAttacker := g4.power (g4.object! bears.id) == 3 && g4.toughness (g4.object! bears.id) == 2
  buffedOppAttacker

/-! ## 5448 — `Shambling Vent` (redundant lifelink) -/

#guard (eosRuling 5448).comment.contains "Multiple instances of lifelink on the same creature are redundant"

#guard
  -- 5448: Activating Shambling Vent twice still only gains 2 life (not 4) when it deals 2 combat damage!
  let g0 := readyCreaturesEos3 (everyColor (addPermanent eosMain3 shamblingVent ⟨0⟩ ⟨0⟩) ⟨0⟩ 8)
  let sv := namedPermanent g0 "Shambling Vent"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate sv.id 1)) ⟨0⟩ .pay) 40
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate sv.id 1)) ⟨0⟩ .pay) 40
  let g3 := skipToPending g2 .declareAttackers 40
  let g4 := skipTo (mustApply g3 ⟨0⟩ (.declareAttackers #[sv.id])) .postcombatMain 60
  life g4 ⟨0⟩ == 22 && life g4 ⟨1⟩ == 18

/-! ## 5452, 5453 — `Bonders' Enclave` (power 4+ checked only at activation, not resolution) -/

#guard (eosRuling 5452).comment.contains "opponents can't try to change whether you control a creature with power 4 or greater"
#guard (eosRuling 5453).comment.contains "doesn't check again at any point whether you control a creature with power 4 or greater"

#guard
  -- 5452 & 5453: Cannot activate Bonders' Enclave with only a 2/2 Grizzly Bears.
  -- With a 4/1 creature, activating succeeds; if opponent Shocks and kills the 4/1 in response,
  -- Bonders' Enclave's draw ability STILL resolves and draws a card!
  let fourOne : CardDef := fromOracle ["Glass Striker", "{2}{R}", "Creature — Warrior", "4/1"]
  let gNo := everyColor (addPermanent (addPermanent eosMain3 bondersEnclave ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let beNo := namedPermanent gNo "Bonders' Enclave"
  let blockedAtPower2 := isErrEos3 (gNo.apply ⟨0⟩ (.activate beNo.id 1))
  let g0 := everyColor (addPermanent (addPermanent eosMain3 bondersEnclave ⟨0⟩ ⟨0⟩) fourOne ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let g0 := addToLibraryTop (withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 2) mountain ⟨0⟩
  let be := namedPermanent g0 "Bonders' Enclave"
  let striker := namedPermanent g0 "Glass Striker"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate be.id 1)) ⟨0⟩ .pay
  let g2 := mustApply g1 ⟨0⟩ .pass
  -- Opponent casts Shock killing Glass Striker in response!
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.permanent striker.id)) ⟨1⟩ .pay) 40
  let drewAfterRemoval := !onBattlefield g3 "Glass Striker" && handSize g3 ⟨0⟩ == 1
  blockedAtPower2 && drewAfterRemoval

/-! ## 5455, 5456 — `Terrain Generator` (optional; does not count as land play for the turn) -/

#guard (eosRuling 5455).comment.contains "does not count as your one land play for the turn"
#guard (eosRuling 5456).comment.contains "Putting the card onto the battlefield is optional"

#guard
  -- 5455 & 5456: Activate Terrain Generator to put Mountain from hand onto the battlefield tapped,
  -- THEN still play Forest as your normal land drop for the turn! Also verify declining leaves Mountain in hand.
  let g0 := everyColor (addToHand (addToHand (addPermanent eosMain3 terrainGenerator ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩) ⟨0⟩ 4
  let tg := namedPermanent g0 "Terrain Generator"
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate tg.id 1)) ⟨0⟩ .pay)
  -- Choose Mountain to put onto the battlefield tapped (optional object choice)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[mtn.id])) 40
  let putTapped := onBattlefield g2 "Mountain" && (namedPermanent g2 "Mountain").status.tapped
  -- Still have normal land play available -> play Forest!
  let fr := handCardNamed g2 ⟨0⟩ "Forest"
  let g3 := mustApply g2 ⟨0⟩ (.playLand fr.id)
  let playedNormalLandToo := onBattlefield g3 "Forest"
  -- 5456: Declining leaves Mountain in hand!
  let gDecl := Idle.settle (mustApply g1 ⟨0⟩ .decline) 40
  let declinedOk := !onBattlefield gDecl "Mountain" && inHand gDecl ⟨0⟩ "Mountain"
  putTapped && playedNormalLandToo && declinedOk

/-! ## 5462 — `Eldrazi Temple` (colorless Eldrazi spells & battlefield colorless Eldrazi abilities only) -/

#guard (eosRuling 5462).comment.contains "can't be spent to activate abilities of Eldrazi sources that aren't on the battlefield"

#guard
  -- 5462: Eldrazi Temple's second mana ability adds {C}{C} spendable on colorless Eldrazi spells
  -- and activated abilities of battlefield colorless Eldrazi, NOT on colored Eldrazi spells,
  -- non-Eldrazi colorless spells, or Eldrazi cards in hand/graveyard!
  let g0 := addPermanent eosMain3 eldraziTemple ⟨0⟩ ⟨0⟩
  let et := namedPermanent g0 "Eldrazi Temple"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility et.id 1 #[.colorless, .colorless] #[])
  let pool := (g1.player ⟨0⟩).manaPool
  let colorlessEldraziSpell := pool.canPay (ManaCost.ofGeneric 2)
    (ManaSpend.forSpell (types := #[.creature]) (subtypes := #[.eldrazi]) (isColorless := true))
  let coloredEldraziRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forSpell (types := #[.creature]) (subtypes := #[.eldrazi]) (isColorless := false))
  let nonEldraziColorlessRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forSpell (types := #[.artifact]) (isColorless := true))
  let bfEldraziAbility := pool.canPay (ManaCost.ofGeneric 2)
    (ManaSpend.forAbility (sourceTypes := #[.creature]) (sourceSubtypes := #[.eldrazi])
      (sourceOnBattlefield := true) (sourceIsColorless := true))
  let handEldraziAbilityRejected := !pool.canPay (ManaCost.ofGeneric 1)
    (ManaSpend.forAbility (sourceTypes := #[.creature]) (sourceSubtypes := #[.eldrazi])
      (sourceOnBattlefield := false) (sourceIsColorless := true))
  colorlessEldraziSpell && coloredEldraziRejected && nonEldraziColorlessRejected &&
    bfEldraziAbility && handEldraziAbilityRejected

/-! ## Shared EOS reprint rulings — `Reflecting Pool` (`957–961`), `Scavenger Grounds` (`2845–2846`), `Lotus Field` (`3826`), `Nesting Grounds` (`4516–4519`), `Raging Ravine` (`4537–4538`) -/

#guard (eosRuling 957).comment.contains "checks the effects of all mana-producing abilities of lands you control"
#guard (eosRuling 958).comment.contains "Multiple Reflecting Pools won’t help each other produce mana"
#guard (eosRuling 959).comment.contains "Any change to a land’s type or abilities gained by a land"
#guard (eosRuling 960).comment.contains "The types of mana are white, blue, black, red, green, and colorless"
#guard (eosRuling 961).comment.contains "doesn’t care about any restrictions or riders your lands put on the mana they produce, such as those of Plaza of Heroes or Power Depot"
#guard (eosRuling 2845).comment.contains "The sacrificed Desert will be in your graveyard to be exiled"
#guard (eosRuling 2846).comment.contains "you can sacrifice that Desert to pay the cost for its own ability"
#guard (eosRuling 3826).comment.contains "fewer than two other lands, you must sacrifice each land you control, including Lotus Field"
#guard (eosRuling 4516).comment.contains "If either permanent becomes an illegal target, no counter is removed or put"
#guard (eosRuling 4517).comment.contains "The two target permanents don't have to share a type"
#guard (eosRuling 4518).comment.contains "counter is removed from the first permanent and put on the second"
#guard (eosRuling 4519).comment.contains "choose which kind of counter to move as that ability resolves"
#guard (eosRuling 4537).comment.contains "Any +1/+1 counters put on Raging Ravine remain on it even after it stops being a creature"
#guard (eosRuling 4538).comment.contains "activated multiple times in a turn, it will get that many instances"

#guard
  -- 961: Reflecting Pool alongside Power Depot produces ANY color of UNRESTRICTED mana (spendable on non-artifact spells)!
  let g0 := addPermanent (addPermanent eosMain3 reflectingPool ⟨0⟩ ⟨0⟩) powerDepot ⟨0⟩ ⟨0⟩
  let rp := namedPermanent g0 "Reflecting Pool"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana rp.id (.colored .green))
  let pool := (g1.player ⟨0⟩).manaPool
  pool.canPay (ManaCost.ofColor .green) (ManaSpend.forSpell (types := #[.creature]))

end Mtg.Engine.EosRulingTests.Part3
