import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OmenpathsBonusSheet
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Catalog.StarTrekStardates

/-! ## Consolidated from `TdmOracleTests.lean` -/

section
-- Merged from TdmOracleTests.lean
/-!
# Tarkir: Dragonstorm (TDM) Oracle rulings table invariants

Every official Gatherer judge ruling for *Tarkir: Dragonstorm* (TDM) is
recorded in `uniqueOracleRulings`. Full TDM catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TDM rulings and mechanics live in
`Mtg.Engine.TdmOracleTests2`, `Mtg.Engine.TdmOracleTests3`,
`Mtg.Engine.TdmOracleTests4`, and `Mtg.Engine.Tests.TarkirDragonstorm`.
-/

namespace Mtg.Engine.TdmRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13704
#guard uniqueTdmOracleRulingCount == 215
#guard uniqueTdmOracleRulings.all (fun r => (tdmRuling r.id).id == r.id)
#guard uniqueTdmOracleRulings.all (fun r => r.sets.any (· == "tdm"))
#guard (uniqueTdmOracleRulings.filter (fun r => r.id ≥ 6193)).size == 165

end Mtg.Engine.TdmRulingTests.Part1

-- Merged from TdmOracleTests2.lean
/-
# Engine behavior for Tarkir: Dragonstorm (TDM) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for core TDM keyword mechanics:
- **Omen (`CR 721`)** (`Bloomvine Regent // Claim Territory`,
  `Dirgur Island Dragon // Skimming Strike`, `Disruptive Stormbrood // Petty Revenge`,
  `Twinmaw Stormbrood // Charring Bite`, `Thundermane Dragon`, `Kishla Trawlers`,
  `Flamehold Grappler`, rulings `6193–6202`, `6279`):
  creature-only characteristics off stack, choosing normal vs. Omen cast,
  shuffling into owner's library on resolution, fizzling / countering to
  graveyard without shuffling, copy moving into owner's library and shuffling
  during resolution before ceasing to exist via CR 704.5e state-based actions,
  casting Omen without paying mana cost, choosing Omen card
  names, and library-top creature permission excluding Omen casts.
- **Mobilize (`CR 702.181`)** (`Voice of Victory`, `Avenger of the Fallen`,
  `Zurgo, Thunder's Decree`, `Elspeth, Storm Slayer`, `Dalkovan Encampment`,
  rulings `6203`, `6205`, `6220`, `6237`, `6255`, `6317`, `6324`):
  tapped-and-attacking Warrior tokens without re-triggering attack triggers,
  end-step sacrifice, per-token attack target choice with planeswalkers,
  `Avenger of the Fallen` dynamic X (including X = 0), `Elspeth` doubling
  attacking tokens, and `Zurgo` one-shot prevention.
- **Harmonize (`CR 702.180`)** (`Channeled Dragonfire`, `Nature's Rhythm`,
  `Songcrafter Mage`, rulings `6206–6212`):
  graveyard casting with optional creature tap reducing only generic mana
  (including summoning-sick creatures and `{X}` costs), preserving printed
  mana value on the stack, exiling on resolution or counter, casting milled
  cards, sorcery timing enforcement, `Songcrafter Mage` granting harmonize,
  and CR 734.1 reversal untapping the harmonized creature.
-/

namespace Mtg.Engine.TdmRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def tdmMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTdm2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesTdm2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def inHand2 (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard2 (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile2 (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def everyColor2 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPending2 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending2 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending2 (applyIdle g) pred n

/-- Ruling 6201 example card (`Thundermane Dragon` static text): allows casting power 4+ creature spells from top of library. -/
private def topCreature4Grant : CardDef :=
  fromOracle [
    "Top Creature Grant",
    "{2}{R}",
    "Enchantment",
    "You may cast creature spells with power 4 or greater from the top of your library."
  ]

/-! ## Omen (`CR 721`): `6193–6202`, `6279` -/

#guard
  -- 6193, 6194, 6196, 6200, 6202:
  -- Dirgur Island Dragon // Skimming Strike:
  -- In hand/graveyard it is a creature card with MV 6 (not an instant); casting normally puts
  -- Dirgur Island Dragon onto the battlefield; casting as Omen ({1}{U}, MV 2) taps target creature,
  -- draws a card, and shuffles the card into its owner's library instead of graveyard!
  -- Also `isNonlandCardName` accepts the Omen name "Skimming Strike" (6200).
  let g0 := addPermanent (addToHand tdmMain2 dirgurIslandDragon ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let card := handCardNamed g0 ⟨0⟩ "Dirgur Island Dragon"
  let handIsCreatureMv6 := g0.isCreature card && !g0.isInstant card && g0.objectManaValue card == 6
  let omenNameValid := g0.isNonlandCardName "Skimming Strike"
  -- Normal cast: enters battlefield as 4/4 Dragon
  let gNorm := Idle.settle (mustApply (mustApply (withBlueMana g0 ⟨0⟩ 6) ⟨0⟩ (.cast card.id)) ⟨0⟩ .pay) 40
  let normEntered := onBattlefield gNorm "Dirgur Island Dragon"
  -- Omen cast: {1}{U} taps Grizzly Bears, draws Plains, shuffles Dirgur Island Dragon into library!
  let bears := namedPermanent g0 "Grizzly Bears"
  let gOmenCast := mustApply (mustApply (mustApply (withBlueMana g0 ⟨0⟩ 2) ⟨0⟩ (.castOmen card.id))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay
  let stackIsOmenMv2 :=
    match gOmenCast.stack.back? with
    | some se =>
      let so := gOmenCast.object! se.objectId
      so.isOmenSpell && gOmenCast.name so == "Skimming Strike" &&
        gOmenCast.objectManaValue so == 2 && gOmenCast.hasSubtype so .omen
    | none => false
  let gOmenRes := Idle.settle gOmenCast 60
  let bearsTapped := (namedPermanent gOmenRes "Grizzly Bears").status.tapped
  let drewPlains := inHand2 gOmenRes ⟨0⟩ "Plains"
  let shuffledInLib :=
    !inGraveyard2 gOmenRes ⟨0⟩ "Dirgur Island Dragon" &&
    !onBattlefield gOmenRes "Dirgur Island Dragon" &&
    (gOmenRes.player ⟨0⟩).library.any fun id => (gOmenRes.object! id).printed.name == "Dirgur Island Dragon"
  handIsCreatureMv6 && omenNameValid && normEntered && stackIsOmenMv2 &&
    bearsTapped && drewPlains && shuffledInLib

#guard
  -- 6197 & 6279: Disruptive Stormbrood // Petty Revenge ({1}{B}, destroy target creature with power <= 3):
  -- If target creature is pumped to power > 3 (Giant Growth) in response, Petty Revenge fizzles
  -- and goes to its owner's graveyard (NOT shuffled into library!).
  let g0 := addPermanent (addToHand tdmMain2 disruptiveStormbrood ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand g0 giantGrowth ⟨1⟩) ⟨1⟩ 2
  let g0 := withBlackMana g0 ⟨0⟩ 2
  let card := handCardNamed g0 ⟨0⟩ "Disruptive Stormbrood"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.castOmen card.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay
  let gPass := mustApply gCast ⟨0⟩ .pass
  let gg := handCardNamed gPass ⟨1⟩ "Giant Growth"
  let gResp := mustApply (mustApply (mustApply gPass ⟨1⟩ (.cast gg.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay
  let gRes := Idle.settle gResp 60
  onBattlefield gRes "Grizzly Bears" &&
    inGraveyard2 gRes ⟨0⟩ "Disruptive Stormbrood" &&
    !(gRes.player ⟨0⟩).library.any fun id => (gRes.object! id).printed.name == "Disruptive Stormbrood"

#guard
  -- 6199: Countering an Omen spell puts it into its owner's graveyard (not shuffled into library).
  let g0 := addPermanent (addToHand tdmMain2 dirgurIslandDragon ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (withBlueMana (addToHand g0 counterspell ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 2
  let card := handCardNamed g0 ⟨0⟩ "Dirgur Island Dragon"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.castOmen card.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay
  let omenStackId := (gCast.stack.back?.map (·.objectId)).getD ⟨0⟩
  let gPass := mustApply gCast ⟨0⟩ .pass
  let cs := handCardNamed gPass ⟨1⟩ "Counterspell"
  let gCnt := mustApply (mustApply (mustApply gPass ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card omenStackId))) ⟨1⟩ .pay
  let gRes := Idle.settle gCnt 60
  inGraveyard2 gRes ⟨0⟩ "Dirgur Island Dragon" &&
    !(namedPermanent gRes "Grizzly Bears").status.tapped

#guard
  -- 6195: Casting an Omen spell without paying its mana cost (playPermission `withoutManaCost := true`)
  -- works and shuffles the card into its owner's library on resolution!
  let (g0, cardObj) := tdmMain2.allocObject bloomvineRegent ⟨0⟩ .exile none
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) forest ⟨0⟩
  let g0 := g0.createEffect (.playPermission cardObj.id { player := ⟨0⟩, whileExiled := true, withoutManaCost := true })
  let gCast := mustApply g0 ⟨0⟩ (.castOmen cardObj.id)
  let gRes := Idle.settle gCast 80
  !inExile2 gRes "Bloomvine Regent" &&
    (gRes.player ⟨0⟩).library.any fun id => (gRes.object! id).printed.name == "Bloomvine Regent"

#guard
  -- 6198 (CR 721.3c–d / 704.5e): Copying an Omen spell on the stack (via `Flamehold Grappler` trigger):
  -- The copy resolves as an Omen, moving from stack into owner's library and shuffling during
  -- resolution, and then ceases to exist during the subsequent CR 704.5e state-based action sweep
  -- before the original Omen resolves and shuffles into owner's library!
  let g0 := addPermanent (addToHand (addToHand tdmMain2 flameholdGrappler ⟨0⟩) dirgurIslandDragon ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) mountain ⟨0⟩) island ⟨0⟩
  let g0 := everyColor2 g0 ⟨0⟩ 6
  let fg := handCardNamed g0 ⟨0⟩ "Flamehold Grappler"
  let gFg := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast fg.id)) ⟨0⟩ .pay) 40
  let card := handCardNamed gFg ⟨0⟩ "Dirgur Island Dragon"
  let bears := namedPermanent gFg "Grizzly Bears"
  let gOmen := mustApply (mustApply (mustApply gFg ⟨0⟩ (.castOmen card.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay
  let gRes := Idle.settle gOmen 80
  let evs := gRes.events
  -- Find the copy's move from stack into P0's library (CR 721.3d), the shuffle during
  -- resolution, and the subsequent CR 704.5e SBA ceaseToExist event for that exact copy id.
  let copyMove? := evs.findIdx? fun e =>
    match e with
    | .rules _ (.zone (.moved before after .stack (.library p) .resolve ..)) (.gameRule .omenSpellResolved) _ =>
      p == ⟨0⟩ && before.isCopy && after.isCopy
    | _ => false
  let copyLibId? : Option ObjectId :=
    copyMove?.bind fun idx =>
      match evs[idx]? with
      | some (.rules _ (.zone (.moved _ after ..)) _ _) => after.id
      | _ => none
  let copyShuffle? :=
    copyMove?.bind fun mIdx =>
      (List.range (evs.size - (mIdx + 1))).findSome? fun d =>
        let i := mIdx + 1 + d
        match evs[i]? with
        | some (.rules _ (.player (.shuffled p _)) _ _) => if p == ⟨0⟩ then some i else none
        | _ => none
  let copyCeased? :=
    copyLibId?.bind fun cid =>
      evs.findIdx? fun e =>
        match e with
        | .rules _ (.zone (.ceasedToExist eo)) (.stateBased .copyOutsideStackOrBf) _ =>
          eo.id == some cid && eo.isCopy && eo.zone == .library ⟨0⟩
        | _ => false
  let orderingOk :=
    match copyMove?, copyShuffle?, copyCeased? with
    | some mIdx, some sIdx, some cIdx => mIdx < sIdx && sIdx < cIdx
    | _, _, _ => false
  let noCopyRemains :=
    !(gRes.objects.any (·.isCopy)) &&
    !((gRes.player ⟨0⟩).library.any fun id => (gRes.object! id).isCopy)
  -- Drew 2 cards (1 from copy, 1 from original), copy moved/shuffled/ceased via 704.5e,
  -- and original Dirgur Island Dragon shuffled into library
  orderingOk && noCopyRemains &&
    (gRes.player ⟨0⟩).hand.size == 2 &&
    !inGraveyard2 gRes ⟨0⟩ "Dirgur Island Dragon" &&
    (gRes.player ⟨0⟩).library.any fun id => (gRes.object! id).printed.name == "Dirgur Island Dragon"

#guard
  -- 6193 & 6201: "You may cast creature spells with power 4 or greater from the top of your library":
  -- `Twinmaw Stormbrood` (5/4 Dragon // Charring Bite sorcery Omen) CAN be cast normally from library top,
  -- CANNOT be cast as Omen (`Charring Bite` is a sorcery, not a creature with power 4+!).
  let g0 := addToLibraryTop (addPermanent tdmMain2 topCreature4Grant ⟨0⟩ ⟨0⟩) twinmawStormbrood ⟨0⟩
  let g0 := withWhiteMana (withRedMana g0 ⟨0⟩ 3) ⟨0⟩ 6
  let topId := (g0.player ⟨0⟩).library.back?.getD ⟨0⟩
  let topObj := g0.object! topId
  let canNorm := g0.canCastFrontFace ⟨0⟩ topObj
  let cantOmen := !g0.canCastOmen ⟨0⟩ topObj && isErrTdm2 (g0.apply ⟨0⟩ (.castOmen topId))
  canNorm && cantOmen

/-! ## Mobilize (`CR 702.181`): `6203`, `6205`, `6220`, `6237`, `6255`, `6317`, `6324` -/

#guard
  -- 6203 & 6205: Voice of Victory (Mobilize 2) attacking while opponent controls a planeswalker
  -- prompts controller for each Warrior token's attack target (player vs planeswalker), creates 2
  -- tapped & attacking 1/1 red Warrior tokens, and sacrifices them at the beginning of the next end step!
  let g0 := readyCreaturesTdm2 (addPermanent (addPermanent tdmMain2 voiceOfVictory ⟨0⟩ ⟨0⟩) elspethStormSlayer ⟨1⟩ ⟨1⟩)
  let g0 := g0.addCounters (namedPermanent g0 "Elspeth, Storm Slayer") .loyalty 5
  let gAtk := skipToPending g0 .declareAttackers 40
  let vov := namedPermanent gAtk "Voice of Victory"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[vov.id] none #[] #[] #[])
  -- Resolve the Mobilize 2 trigger (passes priority until trigger resolves and prompts entering attack target)
  let gPrompt := skipUntilPending2 gDecl (fun | .resolutionChoice _ (.chooseEnteringAttackTarget ..) => true | _ => false) 30
  let promptedForTargets :=
    match gPrompt.pending with
    | .resolutionChoice p (.chooseEnteringAttackTarget items _ _) => p == ⟨0⟩ && items.size == 2
    | _ => false
  -- Send first Warrior at opponent (mode 0) and second Warrior at Elspeth (mode 1)!
  let gC1 := mustApply gPrompt ⟨0⟩ (.chooseMode 0)
  let gC2 := mustApply gC1 ⟨0⟩ (.chooseMode 1)
  let warriors := (gC2.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gC2.hasSubtype o .warrior
  let twoAttacking :=
    warriors.size == 2 &&
      warriors.all (fun w => w.status.tapped && w.status.attacking) &&
      warriors.any (fun w => w.status.attackingTarget == some (.player ⟨1⟩)) &&
      warriors.any (fun w => match w.status.attackingTarget with | some (.planeswalker _) => true | _ => false)
  -- Advance to end step: delayed trigger sacrifices surviving Warrior tokens
  let gEnd := skipTo (Idle.settle gC2 60) .upkeep 120
  let warriorsGone := ((gEnd.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gEnd.hasSubtype o .warrior).isEmpty
  promptedForTargets && twoAttacking && warriorsGone

#guard
  -- 6237: Elspeth, Storm Slayer doubles Mobilize 2 into 4 tapped & attacking 1/1 red Warrior tokens!
  let g0 := readyCreaturesTdm2 (addPermanent (addPermanent tdmMain2 voiceOfVictory ⟨0⟩ ⟨0⟩) elspethStormSlayer ⟨0⟩ ⟨0⟩)
  let g0 := g0.addCounters (namedPermanent g0 "Elspeth, Storm Slayer") .loyalty 5
  let gAtk := skipToPending g0 .declareAttackers 40
  let vov := namedPermanent gAtk "Voice of Victory"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[vov.id] none #[] #[] #[])
  let gRes := Idle.settle gDecl 40
  let warriors := (gRes.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gRes.hasSubtype o .warrior
  warriors.size == 4 && warriors.all (fun w => w.status.tapped && w.status.attacking)

#guard
  -- 6255 & 6317: Zurgo, Thunder's Decree (Mobilize 2 + "During your end step, Warrior tokens you control
  -- can't be sacrificed"): Warrior tokens survive the end step AND survive the NEXT turn's end step
  -- even after Zurgo is no longer on the battlefield (delayed sacrifice trigger is one-shot)!
  let g0 := readyCreaturesTdm2 (addPermanent tdmMain2 zurgoThundersDecree ⟨0⟩ ⟨0⟩)
  let gAtk := skipToPending g0 .declareAttackers 40
  let zurgo := namedPermanent gAtk "Zurgo, Thunder's Decree"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[zurgo.id] none #[] #[] #[])
  let gCombat := Idle.settle gDecl 40
  let twoInCombat := ((gCombat.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gCombat.hasSubtype o .warrior).size == 2
  let gNextUpkeep := skipTo gCombat .upkeep 120
  let twoSurvivedEndStep := ((gNextUpkeep.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gNextUpkeep.hasSubtype o .warrior).size == 2
  twoInCombat && twoSurvivedEndStep

#guard
  -- 6324: Avenger of the Fallen (Mobilize X, where X is creature cards in graveyard):
  -- With 0 creature cards creates 0 tokens; with 3 creature cards creates 3 tapped & attacking Warriors!
  let gZero := readyCreaturesTdm2 (addPermanent tdmMain2 avengerOfTheFallen ⟨0⟩ ⟨0⟩)
  let gZeroAtk := skipToPending gZero .declareAttackers 40
  let gZeroRes := Idle.settle (mustApply gZeroAtk ⟨0⟩ (.declareAttackers #[(namedPermanent gZeroAtk "Avenger of the Fallen").id] none #[] #[] #[])) 40
  let zeroOk := ((gZeroRes.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gZeroRes.hasSubtype o .warrior).isEmpty
  let gThree := addToGraveyard (addToGraveyard (addToGraveyard gZero grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) llanowarElves ⟨0⟩
  let gThreeAtk := skipToPending gThree .declareAttackers 40
  let gThreeRes := Idle.settle (mustApply gThreeAtk ⟨0⟩ (.declareAttackers #[(namedPermanent gThreeAtk "Avenger of the Fallen").id] none #[] #[] #[])) 40
  let threeOk := ((gThreeRes.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gThreeRes.hasSubtype o .warrior).size == 3
  zeroOk && threeOk

/-! ## Harmonize (`CR 702.180`): `6206–6212` -/

#guard
  -- 6206, 6207, 6209, 6210, 6211:
  -- Channeled Dragonfire ({R} Sorcery, 2 damage to any target, Harmonize {5}{R}{R}):
  -- Placed directly in graveyard (6211), tap a summoning-sick 6/4 Craw Wurm to reduce {5}{R}{R} -> {R}{R}
  -- (colored {R}{R} NOT reduced even by tapping power 6: still costs {R}{R}!).
  -- Stack MV remains 1 (6210). On resolution it is exiled (6207).
  -- Also CR 734.1 reversal untaps the tapped creature if remaining colored {R}{R} isn't paid!
  let g0 := addPermanent (addToGraveyard tdmMain2 channeledDragonfire ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩
  let cd := namedGraveyardCard g0 ⟨0⟩ "Channeled Dragonfire"
  let wurm := namedPermanent g0 "Craw Wurm" -- 6/4 summoning-sick creature!
  -- Cast harmonize, target opponent, tap Craw Wurm -> cost {5}{R}{R} reduces to {R}{R} (NOT {0}!)
  let gProp0 := mustApply (mustApply g0 ⟨0⟩ (.cast cd.id)) ⟨0⟩ (.target (.player ⟨1⟩))
  let gTapped := mustApply gProp0 ⟨0⟩ (.choosePermanents #[wurm.id])
  let costIsRR :=
    match gTapped.proposedSpell with
    | some pr => pr.cost == (ManaCost.ofColor .red).addCost (ManaCost.ofColor .red)
    | none => false
  -- Paying with 0 mana reverses CR 734.1 and untaps Craw Wurm!
  let revUntapped :=
    match gTapped.apply ⟨0⟩ .pay with
    | .ok gRev => inGraveyard2 gRev ⟨0⟩ "Channeled Dragonfire" && !(namedPermanent gRev "Craw Wurm").status.tapped
    | .error _ => false
  -- Paying {R}{R} succeeds, keeps MV == 1 on stack, deals 2 damage, and exiles Channeled Dragonfire!
  let gPaid := mustApply (withRedMana gTapped ⟨0⟩ 2) ⟨0⟩ .pay
  let mvStill1 :=
    match gPaid.stack.back? with
    | some se => gPaid.objectManaValue (gPaid.object! se.objectId) == 1
    | none => false
  let gRes := Idle.settle gPaid 40
  let dealt2 := (gRes.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 2
  let exiled := inExile2 gRes "Channeled Dragonfire" && !inGraveyard2 gRes ⟨0⟩ "Channeled Dragonfire"
  costIsRR && revUntapped && mvStill1 && dealt2 && exiled

#guard
  -- 6207: Countering a spell cast with Harmonize STILL exiles it (instead of putting it into graveyard)!
  let g0 := withBlueMana (withRedMana (addToHand (addToGraveyard tdmMain2 channeledDragonfire ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 7) ⟨1⟩ 2
  let cd := namedGraveyardCard g0 ⟨0⟩ "Channeled Dragonfire"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cd.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let cdStackId := (gCast.stack.back?.map (·.objectId)).getD ⟨0⟩
  let gPass := mustApply gCast ⟨0⟩ .pass
  let cs := handCardNamed gPass ⟨1⟩ "Counterspell"
  let gCnt := mustApply (mustApply (mustApply gPass ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card cdStackId))) ⟨1⟩ .pay
  let gRes := Idle.settle gCnt 60
  inExile2 gRes "Channeled Dragonfire" && !inGraveyard2 gRes ⟨0⟩ "Channeled Dragonfire"

#guard
  -- 6212: Sorcery with Harmonize CANNOT be cast on opponent's turn!
  let gOppTurn := skipTo (addToGraveyard tdmMain2 channeledDragonfire ⟨0⟩) .precombatMain 100
  let gOppTurn := if gOppTurn.activePlayer == ⟨0⟩ then skipTo (skipTo gOppTurn .end 20) .precombatMain 40 else gOppTurn
  let gOppTurn := withRedMana gOppTurn ⟨0⟩ 6
  let gOppPrio := mustApply gOppTurn ⟨1⟩ .pass
  let cd := namedGraveyardCard gOppPrio ⟨0⟩ "Channeled Dragonfire"
  gOppPrio.activePlayer == ⟨1⟩ && isErrTdm2 (gOppPrio.apply ⟨0⟩ (.cast cd.id))

#guard
  -- 6206: Nature's Rhythm (Harmonize {X}{G}{G}{G}{G}) with X = 4 and tapping 3/3 Hill Giant reduces
  -- {4}{G}{G}{G}{G} -> {1}{G}{G}{G}{G}, letting us tutor a 4-MV creature onto the battlefield!
  let g0 := addToLibraryTop (addPermanent (addToGraveyard tdmMain2 naturesRhythm ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨0⟩
  let nr := namedGraveyardCard g0 ⟨0⟩ "Nature's Rhythm"
  let hg := namedPermanent g0 "Hill Giant"
  let gX := mustApply (mustApply (withGreenMana g0 ⟨0⟩ 5) ⟨0⟩ (.cast nr.id)) ⟨0⟩ (.chooseX 4)
  let gTap := mustApply gX ⟨0⟩ (.choosePermanents #[hg.id])
  let gPaid := mustApply gTap ⟨0⟩ .pay
  let gSearch := skipUntilPending2 gPaid (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let rbId := ((gSearch.player ⟨0⟩).library.find? fun id => (gSearch.object! id).printed.name == "Rumbling Baloth").getD ⟨0⟩
  let gRes := Idle.settle (mustApply gSearch ⟨0⟩ (.choosePermanents #[rbId])) 80
  onBattlefield gRes "Rumbling Baloth" && inExile2 gRes "Nature's Rhythm"

#guard
  -- 6206: Songcrafter Mage enters and grants target instant/sorcery in graveyard Harmonize until EOT
  -- equal to its mana cost (`Lightning Bolt` -> Harmonize {R} -> cast from GY and exiled!).
  let g0 := addToHand (addToGraveyard tdmMain2 lightningBolt ⟨0⟩) songcrafterMage ⟨0⟩
  let g0 := everyColor2 g0 ⟨0⟩ 6
  let sm := handCardNamed g0 ⟨0⟩ "Songcrafter Mage"
  let lb := namedGraveyardCard g0 ⟨0⟩ "Lightning Bolt"
  let gSm := mustApply (mustApply g0 ⟨0⟩ (.cast sm.id)) ⟨0⟩ .pay
  let gTrigger := skipUntilPending2 gSm (fun | .chooseTargets _ => true | _ => false) 10
  let gTgt := mustApply gTrigger ⟨0⟩ (.target (.card lb.id))
  let gAfter := Idle.settle gTgt 40
  let lbAfter := namedGraveyardCard gAfter ⟨0⟩ "Lightning Bolt"
  let gTargetLb := mustApply (mustApply gAfter ⟨0⟩ (.cast lbAfter.id)) ⟨0⟩ (.target (.player ⟨1⟩))
  -- Songcrafter Mage is untapped on battlefield -> decline optional harmonize tap, then pay {R}
  let gDeclTap := mustApply gTargetLb ⟨0⟩ .decline
  let gCastLb := mustApply gDeclTap ⟨0⟩ .pay
  let gRes := Idle.settle gCastLb 60
  (gRes.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 3 && inExile2 gRes "Lightning Bolt"

end Mtg.Engine.TdmRulingTests.Part2

-- Merged from TdmOracleTests3.lean
/-
# Engine behavior for Tarkir: Dragonstorm (TDM) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for TDM clan mechanics:
- **Endure (`CR 701.63`)** (`Fortress Kin-Guard`, `Anafenza, Unyielding Lineage`,
  `Warden of the Grove`, `Krumar Initiate`, rulings `6213–6215`, `6245`, `6329`):
  choosing +1/+1 counters vs. N/N white Spirit token at resolution, automatic
  Spirit token fallback when the enduring permanent leaves the battlefield or
  can't receive counters, `endure 0` doing nothing (CR 701.63b), `Warden of the
  Grove` LKI counter count, and `Krumar Initiate` variable `{X}` endure.
- **Flurry** (`Cori-Steel Cutter`, `Cori Mountain Stalwart`, `Highspire Bell-Ringer`,
  `Effortless Master`, `Taigam, Master Opportunist`, rulings `404`, `413`, `1387`,
  `1402`, `2633`, `2634`, `6216`, `6236`, `6240–6242`, `6284`, `6305`,
  `6310–6311`, `6313`, `6315`):
  counting spells cast before a flurry permanent entered, `Highspire Bell-Ringer`
  not reducing its own cost, `Cori-Steel Cutter` creating 1/1 Monk and attaching,
  and `Taigam, Master Opportunist` copying the second spell (same targets, not cast)
  while exiling the original with 4 time counters and suspend.
- **Behold & Flash-Behold** (`Molten Exhale`, `Caustic Exhale`, `Dispelling Exhale`,
  rulings `117`, `146`, `4218`, `6217`):
  `Molten Exhale` sorcery-speed cast without Dragon vs. instant-speed cast
  requiring beholding a Dragon (blocked without Dragon, succeeds with Dragon
  on battlefield or in hand), and `Caustic Exhale` Dragon cost reduction.
- **Renew** (`Adorned Crocodile`, `Alchemist's Assistant`, `Naga Fleshcrafter`,
  rulings `6204`, `6225`, `6232`, `6269`, `6270`, `6332`).
-/

namespace Mtg.Engine.TdmRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def tdmMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTdm3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inExile3 (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def everyColor3 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPending3 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending3 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending3 (applyIdle g) pred n

/-- Minimal enchantment with "Creatures can't have counters put on them." -/
private def noCountersEnchantment : CardDef :=
  fromOracle [
    "No Counters Field",
    "{2}{W}",
    "Enchantment",
    "Creatures can't have counters put on them."
  ]

/-! ## Endure (`CR 701.63`): `6213–6215`, `6245`, `6329` -/

#guard
  -- 6215: Fortress Kin-Guard (1/2, ETB endure 1):
  -- Mode 0 puts a +1/+1 counter on it (2/3, no Spirit); Mode 1 creates a 1/1 white Spirit token (1/2 + 1/1 Spirit).
  let g0 := withWhiteMana (addToHand tdmMain3 fortressKinGuard ⟨0⟩) ⟨0⟩ 3
  let fkg := handCardNamed g0 ⟨0⟩ "Fortress Kin-Guard"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast fkg.id)) ⟨0⟩ .pay
  let gChoice := skipUntilPending3 gCast (fun | .resolutionChoice _ (.chooseOption (.endure ..)) => true | _ => false) 30
  let gCounters := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 0)) 20
  let countersOk :=
    (namedPermanent gCounters "Fortress Kin-Guard").status.counterCount .plusOnePlusOne == 1 &&
    ((gCounters.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gCounters.hasSubtype o .spirit).isEmpty
  let gSpirit := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 1)) 20
  let spirits := (gSpirit.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gSpirit.hasSubtype o .spirit
  let spiritOk :=
    (namedPermanent gSpirit "Fortress Kin-Guard").status.counterCount .plusOnePlusOne == 0 &&
    spirits.size == 1 &&
    spirits.all fun s => gSpirit.power s == 1 && gSpirit.toughness s == 1 && (gSpirit.colors s).contains .white
  countersOk && spiritOk

#guard
  -- 6214: If Fortress Kin-Guard is killed with Shock BEFORE its ETB endure 1 resolves, OR if counters
  -- can't be put on creatures (Solemnity-style rule), controller automatically creates the 1/1 white Spirit!
  let g0 := withRedMana (withWhiteMana (addToHand (addToHand tdmMain3 fortressKinGuard ⟨0⟩) shock ⟨1⟩) ⟨0⟩ 3) ⟨1⟩ 2
  let fkg := handCardNamed g0 ⟨0⟩ "Fortress Kin-Guard"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast fkg.id)) ⟨0⟩ .pay
  -- Pass priority twice so Fortress Kin-Guard resolves and puts its ETB endure trigger on stack
  let gEnter := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Stop while endure trigger is on stack, pass priority to P1, Shock Fortress Kin-Guard (1/2)
  let gP1 := mustApply gEnter ⟨0⟩ .pass
  let sh := handCardNamed gP1 ⟨1⟩ "Shock"
  let fkgBf := namedPermanent gP1 "Fortress Kin-Guard"
  let gShocked := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent fkgBf.id))) ⟨1⟩ .pay
  let gRes := Idle.settle gShocked 60
  let deadFallbackOk :=
    !onBattlefield gRes "Fortress Kin-Guard" &&
    ((gRes.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gRes.hasSubtype o .spirit).size == 1
  -- Solemnity-style counter prevention fallback (no prompt; creates Spirit token directly!)
  let gNoCtr := addPermanent (withWhiteMana (addToHand tdmMain3 fortressKinGuard ⟨0⟩) ⟨0⟩ 3) noCountersEnchantment ⟨1⟩ ⟨1⟩
  let fkg2 := handCardNamed gNoCtr ⟨0⟩ "Fortress Kin-Guard"
  let gNoCtrRes := Idle.settle (mustApply (mustApply gNoCtr ⟨0⟩ (.cast fkg2.id)) ⟨0⟩ .pay) 40
  let cantPutFallbackOk :=
    (namedPermanent gNoCtrRes "Fortress Kin-Guard").status.counterCount .plusOnePlusOne == 0 &&
    ((gNoCtrRes.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && gNoCtrRes.hasSubtype o .spirit).size == 1
  deadFallbackOk && cantPutFallbackOk

#guard
  -- 6329: Warden of the Grove (2/2, whenever another nontoken creature enters, it endures X where X is counters on Warden):
  -- Put 3 +1/+1 counters on Warden, cast Grizzly Bears, kill Warden with Lightning Bolt + Shock BEFORE
  -- Warden's trigger resolves -> Grizzly Bears still endures 3 using Warden's LKI counter count (3)!
  let g0 := addPermanent tdmMain3 wardenOfTheGrove ⟨0⟩ ⟨0⟩
  let wId := (namedPermanent g0 "Warden of the Grove").id
  let g0 := g0.addCounters (g0.object! wId) .plusOnePlusOne 3
  let g0 := withGreenMana (addToHand g0 grizzlyBears ⟨0⟩) ⟨0⟩ 3
  let gb := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay
  -- Let Grizzly Bears resolve so Warden's trigger is on stack
  let gTrig := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Remove Warden from battlefield before trigger resolves (move to graveyard)
  let (gDeadWarden, _) := gTrig.move wId (.graveyard ⟨0⟩) none (verb := some .destroy)
  let gEndurePrompt := skipUntilPending3 gDeadWarden (fun | .resolutionChoice _ (.chooseOption (.endure ..)) => true | _ => false) 20
  let gChosen := Idle.settle (mustApply gEndurePrompt ⟨0⟩ (.chooseMode 0)) 20
  !onBattlefield gChosen "Warden of the Grove" &&
    (namedPermanent gChosen "Grizzly Bears").status.counterCount .plusOnePlusOne == 3

private def hasSpiritCreatedEvent3 (g : Game) : Bool :=
  g.events.any fun e =>
    match e with
    | .rules _ (.zone (.created eo _)) _ _ => eo.token && eo.subtypes.contains .spirit
    | _ => false

#guard
  -- CR 701.63b: If a permanent is instructed to endure 0, nothing happens — no endure choice
  -- prompt, no +1/+1 counters, and no 0/0 Spirit token created (even if counters can't be put
  -- on the permanent or the permanent left the battlefield before resolution!).
  -- 1. Warden of the Grove with 0 counters on battlefield when Grizzly Bears enters:
  let g0 := withGreenMana (addToHand (addPermanent tdmMain3 wardenOfTheGrove ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 3
  let gb := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay
  -- Pass priority twice so Grizzly Bears resolves and puts Warden's endure-0 trigger on stack:
  let gTrig := mustApply (mustApply gCast ⟨0⟩ .pass) ⟨1⟩ .pass
  -- Pass priority twice to resolve endure-0 trigger directly (without Idle.settle): must NOT open a prompt!
  let gNorm := mustApply (mustApply gTrig ⟨0⟩ .pass) ⟨1⟩ .pass
  let normOk :=
    gNorm.pending == .none && gNorm.stack.isEmpty &&
    (namedPermanent gNorm "Grizzly Bears").status.counterCount .plusOnePlusOne == 0 &&
    !hasSpiritCreatedEvent3 gNorm
  -- 2. Same endure-0 trigger with `noCountersEnchantment` (cannot fall back to creating a 0/0 Spirit):
  let gNoCtr := addPermanent gTrig noCountersEnchantment ⟨1⟩ ⟨1⟩
  let gNoCtrRes := mustApply (mustApply gNoCtr ⟨0⟩ .pass) ⟨1⟩ .pass
  let noCtrOk :=
    gNoCtrRes.pending == .none && gNoCtrRes.stack.isEmpty &&
    !hasSpiritCreatedEvent3 gNoCtrRes
  -- 3. Same endure-0 trigger when Grizzly Bears leaves the battlefield before resolution
  --    (cannot fall back to creating a 0/0 Spirit):
  let bearsId := (namedPermanent gTrig "Grizzly Bears").id
  let (gLeft, _) := gTrig.move bearsId (.graveyard ⟨0⟩) none (verb := some .destroy)
  let gLeftRes := mustApply (mustApply gLeft ⟨0⟩ .pass) ⟨1⟩ .pass
  let leftOk :=
    gLeftRes.pending == .none && gLeftRes.stack.isEmpty &&
    !hasSpiritCreatedEvent3 gLeftRes
  -- 4. Krumar Initiate activated with X = 0 ({0}{B}, {T}, Pay 0 life: This creature endures 0):
  let gKi0 := withBlackMana (addPermanent tdmMain3 krumarInitiate ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let gKi0 := { gKi0 with objects := gKi0.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }
  let ki := namedPermanent gKi0 "Krumar Initiate"
  let gKiAct := mustApply (mustApply (mustApply gKi0 ⟨0⟩ (.activate ki.id 0)) ⟨0⟩ (.chooseX 0)) ⟨0⟩ .pay
  let gKiRes := mustApply (mustApply gKiAct ⟨0⟩ .pass) ⟨1⟩ .pass
  let kiOk :=
    gKiRes.pending == .none && gKiRes.stack.isEmpty &&
    (namedPermanent gKiRes "Krumar Initiate").status.counterCount .plusOnePlusOne == 0 &&
    !hasSpiritCreatedEvent3 gKiRes
  normOk && noCtrOk && leftOk && kiOk

/-! ## Flurry & `Taigam, Master Opportunist`: `404`, `413`, `1387`, `2633`, `6216`, `6240`, `6310`, `6311`, `6315` -/

#guard
  -- 6216 & 6310: Casting Cori Mountain Stalwart as your 1st spell and then Shock as your 2nd spell
  -- triggers Flurry (dealing 2 damage to each opponent and gaining 2 life)!
  let g0 := everyColor3 (addToHand (addToHand tdmMain3 coriMountainStalwart ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 6
  let cms := handCardNamed g0 ⟨0⟩ "Cori Mountain Stalwart"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cms.id)) ⟨0⟩ .pay) 40
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  -- Shock dealt 2 + Flurry dealt 2 = 4 damage to P1, and P0 gained 2 life!
  (g2.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 4 &&
    (g2.player ⟨0⟩).life == (g0.player ⟨0⟩).life + 2

#guard
  -- 6240: Highspire Bell-Ringer ({2}{U}) cannot reduce its own cost even when cast as the 2nd spell!
  let g0 := addToHand (addToHand tdmMain3 shock ⟨0⟩) highspireBellRinger ⟨0⟩
  let g0 := withRedMana (withBlueMana g0 ⟨0⟩ 2) ⟨0⟩ 1
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  -- Only {U}{U} left: cannot pay {2}{U} for Highspire Bell-Ringer itself!
  let hbr := handCardNamed g1 ⟨0⟩ "Highspire Bell-Ringer"
  let gProp := mustApply g1 ⟨0⟩ (.cast hbr.id)
  let costStill3 :=
    match gProp.proposedSpell with
    | some pr => pr.cost.manaValue == 3
    | none => false
  costStill3

#guard
  -- 413, 1387, 2633, 6311, 6315: Taigam, Master Opportunist:
  -- Cast Shock as 1st spell, then Lightning Bolt targeting P1 as 2nd spell ->
  -- Taigam copies Lightning Bolt (same target P1, copy resolves for 3 damage) AND exiles the
  -- original Lightning Bolt with 4 time counters and suspend!
  let g0 := addPermanent (addToHand (addToHand tdmMain3 shock ⟨0⟩) lightningBolt ⟨0⟩) taigamMasterOpportunist ⟨0⟩ ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 4
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let lb := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 80
  let exiledLb? := g2.objects.find? fun o => o.zone == .exile && o.printed.name == "Lightning Bolt"
  let suspendedWith4 :=
    match exiledLb? with
    | some o => o.status.counterCount .time == 4
    | none => false
  -- Shock (2) + copied Lightning Bolt (3) = 5 total damage (original was exiled before resolving!)
  (g2.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 5 && suspendedWith4

/-! ## Behold & Flash-Behold (`Molten Exhale`, `Caustic Exhale`): `117`, `146`, `4218`, `6217` -/

#guard
  -- Molten Exhale ({1}{R} Sorcery, "You may cast this spell as though it had flash if you behold a Dragon
  -- as an additional cost to cast it." Deal 4 damage to target creature or planeswalker):
  -- 1. During own main phase (empty stack), cast WITHOUT any Dragon succeeds cleanly!
  let gSorcery := withRedMana (addPermanent (addToHand tdmMain3 moltenExhale ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 2
  let me1 := handCardNamed gSorcery ⟨0⟩ "Molten Exhale"
  let hg1 := namedPermanent gSorcery "Hill Giant"
  let gSorcRes := Idle.settle (mustApply (mustApply (mustApply gSorcery ⟨0⟩ (.cast me1.id)) ⟨0⟩ (.target (.permanent hg1.id))) ⟨0⟩ .pay) 40
  let sorceryNoDragonOk := !onBattlefield gSorcRes "Hill Giant"
  -- 2. During opponent's turn (instant speed) WITHOUT a Dragon: rejected!
  let gOpp := skipTo (addPermanent (addToHand tdmMain3 moltenExhale ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) .precombatMain 100
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (skipTo gOpp .end 20) .precombatMain 40 else gOpp
  let gOpp := mustApply (withRedMana gOpp ⟨0⟩ 2) ⟨1⟩ .pass
  let meOpp := handCardNamed gOpp ⟨0⟩ "Molten Exhale"
  let instantNoDragonBlocked := isErrTdm3 (gOpp.apply ⟨0⟩ (.cast meOpp.id))
  -- 3. During opponent's turn WITH a Dragon card in hand (Dirgur Island Dragon): allowed, auto-beholds single Dragon, deals 4!
  let gOppDragon := addToHand gOpp dirgurIslandDragon ⟨0⟩
  let meOpp2 := handCardNamed gOppDragon ⟨0⟩ "Molten Exhale"
  let hgOpp := namedPermanent gOppDragon "Hill Giant"
  let gCastInst := mustApply (mustApply (mustApply gOppDragon ⟨0⟩ (.cast meOpp2.id)) ⟨0⟩ (.target (.permanent hgOpp.id))) ⟨0⟩ .pay
  let gInstRes := Idle.settle gCastInst 40
  let instantWithDragonOk := !onBattlefield gInstRes "Hill Giant"
  -- 4. With TWO Dragons in hand, prompts interactive behold choice!
  let gOppTwoDragons := addToHand gOppDragon magmaticHellkite ⟨0⟩
  let meOpp3 := handCardNamed gOppTwoDragons ⟨0⟩ "Molten Exhale"
  let dragCard := handCardNamed gOppTwoDragons ⟨0⟩ "Dirgur Island Dragon"
  let hgOpp3 := namedPermanent gOppTwoDragons "Hill Giant"
  let gCastInst2 := mustApply (mustApply (mustApply gOppTwoDragons ⟨0⟩ (.cast meOpp3.id)) ⟨0⟩ (.target (.permanent hgOpp3.id))) ⟨0⟩ .pay
  let gBeheld2 := mustApply gCastInst2 ⟨0⟩ (.choosePermanents #[dragCard.id])
  let gInstRes2 := Idle.settle gBeheld2 40
  let instantTwoDragonsOk := !onBattlefield gInstRes2 "Hill Giant"
  sorceryNoDragonOk && instantNoDragonBlocked && instantWithDragonOk && instantTwoDragonsOk

/-! ## Renew (`Adorned Crocodile`, `Alchemist's Assistant`): `6204`, `6225`, `6232` -/

#guard
  -- 6204: Alchemist's Assistant in graveyard -> activate Renew ({1}{B}, Exile from GY: put a lifelink counter
  -- on target creature) as a sorcery; puts lifelink counter on Grizzly Bears and exiles Alchemist's Assistant!
  let g0 := withBlackMana (addPermanent (addToGraveyard tdmMain3 alchemistsAssistant ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let aa := namedGraveyardCard g0 ⟨0⟩ "Alchemist's Assistant"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate aa.id 0)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ .pay
  let gRes := Idle.settle gAct 40
  let gbAfter := namedPermanent gRes "Grizzly Bears"
  inExile3 gRes "Alchemist's Assistant" &&
    gbAfter.status.counterCount .lifelink == 1 &&
    KeywordAbility.hasLifelink (gRes.currentKeywords gbAfter)

end Mtg.Engine.TdmRulingTests.Part3

-- Merged from TdmOracleTests4.lean
/-
# Engine behavior for Tarkir: Dragonstorm (TDM) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for complex TDM cards and interactions:
- **`Call the Spirit Dragons`** (`6229`, `6292`, `6318`): putting a +1/+1 counter on
  five different Dragons of W/U/B/R/G wins the game, while putting five counters on a
  single five-color Dragon does not win.
- **`New Way Forward`** (`6262`, `6304`): non-targeting source choice on resolution,
  preventing next damage from a chosen noncreature (`Lightning Bolt`) or creature
  source, dealing that much damage back to its controller, and drawing that many cards.
- **`Stalwart Successor`**: triggers once on the first counter put on a creature this
  turn, does not re-trigger on its own counter, and two copies both trigger on the
  first counter.
- **`Lotuslight Dancers`** (`6333`, `6348`): 3-filter library search for up to one
  black, green, and blue card into graveyard + single shuffle, including multicolored
  cards and partial/empty declines.
- **`Embermouth Sentinel`**: puts basic land on top after shuffle without a Dragon,
  or onto the battlefield tapped instead when you control a Dragon.
- **`Magmatic Hellkite`** (`6226`, `6281`): destroys opponent's nonbasic land and has
  that land's controller search for a basic land onto the battlefield tapped with a
  stun counter (even when the target land is indestructible).
- **`Dragonfire Blade`**: equip `{4}` costs `{1}` less per color of targeted creature.
- **`Reverberating Summons`** & **`Narset, Jeskai Waymaster`** (`348`): discarding an
  empty hand is legal.
- **`Hundred-Battle Veteran`** (`383`, `384`, `387`, `1206`, `6250`, `6257`, `6357`):
  casting from graveyard with 3+ different counter kinds enters with a finality counter
  and returns to graveyard if countered.
- **`Karakyk Guardian`** (`6251`, `6260`): hexproof until it deals damage, loses
  hexproof once it deals damage.
- **`Dragonbroods' Relic`**: creates a 4/4 Reliquary Dragon token that is all colors.
- **Sieges** (`Barrensteppe Siege`, `Glacierwood Siege`, `Hollowmurk Siege`,
  `6223`, `6228`, `6238`, `6239`, `6297–6300`).
-/

namespace Mtg.Engine.TdmRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def tdmMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def inHand4 (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard4 (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def everyColor4 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPending4 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending4 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending4 (applyIdle g) pred n

private def skipUntilOverOrStep4 (g : Game) (st : Step) : Nat → Game
  | 0 => panic! s!"skipUntilOverOrStep4 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if g.step == st && g.pending == .none then g
    else skipUntilOverOrStep4 (applyIdle g) st n

/-- Five-color test Dragon for testing `Call the Spirit Dragons` ruling `6292` / `6318`. -/
private def fiveColorTestDragon : CardDef :=
  fromOracle [
    "Five-Color Test Dragon",
    "{W}{U}{B}{R}{G}",
    "Creature — Dragon",
    "5/5",
    "Flying"
  ]

/-- Indestructible nonbasic land for `Magmatic Hellkite` ruling `6226`. -/
private def indestructibleNonbasicLand : CardDef :=
  fromOracle [
    "Indestructible Spire",
    "Land",
    "Indestructible",
    "{T}: Add {C}."
  ]

/-! ## `Call the Spirit Dragons`: `6229`, `6292`, `6318` -/

#guard
  -- 6292 & 6318:
  -- 1. Controlling 1 five-color Dragon + Call the Spirit Dragons at upkeep puts 5 +1/+1 counters on
  --    that single Dragon, and does NOT win the game!
  let gOne := addPermanent (addPermanent tdmMain4 callTheSpiritDragons ⟨0⟩ ⟨0⟩) fiveColorTestDragon ⟨0⟩ ⟨0⟩
  -- Advance through opponent's turn to P0's next upkeep
  let gOneUpk := skipTo (skipTo gOne .end 40) .precombatMain 120
  let gOneUpk := if gOneUpk.activePlayer != ⟨0⟩ then skipTo (skipTo gOneUpk .end 40) .precombatMain 120 else gOneUpk
  let oneDragonNoWin :=
    !gOneUpk.over &&
    (namedPermanent gOneUpk "Five-Color Test Dragon").status.counterCount .plusOnePlusOne == 5
  -- 2. Controlling 5 distinct mono-color Dragons (W, U, B, R, G) + Call the Spirit Dragons at upkeep
  --    puts a +1/+1 counter on each of the 5 different Dragons and P0 WINS the game!
  let gFive := addPermanent tdmMain4 callTheSpiritDragons ⟨0⟩ ⟨0⟩
  let gFive := addPermanent gFive twinmawStormbrood ⟨0⟩ ⟨0⟩       -- White
  let gFive := addPermanent gFive dirgurIslandDragon ⟨0⟩ ⟨0⟩      -- Blue
  let gFive := addPermanent gFive scavengerRegent ⟨0⟩ ⟨0⟩         -- Black
  let gFive := addPermanent gFive magmaticHellkite ⟨0⟩ ⟨0⟩        -- Red
  let gFive := addPermanent gFive bloomvineRegent ⟨0⟩ ⟨0⟩         -- Green
  let gFiveNext := skipUntilOverOrStep4 (skipUntilOverOrStep4 gFive .end 40) .precombatMain 120
  let gFiveNext := if !gFiveNext.over && gFiveNext.activePlayer != ⟨0⟩ then
    skipUntilOverOrStep4 (skipUntilOverOrStep4 gFiveNext .end 40) .precombatMain 120 else gFiveNext
  oneDragonNoWin && gFiveNext.over && gFiveNext.result == some (.won ⟨0⟩)

/-! ## `New Way Forward`: `6262`, `6304` -/

#guard
  -- 6304: P1 casts Lightning Bolt targeting P0. P0 responds with New Way Forward ({2}{U}{R}{W}),
  -- choosing P1's Lightning Bolt on the stack as it resolves (non-targeting). When Lightning Bolt
  -- tries to deal 3 damage to P0, damage is prevented, P0 deals 3 damage to P1, and P0 draws 3 cards!
  let g0 := addToHand (addToHand tdmMain4 newWayForward ⟨0⟩) lightningBolt ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) mountain ⟨0⟩
  let g0 := everyColor4 (withRedMana g0 ⟨1⟩ 2) ⟨0⟩ 6
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let lb := handCardNamed gP1 ⟨1⟩ "Lightning Bolt"
  let gBolt := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast lb.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let boltStackId := (gBolt.stack.back?.map (·.objectId)).getD ⟨0⟩
  let gPassToP0 := mustApply gBolt ⟨1⟩ .pass
  let nwf := handCardNamed gPassToP0 ⟨0⟩ "New Way Forward"
  let gNwf := mustApply (mustApply gPassToP0 ⟨0⟩ (.cast nwf.id)) ⟨0⟩ .pay
  let gChooseSrc := skipUntilPending4 gNwf (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 10
  let gChosen := mustApply gChooseSrc ⟨0⟩ (.choosePermanents #[boltStackId])
  let gRes := Idle.settle gChosen 80
  (gRes.player ⟨0⟩).life == (g0.player ⟨0⟩).life &&
    (gRes.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 3 &&
    (gRes.player ⟨0⟩).hand.size == 3

/-! ## `Stalwart Successor` -/

#guard
  -- Stalwart Successor: putting a counter on Grizzly Bears triggers Stalwart Successor ONCE (putting
  -- +1/+1 counter #2), does NOT re-trigger infinitely on its own counter; and with TWO Stalwart
  -- Successors on the battlefield, BOTH trigger on the first counter (yielding 1 + 2 = 3 counters)!
  let g1 := addPermanent (addPermanent tdmMain4 stalwartSuccessor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := addPermanent (addToGraveyard g1 adornedCrocodile ⟨0⟩) swamp ⟨0⟩ ⟨0⟩
  let g1 := withBlackMana g1 ⟨0⟩ 2
  let ac := namedGraveyardCard g1 ⟨0⟩ "Adorned Crocodile"
  let gb := namedPermanent g1 "Grizzly Bears"
  let gOneSucc := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate ac.id 0)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ .pay) 60
  let oneSuccOk := (namedPermanent gOneSucc "Grizzly Bears").status.counterCount .plusOnePlusOne == 2
  -- Two Stalwart Successors -> both trigger on the first counter -> 1 + 2 = 3 counters!
  let g2 := addPermanent g1 stalwartSuccessor ⟨0⟩ ⟨0⟩
  let ac2 := namedGraveyardCard g2 ⟨0⟩ "Adorned Crocodile"
  let gb2 := namedPermanent g2 "Grizzly Bears"
  let gTwoSucc := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate ac2.id 0)) ⟨0⟩ (.target (.permanent gb2.id))) ⟨0⟩ .pay) 60
  let twoSuccOk := (namedPermanent gTwoSucc "Grizzly Bears").status.counterCount .plusOnePlusOne == 3
  oneSuccOk && twoSuccOk

/-! ## `Lotuslight Dancers` (`6333`, `6348`), `Embermouth Sentinel`, `Magmatic Hellkite` (`6226`, `6281`) -/

#guard
  -- 6333 & 6348: Lotuslight Dancers ETB searches library for a black card, a green card, and a blue
  -- card (all put into graveyard + shuffle); can use a multicolored card (Kotis, B/G/U) for black
  -- and still find Grizzly Bears (G) and Dirgur Island Dragon (U), or decline any slot!
  let g0 := everyColor4 (addToHand tdmMain4 lotuslightDancers ⟨0⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 kotisTheFangkeeper ⟨0⟩) grizzlyBears ⟨0⟩) dirgurIslandDragon ⟨0⟩
  let ld := handCardNamed g0 ⟨0⟩ "Lotuslight Dancers"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast ld.id)) ⟨0⟩ .pay
  -- Pick Kotis (black slot), Grizzly Bears (green slot), Dirgur Island Dragon (blue slot)
  let gP1 := skipUntilPending4 gCast (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 30
  let kotisId := ((gP1.player ⟨0⟩).library.find? fun id => (gP1.object! id).printed.name == "Kotis, the Fangkeeper").getD ⟨0⟩
  let gP2 := mustApply gP1 ⟨0⟩ (.choosePermanents #[kotisId])
  let bearsId := ((gP2.player ⟨0⟩).library.find? fun id => (gP2.object! id).printed.name == "Grizzly Bears").getD ⟨0⟩
  let gP3 := mustApply gP2 ⟨0⟩ (.choosePermanents #[bearsId])
  let dirgId := ((gP3.player ⟨0⟩).library.find? fun id => (gP3.object! id).printed.name == "Dirgur Island Dragon").getD ⟨0⟩
  let gRes := Idle.settle (mustApply gP3 ⟨0⟩ (.choosePermanents #[dirgId])) 40
  inGraveyard4 gRes ⟨0⟩ "Kotis, the Fangkeeper" &&
    inGraveyard4 gRes ⟨0⟩ "Grizzly Bears" &&
    inGraveyard4 gRes ⟨0⟩ "Dirgur Island Dragon"

#guard
  -- Embermouth Sentinel:
  -- 1. Without a Dragon: basic land goes on top of library after shuffle (NOT onto battlefield).
  let gNoDrag := addToLibraryTop (withRedMana (addToHand tdmMain4 embermouthSentinel ⟨0⟩) ⟨0⟩ 3) mountain ⟨0⟩
  let es1 := handCardNamed gNoDrag ⟨0⟩ "Embermouth Sentinel"
  let gCast1 := mustApply (mustApply gNoDrag ⟨0⟩ (.cast es1.id)) ⟨0⟩ .pay
  let gSearch1 := skipUntilPending4 gCast1 (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 20
  let gAcc1 := mustApply gSearch1 ⟨0⟩ .accept
  let mtnId1 := ((gAcc1.player ⟨0⟩).library.find? fun id => (gAcc1.object! id).printed.name == "Mountain").getD ⟨0⟩
  let gRes1 := Idle.settle (mustApply gAcc1 ⟨0⟩ (.choosePermanents #[mtnId1])) 40
  let withoutDragonOnTop := !onBattlefield gRes1 "Mountain" &&
    ((gRes1.player ⟨0⟩).library.back?.map fun id => (gRes1.object! id).printed.name) == some "Mountain"
  -- 2. With a Dragon on battlefield: basic land goes onto battlefield TAPPED instead!
  let gWithDrag := addPermanent gNoDrag magmaticHellkite ⟨0⟩ ⟨0⟩
  let es2 := handCardNamed gWithDrag ⟨0⟩ "Embermouth Sentinel"
  let gCast2 := mustApply (mustApply gWithDrag ⟨0⟩ (.cast es2.id)) ⟨0⟩ .pay
  let gSearch2 := skipUntilPending4 gCast2 (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 20
  let gAcc2 := mustApply gSearch2 ⟨0⟩ .accept
  let mtnId2 := ((gAcc2.player ⟨0⟩).library.find? fun id => (gAcc2.object! id).printed.name == "Mountain").getD ⟨0⟩
  let gRes2 := Idle.settle (mustApply gAcc2 ⟨0⟩ (.choosePermanents #[mtnId2])) 40
  let withDragonBfTapped := onBattlefield gRes2 "Mountain" && (namedPermanent gRes2 "Mountain").status.tapped
  withoutDragonOnTop && withDragonBfTapped

#guard
  -- 6226: Magmatic Hellkite targets opponent's indestructible nonbasic land: land survives,
  -- and OPPONENT (⟨1⟩) still searches their library for a basic land onto battlefield tapped with a stun counter!
  let g0 := addPermanent (withRedMana (addToHand tdmMain4 magmaticHellkite ⟨0⟩) ⟨0⟩ 5) indestructibleNonbasicLand ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop g0 plains ⟨1⟩
  let mh := handCardNamed g0 ⟨0⟩ "Magmatic Hellkite"
  let targetLand := namedPermanent g0 "Indestructible Spire"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast mh.id)) ⟨0⟩ .pay
  let gTgtPrompt := skipUntilPending4 gCast (fun | .chooseTargets _ => true | _ => false) 20
  let gTgt := mustApply gTgtPrompt ⟨0⟩ (.target (.permanent targetLand.id))
  let gSearch := skipUntilPending4 gTgt (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 20
  let plId := ((gSearch.player ⟨1⟩).library.find? fun id => (gSearch.object! id).printed.name == "Plains").getD ⟨0⟩
  let gRes := Idle.settle (mustApply gSearch ⟨1⟩ (.choosePermanents #[plId])) 40
  onBattlefield gRes "Indestructible Spire" &&
    onBattlefield gRes "Plains" &&
    (namedPermanent gRes "Plains").controller == some ⟨1⟩ &&
    (namedPermanent gRes "Plains").status.tapped &&
    (namedPermanent gRes "Plains").status.counterCount .stun == 1

/-! ## `Dragonfire Blade`, `Dragonbroods' Relic`, `Reverberating Summons`, `Narset` (`348`), `Hundred-Battle Veteran` (`6250`), `Karakyk Guardian` (`6251`) -/

#guard
  -- Dragonfire Blade: Equip {4} costs {1} less for each color of the creature it targets ->
  -- targeting 3-color Kotis, the Fangkeeper (B/G/U) costs only {1}!
  let g0 := addPermanent (addPermanent tdmMain4 dragonfireBlade ⟨0⟩ ⟨0⟩) kotisTheFangkeeper ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 1
  let blade := namedPermanent g0 "Dragonfire Blade"
  let kotis := namedPermanent g0 "Kotis, the Fangkeeper"
  let gEq := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate blade.id 0)) ⟨0⟩ (.target (.permanent kotis.id))) ⟨0⟩ .pay) 40
  (namedPermanent gEq "Dragonfire Blade").attachedTo == some kotis.id

#guard
  -- Dragonbroods' Relic: {3}{W}{U}{B}{R}{G}, Sacrifice -> creates 4/4 Reliquary Dragon token that's all colors!
  let g0 := everyColor4 (addPermanent tdmMain4 dragonbroodsRelic ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let relic := namedPermanent g0 "Dragonbroods' Relic"
  let gAct := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate relic.id 1)) ⟨0⟩ .pay) 40
  let relDrag := namedPermanent gAct "Reliquary Dragon"
  onBattlefield gAct "Reliquary Dragon" &&
    gAct.power relDrag == 4 && gAct.toughness relDrag == 4 &&
    gAct.hasSubtype relDrag .dragon &&
    (gAct.colors relDrag).count == 5

#guard
  -- Reverberating Summons: {1}{R}, Discard your hand (empty hand is legal!), Sacrifice -> draw 2 cards!
  let g0 := addToLibraryTop (addToLibraryTop (withRedMana (addPermanent tdmMain4 reverberatingSummons ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) plains ⟨0⟩) island ⟨0⟩
  let rs := namedPermanent g0 "Reverberating Summons"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate rs.id 0)) ⟨0⟩ .pay) 40
  (gRes.player ⟨0⟩).hand.size == 2 && inGraveyard4 gRes ⟨0⟩ "Reverberating Summons"

#guard
  -- 348: Narset, Jeskai Waymaster: at end step with an EMPTY hand, choosing to discard your hand
  -- still lets you draw cards equal to the number of spells you cast this turn (1 spell -> draw 1)!
  let g0 := addToLibraryTop (withRedMana (addPermanent (addToHand tdmMain4 shock ⟨0⟩) narsetJeskaiWaymaster ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) plains ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gCast := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gOpt := skipUntilPending4 gCast (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gRes := Idle.settle (mustApply gOpt ⟨0⟩ .accept) 40
  (gRes.player ⟨0⟩).hand.size == 1 && inHand4 gRes ⟨0⟩ "Plains"

#guard
  -- 6250 & 6257: Hundred-Battle Veteran in graveyard: with 3+ different counter kinds among creatures
  -- (+1/+1, lifelink, vigilance), can be cast from graveyard and enters with a finality counter (and
  -- exiles instead of dying when destroyed)!
  let g0 := addPermanent (addToGraveyard tdmMain4 hundredBattleVeteran ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gbId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.addCounters (g0.object! gbId) .plusOnePlusOne 1
  let g0 := g0.addCounters (g0.object! gbId) .lifelink 1
  let g0 := g0.addCounters (g0.object! gbId) .vigilance 1
  let g0 := withBlackMana g0 ⟨0⟩ 4
  let hbv := namedGraveyardCard g0 ⟨0⟩ "Hundred-Battle Veteran"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast hbv.id)) ⟨0⟩ .pay) 40
  let hbvBf := namedPermanent gRes "Hundred-Battle Veteran"
  onBattlefield gRes "Hundred-Battle Veteran" &&
    hbvBf.status.counterCount .finality == 1

#guard
  -- 6251: Karakyk Guardian has hexproof until it deals damage; after dealing combat damage it loses hexproof!
  let g0 := { addPermanent tdmMain4 karakykGuardian ⟨0⟩ ⟨0⟩ with
    objects := (addPermanent tdmMain4 karakykGuardian ⟨0⟩ ⟨0⟩).objects.map fun o =>
      if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }
  let kg0 := namedPermanent g0 "Karakyk Guardian"
  let hexBefore := KeywordAbility.hasHexproof (g0.currentKeywords kg0)
  let gAtk := skipToPending g0 .declareAttackers 40
  let kg1 := namedPermanent gAtk "Karakyk Guardian"
  let gAfterDmg := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[kg1.id] none #[] #[] #[])) .postcombatMain 60
  let kg2 := namedPermanent gAfterDmg "Karakyk Guardian"
  let hexAfter := KeywordAbility.hasHexproof (gAfterDmg.currentKeywords kg2)
  hexBefore && !hexAfter


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (6193, "An omen card is a creature card in every zone except the stack"),
  (6194, "the player chooses whether they cast the card normally or as an Omen"),
  (6195, "Casting a card as an Omen isn't casting it for an alternative cost"),
  (6196, "its controller shuffles it into its owner's library instead of putting it into its owner's graveyard as it resolves"),
  (6197, "all of those targets are illegal when the spell tries to resolve"),
  (6198, "that copy is also an Omen and is shuffled into its owner's library as it resolves"),
  (6199, "If an Omen spell is countered or an effect causes it to otherwise leave the stack"),
  (6200, "If an effect instructs you to choose a card name, you may choose the alternative Omen name"),
  (6201, "If you cast an omen card as an Omen, use only its alternative characteristics"),
  (6202, "When casting a spell as an Omen, use the alternative characteristics"),
  (6279, "If the target creature's power becomes greater than 3 before Petty Revenge resolves"),
  (6203, "Although the Warrior tokens enter as attacking creatures, they were never declared as attacking creatures"),
  (6205, "You choose the player, planeswalker, or battle each Warrior token is attacking"),
  (6220, "Activating Dalkovan Encampment's last ability creates a delayed triggered ability"),
  (6237, "Everything that is specified by the effect creating the original token or tokens will also be true"),
  (6255, "If a permanent can't be sacrificed, you can't choose it for effects or costs"),
  (6317, "The delayed triggered ability that causes the Warrior tokens created by a mobilize ability to be sacrificed happens only once"),
  (6324, "The value of X is calculated only once, as Avenger of the Fallen's mobilize ability resolves"),
  (6206, "\"Harmonize [cost]\" means"),
  (6207, "A spell cast using harmonize will always be exiled afterward"),
  (6208, "If a card with harmonize is put into your graveyard during your turn"),
  (6209, "Tapping a creature won't reduce colored mana components of harmonize costs"),
  (6210, "The mana value of the spell is determined only by its mana cost"),
  (6211, "You can cast a spell using harmonize even if it was somehow put into your graveyard"),
  (6212, "You must still follow any timing restrictions and permissions"),
  (6213, "If a noncreature permanent is instructed to endure"),
  (6214, "If you can't put +1/+1 counters on the creature for any reason as an endure ability resolves"),
  (6215, "You choose whether to put +1/+1 counters on the creature or create a Spirit token"),
  (6245, "If Anafenza dies at the same time as one or more other nontoken creatures"),
  (6329, "If Warden of the Grove is no longer on the battlefield at that time"),
  (413, "The copy is created on the stack, so it's not \"cast.\""),
  (6216, "Spells that were cast before a permanent with flurry count"),
  (6240, "Highspire Bell-Ringer can't reduce its own cost"),
  (6310, "Spells that were cast before Highspire Bell-Ringer entered the battlefield count"),
  (6311, "Taigam's ability and the copy it creates resolve before the spell it's copying"),
  (6315, "The copy will have the same targets and modes as the original spell"),
  (117, "Effects that say \"If a [quality] was beheld\" only care"),
  (146, "If a card in your hand is already revealed"),
  (4218, "If a cost to cast a spell includes revealing a card"),
  (6217, "If an effect refers to a \"[subtype] card,\" it refers only to a card that has that subtype"),
  (6204, "If a card with a renew ability is put into your graveyard during your turn"),
  (6225, "Activating its renew ability doesn't cause any creatures to enter the battlefield"),
  (6232, "Both of Naga Fleshcrafter's abilities copy exactly what was printed"),
  (6229, "nonlethal damage dealt to a Dragon you control may become lethal"),
  (6292, "you may put more than one +1/+1 counter on it with the last ability of Call the Spirit Dragons"),
  (6318, "The last ability will only cause you to win the game if you put a +1/+1 counter on each of five different Dragons with it"),
  (6262, "If another effect (or effects) modifies how much damage the chosen source would deal to you this turn"),
  (6304, "New Way Forward doesn't target any permanent or player. You choose a source as New Way Forward resolves."),
  (6333, "You can find multicolored cards with Lotuslight Dancers's last ability"),
  (6348, "You don't have to find all three cards"),
  (6226, "the target land's controller gets to search for a basic land card even if the target land wasn't destroyed"),
  (6281, "If the target land is an illegal target as Magmatic Hellkite's last ability tries to resolve"),
  (348, "You may choose to discard your hand even if your hand contains zero cards"),
  (6250, "If Hundred-Battle Veteran is countered after being cast from your graveyard"),
  (6251, "If Karakyk Guardian leaves the battlefield and returns")
] == none

end Mtg.Engine.TdmRulingTests.Part4
end

/-! ## Consolidated from `TmtOracleTests.lean` -/

section
-- Merged from TmtOracleTests.lean
/-!
# Teenage Mutant Ninja Turtles (TMT) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Teenage Mutant
Ninja Turtles* (TMT) is recorded in `uniqueOracleRulings`. Full TMT
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TMT rulings live in `Mtg.Engine.TmtOracleTests2`,
`Mtg.Engine.TmtOracleTests3`, and `Mtg.Engine.Tests.TeenageMutantNinjaTurtles`.
-/

namespace Mtg.Engine.TmtRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13704
#guard uniqueTmtOracleRulingCount == 167
#guard uniqueTmtOracleRulings.all (fun r => (tmtRuling r.id).id == r.id)
#guard uniqueTmtOracleRulings.all (fun r => r.sets.any (· == "tmt"))
#guard (uniqueTmtOracleRulings.filter (fun r => r.id ≥ 3899)).size == 133

end Mtg.Engine.TmtRulingTests.Part1

-- Merged from TmtOracleTests2.lean
/-
# Engine behavior for Teenage Mutant Ninja Turtles (TMT) judge rulings (part 2)

Live `Game` checks for official Gatherer TMT Oracle rulings (`3899–3967` and
shared rulings):
- `Action News Crew` (`3899`): Channel discards as activation cost.
- `April O'Neil, Hacktivist` (`3900`): counts distinct card types among spells
  cast this turn (artifact creature = 2; supertypes/subtypes don't add types).
- `April O'Neil, Kunoichi Trainee` (`3901`): power ≥ 3 blocking restriction;
  pumping a blocker after blocks doesn't unblock.
- `Bot Bashing Time` (`3902`): replacement exiles the creature if it dies this
  turn for any reason.
- `Brilliance Unleashed` (`3903`): second mode animates noncreature artifact as
  a 3/3 Robot artifact creature with flying without removing its abilities.
- `Chrome Dome` (`3904–3908`): token copy triggers ETB abilities, ignores tapped
  status / counters, and sacrifices at next end step.
- **Class cards** (`3909–3914`, `3919–3924`, `3950`): `Cool but Rude`,
  `Does Machines`, `Leader's Talent` — stack-using level advancement, retaining
  lower-level abilities, level-up triggers (`becomes level N`), no re-leveling,
  independent per-permanent levels, and animating noncreature artifacts /
  Vehicles / Equipment.
- **Mutagen tokens** (`3915–3916`): `Crustacean Commando`, `Ooze Spill` —
  predefined colorless Mutagen artifact token with sorcery-only `{1}, {T},
  Sacrifice` ability; fizzling targeted spell creates no Mutagen.
- **Sneak** (`3917`, `438`, `510`): `Leonardo, Big Brother`, `Donatello's Technique` —
  declare-blockers-only timing, returning unblocked attacker, entering tapped &
  attacking without firing attack triggers, and instant/sorcery sneak.
- `Dimensional Exile` (`3918`, `392`, `159`) & `Henchbots` (`3938`): LTB before
  ETB resolution exiles nothing; token exiled ceases to exist.
- `Don & Raph, Hard Science` (`3926–3927`) & `Krang, Master Mind` (`3949`):
  cumulative affinity across multiple attacks in one turn, MV unchanged,
  intervening-if hand check.
- `Donatello, Turtle Techie` (`3929`) & **Disappear** (`3932`, `Foot Mystic`,
  `Putrid Pals`): intervening-if checks.
- `Escape Tunnel` (`3930–3931`): power check at resolution vs. after resolution,
  and post-block activation.
- `Fugitive Droid` (`3933–3934`): countering multi-target spell targeting your
  artifact/creature; fizzling if that permanent leaves the battlefield.
- `General Traag, Heart of Stone` (`3935`) & `Leatherhead, Swamp Stalker`
  (`3951`): reflexive triggers using the stack after paying cost.
- `Groundchuck & Dirtbag` (`3936`): triggered mana ability bypasses the stack.
- `Improvised Arsenal` (`3939–3942`): LKI copy after leaving battlefield; token
  copy retains copy ability.
- `Kitsune, Dragon's Daughter` (`3943–3944`): control exchange preserves Aura
  control and fizzles if either target is illegal.
- `Koya, Death from Above` (`3945–3946`): delayed end-step trigger fires even
  after Koya leaves; you may pay `{3}{B}` to keep exiled or decline to return.
- `Krang & Shredder` (`3947–3948`, `153`): linked exile across triggers, free
  cast during resolution with X = 0.
- `Leonardo, Cutting Edge` (`3952–3956`): separate life-gain events per lifelink
  creature; lethal combat damage kills before counter saves him.
- `Leonardo, Sewer Samurai` (`3957`, `383–387`): casting power/toughness ≤ 1
  creature from graveyard with finality counter (exiles on death even without
  abilities; bounce to hand unaffected).
- `Lessons from Life` (`3958`) & `Michelangelo, Improviser` (`3965`): putting
  lands onto battlefield ignores land-drop limit; simultaneous creature + land
  put onto battlefield.
- `Lita, Little Orphan Amphibian` (`3959–3961`, `580`): distinct modes across
  simultaneous entries, 4th trigger removed with no effect, independent tracking
  per Lita.
- `Madame Null, Power Broker` (`3962`), `Manhole Missile` (`3963`), and
  `Michelangelo, Weirdness to 11` (`3967`, `3682`).
-/

namespace Mtg.Engine.TmtRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmtMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToDeclareBlockersUnblocked (g : Game) (attackers : Array String) : Game :=
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers (attackers.map (fun n => (namedPermanent g n).id)))
  let g := skipToPending g .declareBlockers 80
  mustApply g ⟨1⟩ (.declareBlockers #[])

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-! ## 3899 — `Action News Crew` (Channel discards as cost) -/

#guard
  let g0 := addPermanent (withWhiteMana (addToHand tmtMain actionNewsCrew ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let crew := handCardNamed g0 ⟨0⟩ "Action News Crew"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate crew.id 0)) ⟨0⟩ .pay
  -- Discarded to graveyard immediately as cost, while Channel ability is still on the stack
  let inGyBeforeResolve := inGraveyard g1 ⟨0⟩ "Action News Crew" && g1.stack.size == 1
  let g2 := Idle.settle g1 40
  inGyBeforeResolve && counters g2 "Grizzly Bears" == 1 && handSize g2 ⟨0⟩ == 1

/-! ## 3900 — `April O'Neil, Hacktivist` (card types among spells cast this turn) -/

#guard
  -- Cast an Artifact Creature (`Buzz Bots` = Artifact + Creature = 2 card types)
  -- plus a Sorcery (`Cowabunga!`) -> 3 card types total, even though
  -- subtypes/supertypes don't add extra types!
  let g0 := addPermanent (everyColor (addToHand (addToHand tmtMain buzzBots ⟨0⟩)
    cowabunga ⟨0⟩) ⟨0⟩ 6) aprilOneilHacktivist ⟨0⟩ ⟨0⟩
  let bb := handCardNamed g0 ⟨0⟩ "Buzz Bots"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bb.id)) ⟨0⟩ .pay) 40
  let cow := handCardNamed g1 ⟨0⟩ "Cowabunga!"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast cow.id)) ⟨0⟩ .pay)
  -- Decline picking from top 4 of Cowabunga so hand size starts at 0 before end step
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[])) 40
  let handBeforeEnd := handSize g3 ⟨0⟩
  let gEnd := Idle.settle (skipTo g3 .end 80) 40
  handBeforeEnd == 0 && handSize gEnd ⟨0⟩ == 3

/-! ## 3901 — `April O'Neil, Kunoichi Trainee` (power ≥ 3 block restriction) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent
    (withGreenMana (addToHand tmtMain giantGrowth ⟨1⟩) ⟨1⟩ 2)
    aprilOneilKunoichiTrainee ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let april := namedPermanent g1 "April O'Neil, Kunoichi Trainee"
  let giant := namedPermanent g1 "Hill Giant"
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[april.id])
  let g3 := skipToPending g2 .declareBlockers 80
  -- Hill Giant (power 3) CANNOT block April
  let giantRejected := isErr (g3.apply ⟨1⟩ (.declareBlockers #[(giant.id, april.id)]))
  -- Grizzly Bears (power 2) CAN block April
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[(bears.id, april.id)])
  -- Pumping Grizzly Bears to 5/5 with Giant Growth AFTER blocks doesn't make April unblocked
  let g5 := withGreenMana (mustApply g4 ⟨0⟩ .pass) ⟨1⟩ 2
  let gg := handCardNamed g5 ⟨1⟩ "Giant Growth"
  let g6 := Idle.settle (mustApply (proposeTargeted g5 ⟨1⟩ gg.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  let stillBlocked := !(g6.blockersOf april.id).isEmpty && g6.power (namedPermanent g6 "Grizzly Bears") == 5
  -- Combat damage kills April (blocked by 5/5 Bears), player 1 takes 0 damage
  let g7 := Idle.settle (skipTo g6 .postcombatMain 60) 40
  giantRejected && stillBlocked && life g7 ⟨1⟩ == 20 && !onBattlefield g7 "April O'Neil, Kunoichi Trainee"

/-! ## 3902 — `Bot Bashing Time` (exile-instead replacement on any death this turn) -/

#guard
  -- Target an 8/8 (`Groundchuck & Dirtbag`) with Bot Bashing Time (6 damage -> survives),
  -- then destroy it with Murder -> still exiled instead of graveyard!
  let murder : CardDef := fromOracle ["Murder", "{1}{B}{B}", "Instant", "Destroy target creature."]
  let g0 := addPermanent (everyColor (addToHand (addToHand tmtMain botBashingTime ⟨0⟩)
    murder ⟨0⟩) ⟨0⟩ 6) groundchuckAndDirtbag ⟨1⟩ ⟨1⟩
  let gd := namedPermanent g0 "Groundchuck & Dirtbag"
  let bbt := handCardNamed g0 ⟨0⟩ "Bot Bashing Time"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ bbt.id (.permanent gd.id)) ⟨0⟩ .pay) 40
  let survived := onBattlefield g1 "Groundchuck & Dirtbag"
  let mCard := handCardNamed g1 ⟨0⟩ "Murder"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ mCard.id (.permanent gd.id)) ⟨0⟩ .pay) 40
  survived && !onBattlefield g2 "Groundchuck & Dirtbag" &&
    inExile g2 "Groundchuck & Dirtbag" && !inGraveyard g2 ⟨1⟩ "Groundchuck & Dirtbag"

/-! ## 3903 — `Brilliance Unleashed` (noncreature artifact returns as 3/3 Robot flying keeping abilities) -/

#guard
  let g0 := addToGraveyard (everyColor (addToHand tmtMain brillianceUnleashed ⟨0⟩) ⟨0⟩ 6)
    omniCheesePizza ⟨0⟩
  let pizzaGy := namedGraveyardCard g0 ⟨0⟩ "Omni-Cheese Pizza"
  let bu := handCardNamed g0 ⟨0⟩ "Brilliance Unleashed"
  -- Choose mode 1 (only legal mode when no creatures on battlefield -> advances to target)
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bu.id))
    ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.card pizzaGy.id))) ⟨0⟩ .pay
  let g2 := Idle.settle g1 40
  let pizza := namedPermanent g2 "Omni-Cheese Pizza"
  onBattlefield g2 "Omni-Cheese Pizza" &&
    g2.isCreature pizza && g2.isArtifact pizza &&
    g2.power pizza == 3 && g2.toughness pizza == 3 &&
    g2.hasKeyword pizza (· == Keyword.flying) &&
    (g2.currentSubtypes pizza).contains .robot &&
    -- Kept its printed activated abilities (mana + Food life gain) AND triggered ETB draw!
    (g2.activatedAbilitiesOf pizza).size == 2 &&
    handSize g2 ⟨0⟩ == 1

/-! ## 3904–3908 — `Chrome Dome` (artifact token copy triggers ETB, ignores tapped/counters, sacs at end) -/

#guard
  let g0 := addPermanent (addPermanent (everyColor tmtMain ⟨0⟩ 6)
    chromeDome ⟨0⟩ ⟨0⟩) omniCheesePizza ⟨0⟩ ⟨0⟩
  let pizza0 := namedPermanent g0 "Omni-Cheese Pizza"
  let g1 := setTapped (g0.recordPutCounters pizza0.id .charge 2) pizza0.id true
  let cd := namedPermanent g1 "Chrome Dome"
  let g2 := Idle.settle (activateId g1 cd.id 0 [.target (.permanent pizza0.id)]) 40
  let pizzas := g2.battlefield.filter (·.name == "Omni-Cheese Pizza")
  let tok? := pizzas.find? (·.printed.isToken)
  let copyOk := match tok? with
    | none => false
    | some t =>
      !t.status.tapped && t.status.counterCount .charge == 0 &&
        g2.hasHaste t && handSize g2 ⟨0⟩ == 1  -- ETB draw triggered!
  let gEnd := Idle.settle (skipTo g2 .end 60) 40
  let sacAtEnd := (gEnd.battlefield.filter (fun o => o.name == "Omni-Cheese Pizza" && o.printed.isToken)).isEmpty
  pizzas.size == 2 && copyOk && sacAtEnd

/-! ## 3909–3914, 3919–3924, 3950 — Class cards (`Cool but Rude`, `Does Machines`, `Leader's Talent`) -/

/- Class invariants + `Cool but Rude` Level 2 & Level 3 triggers:
1. Two copies track levels independently (3913); starts at Level 1 (3911).
2. Advancing to Level 2 uses the stack (3909) and cannot be re-activated once Level 2 (3914).
3. Advancing to Level 3 fires `"When this Class becomes level 3"` -> searches library,
   puts into hand, discards 1 at random (which triggers Level 2 for 2 damage!). -/
#guard
  let g0 := addToLibraryTop (addToHand (addPermanent (addPermanent (addPermanent
    (everyColor tmtMain ⟨0⟩ 8) coolButRude ⟨0⟩ ⟨0⟩) coolButRude ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let classes := g0.battlefield.filter (·.name == "Cool but Rude")
  let c1 := classes[0]!
  let c2 := classes[1]!
  let startsAt1 := c1.status.classLevel == 1 && c2.status.classLevel == 1
  -- Advance c1 to Level 2: uses the stack!
  let gLvl2Stack := activateId g0 c1.id 0
  let usesStack := gLvl2Stack.stack.size == 1 && (gLvl2Stack.object! c1.id).status.classLevel == 1
  let gLvl2 := Idle.settle gLvl2Stack 40
  let independentLevels :=
    (gLvl2.object! c1.id).status.classLevel == 2 && (gLvl2.object! c2.id).status.classLevel == 1
  -- Cannot re-activate Level 2 on c1 once already Level 2 (3914)
  let cantRelevel2 := isErr (gLvl2.apply ⟨0⟩ (.activate c1.id 0))
  -- Advance c1 to Level 3: triggers "When this Class becomes level 3" -> search library + random discard -> triggers Level 2 (2 damage!)
  let gLvl3 := Idle.settle (activateId gLvl2 c1.id 1) 60
  let isLvl3 := (gLvl3.object! c1.id).status.classLevel == 3
  let lvl3Dealt2 := life gLvl3 ⟨1⟩ == 18
  startsAt1 && usesStack && independentLevels && cantRelevel2 && isLvl3 && lvl3Dealt2

/- `Does Machines` (3919–3924) & `Donatello, Mutant Mechanic` (3928):
Animating an attached Equipment (`Skateboard`) with `Donatello, Mutant Mechanic`
puts 3 +1/+1 counters on it, makes it a 0/0 Robot artifact creature (so 3/3 with counters),
retains its abilities (3928), unattaches it from its host (3922), and animating a
Vehicle (`Turtle Blimp`) sets its base P/T to 0/0 (3921). -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (everyColor tmtMain ⟨0⟩ 6) donatelloMutantMechanic ⟨0⟩ ⟨0⟩)
    skateboard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) turtleBlimp ⟨0⟩ ⟨0⟩
  let g1 := equip g0 "Skateboard" "Grizzly Bears"
  let sb := namedPermanent g1 "Skateboard"
  let attachedBefore := sb.attachedTo.isSome
  let don := namedPermanent g1 "Donatello, Mutant Mechanic"
  let g2 := Idle.settle (activateId g1 don.id 0 [.target (.permanent sb.id)]) 40
  let sb2 := namedPermanent g2 "Skateboard"
  let animatedOk :=
    g2.isCreature sb2 && g2.isArtifact sb2 &&
    (g2.currentSubtypes sb2).contains .robot &&
    (g2.currentSubtypes sb2).contains .equipment &&
    sb2.status.plusOnePlusOne == 3 &&
    g2.power sb2 == 3 && g2.toughness sb2 == 3 &&
    sb2.attachedTo.isNone &&
    !(g2.activatedAbilitiesOf sb2).isEmpty
  -- Untap Donatello and animate Turtle Blimp (Vehicle 3/4 -> becomes 0/0 with 3 +1/+1 counters = 3/3)
  let g3 := setTapped g2 don.id false
  let blimp := namedPermanent g3 "Turtle Blimp"
  let g4 := Idle.settle (activateId g3 don.id 0 [.target (.permanent blimp.id)]) 40
  let blimp2 := namedPermanent g4 "Turtle Blimp"
  let vehicleAnimOk :=
    g4.isCreature blimp2 && g4.power blimp2 == 3 && g4.toughness blimp2 == 3 &&
    g4.hasKeyword blimp2 (· == Keyword.flying)  -- retained flying!
  attachedBefore && animatedOk && vehicleAnimOk

/- `Leader's Talent` Level 3 (3950): cast trigger resolves BEFORE the spell and even if countered! -/
#guard
  let cs : CardDef := fromOracle ["Test Counter", "{U}", "Instant", "Counter target spell."]
  let g0 := addPermanent (addPermanent
    (everyColor (everyColor (addToHand (addToHand tmtMain grizzlyBears ⟨0⟩) cs ⟨1⟩) ⟨0⟩ 8) ⟨1⟩ 4)
    leadersTalent ⟨0⟩ ⟨0⟩) squirrelanoids ⟨0⟩ ⟨0⟩
  let lt := namedPermanent g0 "Leader's Talent"
  let g1 := Idle.settle (activateId g0 lt.id 0) 40
  let g2 := Idle.settle (activateId g1 lt.id 1) 40
  let bearC := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.cast bearC.id)) ⟨0⟩ .pay
  -- Stack has [Grizzly Bears (bottom), Leader's Talent L3 trigger (top)]
  let bearStackId := g3.stack[0]!.objectId
  -- Opponent counters Grizzly Bears while L3 trigger is still on the stack
  let g4 := mustApply g3 ⟨0⟩ .pass
  let csCard := handCardNamed g4 ⟨1⟩ "Test Counter"
  let g5 := mustApply (proposeTargeted g4 ⟨1⟩ csCard.id (.card bearStackId)) ⟨1⟩ .pay
  let g6 := Idle.settle g5 40
  -- Grizzly Bears was countered, yet Squirrelanoids STILL got its +1/+1 counter from Leader's Talent L3!
  !onBattlefield g6 "Grizzly Bears" && counters g6 "Squirrelanoids" == 1

/-! ## 3915–3916 — Mutagen tokens (`Crustacean Commando`, `Ooze Spill`) -/

#guard
  let g0 := everyColor (addToHand tmtMain crustaceanCommando ⟨0⟩) ⟨0⟩ 6
  let cc := handCardNamed g0 ⟨0⟩ "Crustacean Commando"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay) 40
  let mut? := g1.battlefield.find? (·.name == "Mutagen")
  let mutagenOk := match mut? with
    | none => false
    | some m =>
      g1.isArtifact m && !g1.isCreature m &&
      (g1.currentSubtypes m).contains .mutagen &&
      g1.colors m == {} &&
      (let ccPerm := namedPermanent g1 "Crustacean Commando"
       let g2 := Idle.settle (activateId g1 m.id 0 [.target (.permanent ccPerm.id)]) 40
       !onBattlefield g2 "Mutagen" && counters g2 "Crustacean Commando" == 1)
  -- Ruling 3916: Ooze Spill fizzling creates NO Mutagen token
  let gS0 := everyColor (addToHand (addToHand (addToHand tmtMain shock ⟨0⟩)
    oozeSpill ⟨0⟩) (fromOracle ["Test Counter", "{U}", "Instant", "Counter target spell."]) ⟨0⟩) ⟨0⟩ 8
  let sh := handCardNamed gS0 ⟨0⟩ "Shock"
  let gS1 := mustApply (proposeTargeted gS0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let shStack := gS1.stack.back!.objectId
  let os := handCardNamed gS1 ⟨0⟩ "Ooze Spill"
  let gS2 := mustApply (proposeTargeted gS1 ⟨0⟩ os.id (.card shStack)) ⟨0⟩ .pay
  let tc := handCardNamed gS2 ⟨0⟩ "Test Counter"
  let gS3 := mustApply (proposeTargeted gS2 ⟨0⟩ tc.id (.card shStack)) ⟨0⟩ .pay
  let gS4 := Idle.settle gS3 40
  mutagenOk && !onBattlefield gS4 "Mutagen"

/-! ## 3917, 438, 510 — Sneak timing, entering attacking without attack triggers, sorcery Sneak -/

#guard
  let attackWatcher : CardDef :=
    fromOracle ["Attack Watcher", "{1}{W}", "Enchantment",
      "Whenever a creature you control attacks, you gain 5 life."]
  let g0 := addPermanent (addPermanent
    (everyColor (addToHand (addToHand tmtMain leonardoBigBrother ⟨0⟩)
      donatellosTechnique ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨0⟩ ⟨0⟩) attackWatcher ⟨0⟩ ⟨0⟩
  -- Rejected during main phase (3917)
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let leo0 := handCardNamed g0 ⟨0⟩ "Leonardo, Big Brother"
  let rejectedMain := isErr (g0.apply ⟨0⟩ (.castWithSneak leo0.id bears0.id))
  -- Attack with Grizzly Bears (triggers Attack Watcher once: life 20 -> 25), unblocked -> declare blockers step
  let gDB := everyColor (advanceToDeclareBlockersUnblocked g0 #["Grizzly Bears"]) ⟨0⟩ 6
  let lifeAfterAttack := life gDB ⟨0⟩
  let bearsDB := namedPermanent gDB "Grizzly Bears"
  let leoDB := handCardNamed gDB ⟨0⟩ "Leonardo, Big Brother"
  let gSnk := Idle.settle (mustApply (mustApply gDB ⟨0⟩ (.castWithSneak leoDB.id bearsDB.id)) ⟨0⟩ .pay) 40
  let leoBf := namedPermanent gSnk "Leonardo, Big Brother"
  let leoEnteredAttacking :=
    leoBf.status.tapped && leoBf.status.attacking &&
    inHand gSnk ⟨0⟩ "Grizzly Bears" &&
    -- Ruling 438: Attack Watcher did NOT trigger a second time!
    life gSnk ⟨0⟩ == 25
  -- Also test Sneak on Sorcery (`Donatello's Technique`, returning Leonardo during declare blockers!)
  let dt := handCardNamed gSnk ⟨0⟩ "Donatello's Technique"
  let gDt := Idle.settle (mustApply (mustApply gSnk ⟨0⟩ (.castWithSneak dt.id leoBf.id)) ⟨0⟩ .pay) 40
  let sorcerySneakOk := inHand gDt ⟨0⟩ "Leonardo, Big Brother" && handSize gDt ⟨0⟩ == 4  -- Bears + Leo + 2 drawn
  rejectedMain && lifeAfterAttack == 25 && leoEnteredAttacking && sorcerySneakOk

/-! ## 3918, 3938, 159 — `Dimensional Exile` & `Henchbots` (LTB before ETB resolves) -/

#guard
  let nat : CardDef := fromOracle ["Shatter Test", "{R}", "Instant", "Destroy target artifact."]
  let g0 := addPermanent (everyColor (addToHand (addToHand tmtMain henchbots ⟨0⟩) nat ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := tapped g0 "Grizzly Bears"
  let hb := handCardNamed g1 ⟨0⟩ "Henchbots"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast hb.id)) ⟨0⟩ .pay
  -- Resolve Henchbots -> ETB trigger goes on stack targeting tapped Grizzly Bears
  let g3 := passBoth g2
  let bears := namedPermanent g3 "Grizzly Bears"
  let g4 := mustApply g3 ⟨0⟩ (.target (.permanent bears.id))
  -- Destroy Henchbots BEFORE its ETB trigger resolves!
  let hbPerm := namedPermanent g4 "Henchbots"
  let shat := handCardNamed g4 ⟨0⟩ "Shatter Test"
  let g5 := mustApply (proposeTargeted g4 ⟨0⟩ shat.id (.permanent hbPerm.id)) ⟨0⟩ .pay
  let g6 := Idle.settle g5 40
  -- Grizzly Bears was NEVER exiled because Henchbots left before resolution (3938)!
  !onBattlefield g6 "Henchbots" && onBattlefield g6 "Grizzly Bears" && !inExile g6 "Grizzly Bears"

/-! ## 3926–3927, 3949 — `Don & Raph, Hard Science` & `Krang, Master Mind` -/

#guard
  -- Attack twice in the same turn with Don & Raph + Raph & Leo (extra combat!),
  -- holding 2 artifacts -> next noncreature spell costs {4} less (2 x 2 artifacts)!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withBlueMana (addToHand tmtMain (fromOracle ["Test 5U", "{5}{U}", "Sorcery", "Draw a card."]) ⟨0⟩) ⟨0⟩ 2)
    donAndRaphHardScience ⟨0⟩ ⟨0⟩) raphAndLeoSiblingRivals ⟨0⟩ ⟨0⟩)
    skateboard ⟨0⟩ ⟨0⟩) omniCheesePizza ⟨0⟩ ⟨0⟩
  -- Combat 1: attack with Don & Raph + Raph & Leo, untap both with Raph & Leo!
  let gC1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let dr := namedPermanent gC1 "Don & Raph, Hard Science"
  let rl := namedPermanent gC1 "Raph & Leo, Sibling Rivals"
  let gC1a := mustApply gC1 ⟨0⟩ (.declareAttackers #[dr.id, rl.id])
  -- Order triggers if needed, then target both dr and rl with Raph & Leo's trigger
  let gC1Ord := match gC1a.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gC1a ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gC1a
  let gC1Tgt := match gC1Ord.pending with
    | .chooseTargets ⟨0⟩ => mustApply gC1Ord ⟨0⟩ (.targets #[.permanent dr.id, .permanent rl.id])
    | _ => gC1Ord
  let gC1Res := Idle.settle gC1Tgt 40
  let gC1DB := mustApply (skipToPending gC1Res .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  -- Advance to SECOND combat phase (extra combat from Raph & Leo!)
  let gC2 := passBoth (skipTo gC1DB .beginningOfCombat 80)
  let gC2a := mustApply gC2 ⟨0⟩ (.declareAttackers #[dr.id])
  let gC2DB := mustApply (skipToPending (Idle.settle gC2a 40) .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gPost := Idle.settle (skipTo gC2DB .postcombatMain 80) 40
  -- Cast {5}{U} sorcery with only {U}{U} in pool (2 artifacts x 2 affinity = {4} reduction -> total cost {1}{U}!)
  let spell := handCardNamed gPost ⟨0⟩ "Test 5U"
  let gCast := Idle.settle (mustApply (mustApply gPost ⟨0⟩ (.cast spell.id)) ⟨0⟩ .pay) 40
  -- Krang, Master Mind intervening-if (3949): 4 cards in hand -> does NOT trigger; 2 cards -> draws 2!
  let gK4 := addToHand (addToHand (addToHand (addToHand (addToHand
    (everyColor tmtMain ⟨0⟩ 10) krangMasterMind ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩
  let kr4 := handCardNamed gK4 ⟨0⟩ "Krang, Master Mind"
  let gK4Res := Idle.settle (mustApply (mustApply gK4 ⟨0⟩ (.cast kr4.id)) ⟨0⟩ .pay) 40
  let gK2 := addToHand (addToHand (addToHand
    (everyColor tmtMain ⟨0⟩ 10) krangMasterMind ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩
  let kr2 := handCardNamed gK2 ⟨0⟩ "Krang, Master Mind"
  let gK2Res := Idle.settle (mustApply (mustApply gK2 ⟨0⟩ (.cast kr2.id)) ⟨0⟩ .pay) 40
  handSize gCast ⟨0⟩ == 1 && handSize gK4Res ⟨0⟩ == 4 && handSize gK2Res ⟨0⟩ == 4

/-! ## 3929, 3932 — Intervening-if (`Donatello, Turtle Techie`, Disappear: `Foot Mystic`, `Putrid Pals`) -/

#guard
  -- Donatello, Turtle Techie without artifact: no draw
  let gNoArt := everyColor (addToHand tmtMain donatelloTurtleTechie ⟨0⟩) ⟨0⟩ 6
  let d0 := handCardNamed gNoArt ⟨0⟩ "Donatello, Turtle Techie"
  let gNoArtRes := Idle.settle (mustApply (mustApply gNoArt ⟨0⟩ (.cast d0.id)) ⟨0⟩ .pay) 40
  -- Donatello, Turtle Techie with artifact: draws 1
  let gWithArt := addPermanent (everyColor (addToHand tmtMain donatelloTurtleTechie ⟨0⟩) ⟨0⟩ 6)
    skateboard ⟨0⟩ ⟨0⟩
  let d1 := handCardNamed gWithArt ⟨0⟩ "Donatello, Turtle Techie"
  let gWithArtRes := Idle.settle (mustApply (mustApply gWithArt ⟨0⟩ (.cast d1.id)) ⟨0⟩ .pay) 40
  -- Disappear (`Foot Mystic` + `Putrid Pals`): nothing left -> no Ninja token, 0 counters;
  -- after a permanent leaves -> creates 1/1 Ninja token and Putrid Pals enters with 2 +1/+1 counters!
  let gDis0 := everyColor (addToHand tmtMain footMystic ⟨0⟩) ⟨0⟩ 6
  let fm0 := handCardNamed gDis0 ⟨0⟩ "Foot Mystic"
  let gDis0Res := Idle.settle (mustApply (mustApply gDis0 ⟨0⟩ (.cast fm0.id)) ⟨0⟩ .pay) 40
  let gDis1 := addPermanent (everyColor (addToHand (addToHand (addToHand tmtMain shock ⟨0⟩)
    footMystic ⟨0⟩) putridPals ⟨0⟩) ⟨0⟩ 10) squirrelanoids ⟨0⟩ ⟨0⟩
  let sq := namedPermanent gDis1 "Squirrelanoids"
  let sh := handCardNamed gDis1 ⟨0⟩ "Shock"
  let gDis1a := Idle.settle (mustApply (proposeTargeted gDis1 ⟨0⟩ sh.id (.permanent sq.id)) ⟨0⟩ .pay) 40
  let fm1 := handCardNamed gDis1a ⟨0⟩ "Foot Mystic"
  let gDis1b := Idle.settle (mustApply (mustApply gDis1a ⟨0⟩ (.cast fm1.id)) ⟨0⟩ .pay) 40
  let pp1 := handCardNamed gDis1b ⟨0⟩ "Putrid Pals"
  let gDis1c := Idle.settle (mustApply (mustApply gDis1b ⟨0⟩ (.cast pp1.id)) ⟨0⟩ .pay) 40
  handSize gNoArtRes ⟨0⟩ == 0 && handSize gWithArtRes ⟨0⟩ == 1 &&
    !onBattlefield gDis0Res "Ninja" &&
    onBattlefield gDis1c "Ninja" && counters gDis1c "Putrid Pals" == 2

/-! ## 3930–3931 — `Escape Tunnel` (power checked on resolution vs. after resolution) -/

#guard
  let g0 := addPermanent (addPermanent
    (withGreenMana (addToHand tmtMain giantGrowth ⟨0⟩) ⟨0⟩ 4)
    escapeTunnel ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let et := namedPermanent g0 "Escape Tunnel"
  -- Activate Escape Tunnel targeting Grizzly Bears (2/2), let resolve, THEN Giant Growth to 5/5 -> still unblockable!
  let g1 := Idle.settle (activateId g0 et.id 1 [.target (.permanent bears.id)]) 40
  let gg := handCardNamed g1 ⟨0⟩ "Giant Growth"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ gg.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  let g3 := addPermanent g2 hillGiant ⟨1⟩ ⟨1⟩
  let g4 := passBoth (skipTo g3 .beginningOfCombat 80)
  let g5 := mustApply g4 ⟨0⟩ (.declareAttackers #[bears.id])
  let g6 := skipToPending g5 .declareBlockers 80
  let giant := namedPermanent g6 "Hill Giant"
  g2.power (namedPermanent g2 "Grizzly Bears") == 5 &&
    isErr (g6.apply ⟨1⟩ (.declareBlockers #[(giant.id, bears.id)]))

/-! ## 3933–3934 — `Fugitive Droid` (countering multi-target spell targeting your permanent) -/

#guard
  let dualPing : CardDef :=
    fromOracle ["Dual Ping", "{1}{R}", "Instant",
      "Dual Ping deals 1 damage to each of two target creatures."]
  let g0 := addPermanent (addPermanent (addPermanent
    (everyColor (everyColor (addToHand tmtMain dualPing ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4)
    fugitiveDroid ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := mustApply g0 ⟨0⟩ .pass
  let dp := handCardNamed g1 ⟨1⟩ "Dual Ping"
  let bears := namedPermanent g1 "Grizzly Bears"
  let giant := namedPermanent g1 "Hill Giant"
  let g2 := mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast dp.id))
    ⟨1⟩ (.targets #[.permanent bears.id, .permanent giant.id])) ⟨1⟩ .pay
  let dpStack := g2.stack.back!.objectId
  let g3 := mustApply g2 ⟨1⟩ .pass
  let droid := namedPermanent g3 "Fugitive Droid"
  let g4 := Idle.settle (activateId g3 droid.id 0 [.target (.card dpStack)]) 40
  -- Dual Ping was countered!
  !onBattlefield g4 "Fugitive Droid" &&
    (namedPermanent g4 "Grizzly Bears").status.damage == 0 &&
    (namedPermanent g4 "Hill Giant").status.damage == 0

/-! ## 3935, 3951 — Reflexive triggers (`General Traag, Heart of Stone`, `Leatherhead, Swamp Stalker`) -/

#guard
  let g0 := addPermanent (addPermanent (everyColor (addToHand tmtMain generalTraagHeartOfStone ⟨0⟩) ⟨0⟩ 8)
    skateboard ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let traag := handCardNamed g0 ⟨0⟩ "General Traag, Heart of Stone"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast traag.id)) ⟨0⟩ .pay
  -- Resolve Traag -> ETB trigger goes on stack WITHOUT choosing a target yet!
  let g2 := passBoth g1
  let noTargetAtTrigger := g2.pending == .none && g2.stack.size == 1
  -- Resolve ETB trigger -> choose to sacrifice Skateboard -> reflexive trigger asks for target!
  let g3 := passBoth g2
  let sb := namedPermanent g3 "Skateboard"
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[sb.id])
  let giant := namedPermanent g4 "Hill Giant"
  let askedForReflexiveTarget := g4.pending == .chooseTargets ⟨0⟩
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.target (.permanent giant.id))) 40
  noTargetAtTrigger && askedForReflexiveTarget &&
    !onBattlefield g5 "Skateboard" && !onBattlefield g5 "Hill Giant"

/-! ## 3936 — `Groundchuck & Dirtbag` (triggered mana ability doesn't use the stack) -/

#guard
  let g0 := addPermanent (addPermanent tmtMain groundchuckAndDirtbag ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let f := namedPermanent g0 "Forest"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana f.id (.colored .green))
  -- Stack stays empty AND player immediately has 2 green mana!
  g1.stack.isEmpty && (g1.player ⟨0⟩).manaPool.green == 2

/-! ## 3939–3942 — `Improvised Arsenal` (LKI copy after leaving battlefield) -/

#guard
  let shat : CardDef := fromOracle ["Test Shatter", "{R}", "Instant", "Destroy target artifact."]
  let g0 := addPermanent (everyColor (addToHand tmtMain shat ⟨0⟩) ⟨0⟩ 8) improvisedArsenal ⟨0⟩ ⟨0⟩
  let ia := namedPermanent g0 "Improvised Arsenal"
  let g1 := activateId g0 ia.id 0  -- {4}{R}: create token copy
  -- Destroy Improvised Arsenal BEFORE copy ability resolves
  let sh := handCardNamed g1 ⟨0⟩ "Test Shatter"
  let g2 := mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.permanent ia.id)) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  -- Token copy STILL created using LKI (3939), AND can create a copy of itself (3941)!
  let tok? := g3.battlefield.find? (fun o => o.name == "Improvised Arsenal" && o.printed.isToken)
  match tok? with
  | none => false
  | some t =>
    let g4 := Idle.settle (activateId g3 t.id 0) 40
    (g4.battlefield.filter (·.name == "Improvised Arsenal")).size == 2

/-! ## 3943–3944 — `Kitsune, Dragon's Daughter` (exchange control preserves Aura control & fizzles) -/

#guard
  let aura : CardDef := fromOracle ["Test Blessing", "{W}", "Enchantment — Aura",
    "Enchant creature", "Enchanted creature gets +1/+1."]
  let g0 := addPermanent (addPermanent (everyColor (addToHand tmtMain kitsuneDragonsDaughter ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := addAttachedAura g0 aura (namedPermanent g0 "Hill Giant") ⟨1⟩ ⟨1⟩
  let kit := handCardNamed g1 ⟨0⟩ "Kitsune, Dragon's Daughter"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast kit.id)) ⟨0⟩ .pay)
  let bears := namedPermanent g2 "Grizzly Bears"
  let giant := namedPermanent g2 "Hill Giant"
  let gT := mustApply g2 ⟨0⟩ (.targets #[.permanent bears.id, .permanent giant.id])
  let gR := passBoth gT
  let g3Opt := match gR.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => Idle.settle (mustApply gR ⟨0⟩ .accept) 40
    | _ => Idle.settle gR 40
  let bearsAfter := namedPermanent g3Opt "Grizzly Bears"
  let giantAfter := namedPermanent g3Opt "Hill Giant"
  let auraAfter := namedPermanent g3Opt "Test Blessing"
  -- Bears moved to opp, Giant moved to me, but Test Blessing STILL controlled by opp (3943)!
  g3Opt.controllerOf bearsAfter == some ⟨1⟩ &&
    g3Opt.controllerOf giantAfter == some ⟨0⟩ &&
    g3Opt.controllerOf auraAfter == some ⟨1⟩

/-! ## 3945–3946 — `Koya, Death from Above` (delayed end-step trigger persists after Koya leaves; you may pay `{3}{B}`) -/

#guard
  let g0 := addPermanent (everyColor (addToHand (addToHand tmtMain koyaDeathFromAbove ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears0.id .plusOnePlusOne 2
  let koya := handCardNamed g1 ⟨0⟩ "Koya, Death from Above"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast koya.id)) ⟨0⟩ .pay)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears0.id))) 40
  let exiledOk := inExile g3 "Grizzly Bears" && !onBattlefield g3 "Grizzly Bears"
  -- Kill Koya with Shock BEFORE the end step (3946)!
  let koyaPerm := namedPermanent g3 "Koya, Death from Above"
  let sh := handCardNamed g3 ⟨0⟩ "Shock"
  let g4 := Idle.settle (mustApply (proposeTargeted g3 ⟨0⟩ sh.id (.permanent koyaPerm.id)) ⟨0⟩ .pay) 40
  let koyaDead := !onBattlefield g4 "Koya, Death from Above"
  -- Advance to end step: delayed trigger STILL fires!
  let gEnd := passBoth (skipTo g4 .end 80)
  -- Branch A: Koya's controller declines paying {3}{B} -> Grizzly Bears returns with 0 counters (3945)!
  let gDecline := Idle.settle (mustApply gEnd ⟨0⟩ .decline) 40
  let returnedClean :=
    onBattlefield gDecline "Grizzly Bears" &&
    (namedPermanent gDecline "Grizzly Bears").controller == some ⟨1⟩ &&
    counters gDecline "Grizzly Bears" == 0
  -- Branch B: Koya's controller pays {3}{B} -> Grizzly Bears stays exiled permanently!
  let gPay := Idle.settle (mustApply (everyColor gEnd ⟨0⟩ 6) ⟨0⟩ .payGeneric) 40
  let stayedExiled := !onBattlefield gPay "Grizzly Bears" && inExile gPay "Grizzly Bears"
  exiledOk && koyaDead && returnedClean && stayedExiled

/-! ## 3947–3948, 153 — `Krang & Shredder` (linked exile + free Disappear cast with X = 0) -/

#guard
  -- Put a land on top of opp's library above a creature card (`Grizzly Bears`), cast Krang & Shredder
  -- (exiles Mountain then Grizzly Bears, linking both), kill our Squirrelanoids so Disappear triggers at end step,
  -- cast Grizzly Bears from exile for free during resolution!
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent
    (everyColor (addToHand (addToHand tmtMain krangAndShredder ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 8)
    squirrelanoids ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩) mountain ⟨1⟩
  let ks := handCardNamed g0 ⟨0⟩ "Krang & Shredder"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ks.id)) ⟨0⟩ .pay) 40
  let exiledBoth := inExile g1 "Mountain" && inExile g1 "Grizzly Bears"
  let sq := namedPermanent g1 "Squirrelanoids"
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.permanent sq.id)) ⟨0⟩ .pay) 40
  let gEnd := passBoth (skipTo g2 .end 80)
  let castFreeOk := match gEnd.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      match spec.eligible.find? (fun id => (gEnd.findObject? id).any (·.name == "Grizzly Bears")) with
      | none => false
      | some bid =>
        let gCast := Idle.settle (mustApply gEnd ⟨0⟩ (.cast bid)) 40
        onBattlefield gCast "Grizzly Bears" && (namedPermanent gCast "Grizzly Bears").controller == some ⟨0⟩
    | _ => false
  exiledBoth && castFreeOk

/-! ## 3952–3956 — `Leonardo, Cutting Edge` (separate lifelink triggers; lethal damage before counter) -/

#guard
  -- Two lifelink creatures (`Leonardo, Cutting Edge` + `Foot Mystic`) dealing combat damage -> 2 triggers -> 2 +1/+1 counters
  let g0 := addPermanent (addPermanent tmtMain leonardoCuttingEdge ⟨0⟩ ⟨0⟩) footMystic ⟨0⟩ ⟨0⟩
  let g1 := attackThen g0 #["Leonardo, Cutting Edge", "Foot Mystic"] #[]
  let twoTriggers := counters g1 "Leonardo, Cutting Edge" == 2 && life g1 ⟨0⟩ == 23
  -- Blocked by Grizzly Bears (2/2): Leonardo (1/1 lifelink) deals 1 damage & takes 2 lethal damage simultaneously -> dies before counter!
  let g2 := addPermanent (addPermanent tmtMain leonardoCuttingEdge ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g3 := attackThen g2 #["Leonardo, Cutting Edge"] #[("Grizzly Bears", "Leonardo, Cutting Edge")]
  let diedDespiteLifelink := !onBattlefield g3 "Leonardo, Cutting Edge" && life g3 ⟨0⟩ == 21
  twoTriggers && diedDespiteLifelink

/-! ## 3957, 383–387 — `Leonardo, Sewer Samurai` (graveyard cast P/T ≤ 1 + finality counter) -/

#guard
  let unsummon : CardDef := fromOracle ["Test Bounce", "{U}", "Instant", "Return target creature to its owner's hand."]
  let g0 := addToGraveyard (addToGraveyard (addPermanent
    (everyColor (addToHand (addToHand tmtMain shock ⟨0⟩) unsummon ⟨0⟩) ⟨0⟩ 8)
    leonardoSewerSamurai ⟨0⟩ ⟨0⟩) squirrelanoids ⟨0⟩) grizzlyBears ⟨0⟩
  -- Grizzly Bears (2/2) cannot be cast via Leonardo; Squirrelanoids (1/1, power/toughness ≤ 1) CAN!
  let bearGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let sqGy := namedGraveyardCard g0 ⟨0⟩ "Squirrelanoids"
  let bearsRejected := isErr (g0.apply ⟨0⟩ (.cast bearGy.id))
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sqGy.id)) ⟨0⟩ .pay) 40
  let sqBf := namedPermanent g1 "Squirrelanoids"
  let hasFinality := sqBf.status.counterCount .finality == 1
  -- Branch A: Shock kills Squirrelanoids -> exiled instead of graveyard (finality counter)!
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let gDead := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.permanent sqBf.id)) ⟨0⟩ .pay) 40
  let exiledOnDeath := inExile gDead "Squirrelanoids" && !inGraveyard gDead ⟨0⟩ "Squirrelanoids"
  -- Branch B: Bounce Squirrelanoids to hand -> goes to hand normally (384)!
  let ub := handCardNamed g1 ⟨0⟩ "Test Bounce"
  let gBounced := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ ub.id (.permanent sqBf.id)) ⟨0⟩ .pay) 40
  let bouncedToHand := inHand gBounced ⟨0⟩ "Squirrelanoids" && !inExile gBounced "Squirrelanoids"
  bearsRejected && hasFinality && exiledOnDeath && bouncedToHand

/-! ## 3958, 3965 — `Lessons from Life` & `Michelangelo, Improviser` (land put ignores land limit; simultaneous creature+land) -/

#guard
  -- Already played a land this turn; Michelangelo deals combat damage -> puts BOTH Grizzly Bears AND Forest onto battlefield!
  let g0 := (addPermanent (addToHand (addToHand tmtMain grizzlyBears ⟨0⟩) forest ⟨0⟩)
    michelangeloImproviser ⟨0⟩ ⟨0⟩).recordLandPlayed ⟨0⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[(namedPermanent g1 "Michelangelo, Improviser").id])
  let g3 := mustApply (skipToPending g2 .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  -- Pass through combat damage so Michelangelo's trigger goes on stack and resolves
  let g4 := passBoth (passBoth g3)
  let picks := match g4.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents picks)) 40
  picks.size == 2 && onBattlefield g5 "Grizzly Bears" && onBattlefield g5 "Forest"

/-! ## 3959–3961, 580 — `Lita, Little Orphan Amphibian` (distinct modes; 4th trigger no effect; 2 Litas independent) -/

#guard
  -- Cast a spell that creates 4 creature tokens simultaneously while Lita is on battlefield:
  -- 4 waiting triggers -> order them, choose modes 0, 1, 2; the 4th trigger has no legal mode and is removed!
  let makeFour : CardDef := fromOracle ["Four Tokens", "{1}{W}", "Sorcery",
    "Create four 1/1 white Soldier creature tokens."]
  let g0 := addPermanent (withWhiteMana (addToHand tmtMain makeFour ⟨0⟩) ⟨0⟩ 4)
    litaLittleOrphanAmphibian ⟨0⟩ ⟨0⟩
  let mf := handCardNamed g0 ⟨0⟩ "Four Tokens"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast mf.id)) ⟨0⟩ .pay)
  let gOrd := match g1.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply g1 ⟨0⟩ (.stackTriggers #[0, 1, 2, 3])
    | _ => g1
  let g2 := mustApply gOrd ⟨0⟩ (.chooseMode 0)
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 1)
  let g4 := mustApply g3 ⟨0⟩ (.chooseMode 2)
  let g5 := Idle.settle g4 40
  counters g5 "Lita, Little Orphan Amphibian" == 1 && onBattlefield g5 "Food"

/-! ## 3962, 3963, 3967, 3682 — `Madame Null`, `Manhole Missile`, `Michelangelo, Weirdness to 11` -/

#guard
  -- Madame Null: cast Hill Giant (power 3) -> pay 3 life (20 -> 17) -> gets three +1/+1 counters (6/6)!
  let g0 := addPermanent (everyColor (addToHand tmtMain hillGiant ⟨0⟩) ⟨0⟩ 6)
    madameNullPowerBroker ⟨0⟩ ⟨0⟩
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 40
  let madameOk := life g2 ⟨0⟩ == 17 && counters g2 "Hill Giant" == 3
  -- Manhole Missile (3963): illegal target fizzles -> no tuck, no draw
  let gM0 := addPermanent (everyColor (addToHand (addToHand (addToHand tmtMain manholeMissile ⟨0⟩)
    shock ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 6) squirrelanoids ⟨1⟩ ⟨1⟩
  let sq := namedPermanent gM0 "Squirrelanoids"
  let mm := handCardNamed gM0 ⟨0⟩ "Manhole Missile"
  let gM1 := mustApply (proposeTargeted gM0 ⟨0⟩ mm.id (.permanent sq.id)) ⟨0⟩ .pay
  let sh := handCardNamed gM1 ⟨0⟩ "Shock"
  let gM2 := mustApply (proposeTargeted gM1 ⟨0⟩ sh.id (.permanent sq.id)) ⟨0⟩ .pay
  let gM3 := Idle.settle gM2 40
  let missileFizzled := inHand gM3 ⟨0⟩ "Mountain" && handSize gM3 ⟨0⟩ == 1
  -- Michelangelo, Weirdness to 11 (3967, 3682): Putrid Pals enters with 2 +1/+1 counters -> becomes 3 +1/+1 counters!
  let gW0 := addPermanent (addPermanent (everyColor (addToHand (addToHand tmtMain shock ⟨0⟩)
    putridPals ⟨0⟩) ⟨0⟩ 8) michelangeloWeirdnessTo11 ⟨0⟩ ⟨0⟩) squirrelanoids ⟨0⟩ ⟨0⟩
  let sqW := namedPermanent gW0 "Squirrelanoids"
  let shW := handCardNamed gW0 ⟨0⟩ "Shock"
  let gW1 := Idle.settle (mustApply (proposeTargeted gW0 ⟨0⟩ shW.id (.permanent sqW.id)) ⟨0⟩ .pay) 40
  let ppW := handCardNamed gW1 ⟨0⟩ "Putrid Pals"
  let gW2 := Idle.settle (mustApply (mustApply gW1 ⟨0⟩ (.cast ppW.id)) ⟨0⟩ .pay) 40
  madameOk && missileFizzled && counters gW2 "Putrid Pals" == 3

end Mtg.Engine.TmtRulingTests.Part2

-- Merged from TmtOracleTests3.lean
/-
# Engine behavior for Teenage Mutant Ninja Turtles (TMT) judge rulings (part 3)

Live `Game` checks for official Gatherer TMT Oracle rulings (`3968–4031` and
shared rulings):
- `Mikey & Don, Party Planners` (`3968–3969`, `386`): play lands and cast
  Mutant/Ninja/Turtle spells from top of library (creatures enter with extra
  `+1/+1` counter; non-MNT spells rejected).
- `Mind Transfer Protocol` (`3970–3971`) & `Retro-Mutation` (`3999`): Layer 7b
  overwrite with counters/pumps on top; stripping types & abilities to 0/1 Turtle.
- `Mona Lisa, Science Geek` (`3972`): power-scaled mana ability without stack.
- `Mondo Gecko` (`3973–3974`): becomes only chosen color (losing blue) + hexproof
  from that color; combat damage draws per permanent color.
- `Mouser Mark III` (`3975`): attack restriction checked only on declaration.
- `Mutagen Man, Living Ooze` (`3976`): artifact token activation cost reduced to `{0}`.
- `Ninja Teen` Level 3 (`3977–3978`): grants graveyard creatures `Sneak {3}{B}`
  and allows casting from graveyard via any sneak cost (`{W}` vs `{3}{B}` choice)
  only during declare blockers step on your turn.
- `Nobody` (`3979`), `Northampton Farm` (`3980`), `Novel Nunchaku` (`3981`),
  `Old Hob, Alleycat Blues` (`3982` — surviving end-step destroy does not
  re-trigger next turn), `Pain 101` (`3983`), `Paramecia Coloniex` (`3984`),
  `Party Dude` Level 3 (`3985`), `Pizza Face, Gastromancer` (`3986–3991`),
  `Prehistoric Pet` (`3992`).
- `Raph & Mikey, Troublemakers` (`3993`, `439`), `Raphael's Technique` (`3994`
  — 0-card hand may still discard and draw 7), `Raphael, Most Attitude`
  (`3995–3996` — new object after flicker loses old linked exile),
  `Raphael, Ninja Destroyer` (`3997–3998` — Enrage mana retention, lethal
  damage trigger, single trigger from multiple blockers, `mustBeBlockedIfAble`).
- `Rocksteady, Crash Courser` (`4000` — menace + max-1-blocker = unblockable),
  `Savanti Romero, Time's Exile` (`4002–4003` — counts all counter kinds),
  `Shark Shredder, Killer Clone` (`4004–4005` — first strike reanimation deals
  regular combat damage), `South Wind Avatar` (`4006–4010`), `Splinter, Radical
  Rat` (`4011–4012`, `34`), `Tainted Treats` (`4013`), `Technodrome` (`4014`),
  `Tenderize` (`4015`).
- `The Cloning of Shredder` (`4016–4018`), `The Last Ronin` (`4019`),
  `The Last Ronin's Technique` (`4020–4021`), `The Neutrinos` (`4022–4024`),
  `The Ooze` (`4025` — CR 704.5f/704.5q LKI `+1/+1` counters before `-1 / -1`
  annihilation), `Tokka & Rahzar, Terrible Twos` (`4026–4027`, `416`, `993`),
  `Turncoat Kunoichi` (`4028`), `Turtle Lair` (`4029`), `Turtles Forever`
  (`4030`), and `Turtles in Time` (`4031`).
-/

namespace Mtg.Engine.TmtRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmtMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToDeclareBlockersUnblocked3 (g : Game) (attackers : Array String) : Game :=
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers (attackers.map (fun n => (namedPermanent g n).id)))
  let g := skipToPending g .declareBlockers 80
  mustApply g ⟨1⟩ (.declareBlockers #[])

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

/-! ## 3968–3969, 386 — `Mikey & Don, Party Planners` (play lands & cast M/N/T from library top + `+1/+1`) -/

#guard
  -- Top of library is Forest -> play it; next top is Grizzly Bears (non-MNT) -> rejected;
  -- put Squirrelanoids (Mutant) on top -> cast it, enters with an additional +1/+1 counter!
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addPermanent
    (everyColor tmtMain3 ⟨0⟩ 6) mikeyAndDonPartyPlanners ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩) forest ⟨0⟩) squirrelanoids ⟨0⟩
  -- Top is Squirrelanoids (Mutant) -> cast from top -> enters with +1/+1 counter!
  let topSq := (g0.player ⟨0⟩).library.back!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast topSq)) ⟨0⟩ .pay) 40
  let sqOk := onBattlefield g1 "Squirrelanoids" && counters g1 "Squirrelanoids" == 1
  -- Next top is Forest -> play land from top!
  let topFor := (g1.player ⟨0⟩).library.back!
  let g2 := mustApply g1 ⟨0⟩ (.playLand topFor)
  let landOk := onBattlefield g2 "Forest"
  -- Next top is Grizzly Bears (Bear, not Mutant/Ninja/Turtle) -> casting rejected!
  let topBear := (g2.player ⟨0⟩).library.back!
  let bearRejected := isErr3 (g2.apply ⟨0⟩ (.cast topBear))
  sqOk && landOk && bearRejected

/-! ## 3970–3971, 3999 — `Mind Transfer Protocol` & `Retro-Mutation` (Layer 7b + counters/pumps) -/

#guard
  let g0 := addPermanent (everyColor (addToHand (addToHand tmtMain3 mindTransferProtocol ⟨0⟩)
    retroMutation ⟨0⟩) ⟨0⟩ 8) grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears.id .plusOnePlusOne 2
  -- Cast Mind Transfer Protocol targeting Grizzly Bears -> base 4/5 + two +1/+1 counters = 6/7 artifact creature!
  let mtp := handCardNamed g1 ⟨0⟩ "Mind Transfer Protocol"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ mtp.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  let b2 := namedPermanent g2 "Grizzly Bears"
  let mtpOk := g2.isArtifact b2 && g2.power b2 == 6 && g2.toughness b2 == 7
  -- Cast Retro-Mutation enchanting Grizzly Bears -> overwrites base P/T to 0/1 + two +1/+1 counters = 2/3 Turtle!
  let rm := handCardNamed g2 ⟨0⟩ "Retro-Mutation"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ rm.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  let b3 := namedPermanent g3 "Grizzly Bears"
  let rmOk := g3.power b3 == 2 && g3.toughness b3 == 3 &&
    (g3.currentSubtypes b3).contains .turtle && !(g3.currentSubtypes b3).contains .bear
  mtpOk && rmOk

/-! ## 3972 — `Mona Lisa, Science Geek` (power-scaled mana ability bypasses stack) -/

#guard
  let g0 := addPermanent tmtMain3 monaLisaScienceGeek ⟨0⟩ ⟨0⟩
  let ml := namedPermanent g0 "Mona Lisa, Science Geek"
  let g1 := g0.recordPutCounters ml.id .plusOnePlusOne 2  -- power is now 3
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility ml.id 0 #[.colored .blue, .colored .blue, .colored .blue])
  g2.stack.isEmpty && (g2.player ⟨0⟩).manaPool.blue == 3

/-! ## 3973–3974 — `Mondo Gecko` (becomes ONLY chosen color + hexproof from it; draws per permanent color) -/

#guard
  let g0 := addPermanent (addPermanent (everyColor (addToHand tmtMain3 mountain ⟨0⟩) ⟨0⟩ 6)
    mondoGecko ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let mg := namedPermanent g0 "Mondo Gecko"
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let g1 := activateId g0 mg.id 0
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.discard mtn.id))
  -- Choose Red (option index for Red in chooseColor: White=0, Blue=1, Black=2, Red=3, Green=4)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 3)) 40
  let mg3 := namedPermanent g3 "Mondo Gecko"
  -- Mondo Gecko is now ONLY Red (lost Blue!) and has hexproof from Red!
  let colorChanged :=
    g3.colors mg3 == { red := true } &&
    g3.hasKeyword mg3 (fun k => match k with | .hexproof (some _) => true | _ => false)
  -- Attack with Mondo Gecko (Red) while controlling Grizzly Bears (Green) -> 2 colors -> draws 2 cards!
  let g4 := attackThen g3 #["Mondo Gecko"] #[]
  colorChanged && handSize g4 ⟨0⟩ == 2

/-! ## 3975 — `Mouser Mark III` (attack restriction checked only on declaration) -/

#guard
  let shat : CardDef := fromOracle ["Test Shatter", "{R}", "Instant", "Destroy target artifact."]
  let g0 := addPermanent tmtMain3 mouserMarkIii ⟨0⟩ ⟨0⟩
  -- Alone (no other artifact): cannot attack
  let gC0 := passBoth (skipTo g0 .beginningOfCombat 80)
  let m0 := namedPermanent gC0 "Mouser Mark III"
  let cantAttackAlone := isErr3 (gC0.apply ⟨0⟩ (.declareAttackers #[m0.id]))
  -- With Skateboard: CAN attack; destroying Skateboard during declare attackers leaves Mouser attacking!
  let g1 := addPermanent (addPermanent (addToHand tmtMain3 shat ⟨1⟩) mouserMarkIii ⟨0⟩ ⟨0⟩) skateboard ⟨0⟩ ⟨0⟩
  let gC1 := passBoth (skipTo g1 .beginningOfCombat 80)
  let m1 := namedPermanent gC1 "Mouser Mark III"
  let sb := namedPermanent gC1 "Skateboard"
  let gC2 := mustApply gC1 ⟨0⟩ (.declareAttackers #[m1.id])
  let gC3 := withRedMana (mustApply gC2 ⟨0⟩ .pass) ⟨1⟩ 2
  let sh := handCardNamed gC3 ⟨1⟩ "Test Shatter"
  let gC4 := Idle.settle (mustApply (proposeTargeted gC3 ⟨1⟩ sh.id (.permanent sb.id)) ⟨1⟩ .pay) 40
  let stillAttacking := (namedPermanent gC4 "Mouser Mark III").status.attacking && !onBattlefield gC4 "Skateboard"
  cantAttackAlone && stillAttacking

/-! ## 3976 — `Mutagen Man, Living Ooze` (artifact token activation cost reduced to `{0}`) -/

#guard
  let g0 := everyColor (addToHand tmtMain3 mutagenManLivingOoze ⟨0⟩) ⟨0⟩ 6
  let mm := handCardNamed g0 ⟨0⟩ "Mutagen Man, Living Ooze"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mm.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay) 40
  -- Empty mana pool completely, then activate Mutagen token for {0} (auto-pays without prompting)!
  let gNoMana := { g1 with players := g1.players.map (fun pl => { pl with manaPool := {} }) }
  let mutTok := namedPermanent gNoMana "Mutagen"
  let mmPerm := namedPermanent gNoMana "Mutagen Man, Living Ooze"
  let gAct := mustApply (mustApply gNoMana ⟨0⟩ (.activate mutTok.id 0))
    ⟨0⟩ (.target (.permanent mmPerm.id))
  let gPaid := if gAct.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct ⟨0⟩ .pay else gAct
  let g2 := Idle.settle gPaid 40
  !onBattlefield g2 "Mutagen" && counters g2 "Mutagen Man, Living Ooze" == 1

/-! ## 3977–3978 — `Ninja Teen` Level 3 (graveyard sneak grant + choosing between multiple sneak costs) -/

#guard
  -- Level Ninja Teen to Level 3 with Grizzly Bears on battlefield and BOTH Hill Giant (no printed sneak)
  -- AND Leonardo, Cutting Edge (printed Sneak {W}) in graveyard!
  let g0 := addToGraveyard (addToGraveyard (addPermanent (addPermanent
    (everyColor tmtMain3 ⟨0⟩ 8) ninjaTeen ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩) leonardoCuttingEdge ⟨0⟩
  let nt := namedPermanent g0 "Ninja Teen"
  let g1 := Idle.settle (activateId g0 nt.id 0) 40
  let g2 := Idle.settle (activateId g1 nt.id 1) 40
  -- Main phase graveyard sneak rejected (3977)
  let bears0 := namedPermanent g2 "Grizzly Bears"
  let leoGy0 := namedGraveyardCard g2 ⟨0⟩ "Leonardo, Cutting Edge"
  let rejectedMain := isErr3 (g2.apply ⟨0⟩ (.castWithSneak leoGy0.id bears0.id))
  -- During declare blockers step (unblocked Grizzly Bears), cast Leonardo from graveyard via Sneak!
  -- Leonardo has TWO sneak costs: printed {W} and granted {3}{B} -> engine offers option choice!
  let gDB := everyColor (advanceToDeclareBlockersUnblocked3 g2 #["Grizzly Bears"]) ⟨0⟩ 6
  let bearsDB := namedPermanent gDB "Grizzly Bears"
  let leoGy := namedGraveyardCard gDB ⟨0⟩ "Leonardo, Cutting Edge"
  let gCastLeo := mustApply gDB ⟨0⟩ (.castWithSneak leoGy.id bearsDB.id)
  let offeredSneakChoice := match gCastLeo.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.sneakCost costs)) => costs.size == 2
    | _ => false
  -- Choose option 0 ({W} printed sneak cost) and finish casting!
  let gResLeo := Idle.settle (mustApply (mustApply gCastLeo ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 40
  let leoEntered := onBattlefield gResLeo "Leonardo, Cutting Edge" &&
    (namedPermanent gResLeo "Leonardo, Cutting Edge").status.attacking
  -- Also test Hill Giant (no printed sneak, ONLY granted Sneak {3}{B}) returning attacking Leonardo!
  let giantGy := namedGraveyardCard gResLeo ⟨0⟩ "Hill Giant"
  let leoBf := namedPermanent gResLeo "Leonardo, Cutting Edge"
  let gResGiant := Idle.settle (mustApply (mustApply gResLeo ⟨0⟩ (.castWithSneak giantGy.id leoBf.id)) ⟨0⟩ .pay) 40
  let giantEntered := onBattlefield gResGiant "Hill Giant" &&
    (namedPermanent gResGiant "Hill Giant").status.attacking
  rejectedMain && offeredSneakChoice && leoEntered && giantEntered

/-! ## 3982 — `Old Hob, Alleycat Blues` (indestructible token survives end-step destroy & doesn't re-trigger) -/

#guard
  let g0 := addPermanent tmtMain3 oldHobAlleycatBlues ⟨0⟩ ⟨0⟩
  -- Beginning of combat -> Old Hob creates 2/2 Mutant with haste + end-step destroy delayed trigger
  let gCom := Idle.settle (skipTo g0 .beginningOfCombat 80) 40
  let mutTok := namedPermanent gCom "Mutant"
  let gAtt := mustApply (passBoth gCom) ⟨0⟩ (.declareAttackers #[mutTok.id])
  -- Grant indestructible to attacking Mutant with Old Hob's {1}{W} ability!
  let hob := namedPermanent gAtt "Old Hob, Alleycat Blues"
  let gInd := Idle.settle (activateId gAtt hob.id 0 [.target (.permanent mutTok.id)]) 40
  let gDB := mustApply (skipToPending gInd .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  -- Advance to THIS turn's end step: delayed destroy resolves, Mutant survives due to indestructible!
  let gEnd1 := Idle.settle (skipTo gDB .end 80) 40
  let survivedEnd1 := onBattlefield gEnd1 "Mutant"
  -- Advance to OPPONENT'S end step: delayed trigger does NOT fire again (3982)!
  let gEnd2 := Idle.settle (skipTo (passBoth gEnd1) .end 160) 40
  let stillAliveEnd2 := onBattlefield gEnd2 "Mutant"
  survivedEnd1 && stillAliveEnd2

/-! ## 3994 — `Raphael's Technique` (0-card hand may still choose to discard hand and draw 7) -/

#guard
  -- Player 0 casts Raphael's Technique (last card in hand -> 0 cards left!) and accepts discarding 0-card hand -> draws 7!
  let g0 := everyColor (addToHand tmtMain3 raphaelsTechnique ⟨0⟩) ⟨0⟩ 8
  let rt := handCardNamed g0 ⟨0⟩ "Raphael's Technique"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rt.id)) ⟨0⟩ .pay)
  let zeroBefore := handSize g1 ⟨0⟩ == 0
  let g2 := mustApply g1 ⟨0⟩ .accept   -- player 0 accepts with 0 cards!
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .decline) 40  -- player 1 declines
  zeroBefore && handSize g3 ⟨0⟩ == 7 && handSize g3 ⟨1⟩ == 0

/-! ## 3995–3996 — `Raphael, Most Attitude` (flickering breaks linked exile) -/

#guard
  let g0 := addToLibraryTop (addPermanent
    (everyColor (addToHand (addToHand tmtMain3 squirrelanoids ⟨0⟩) goNinjaGo ⟨0⟩) ⟨0⟩ 8)
    raphaelMostAttitude ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  -- Cast Squirrelanoids -> Alliance triggers -> accept exiling top card (`Grizzly Bears`) linked to Raphael!
  let sq := handCardNamed g0 ⟨0⟩ "Squirrelanoids"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sq.id)) ⟨0⟩ .pay))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 40
  let bearsExiled := inExile g2 "Grizzly Bears"
  -- Flicker Raphael with Go Ninja Go (mode 0) -> Raphael is now a NEW object!
  let gng := handCardNamed g2 ⟨0⟩ "Go Ninja Go"
  let raph0 := namedPermanent g2 "Raphael, Most Attitude"
  let g3 := Idle.settle (mustApply (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast gng.id))
    ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent raph0.id))) ⟨0⟩ .pay) 40
  -- Give new Raphael haste and attack with it -> cannot cast Grizzly Bears exiled by OLD Raphael!
  let raph1 := namedPermanent g3 "Raphael, Most Attitude"
  let g4 := g3.createEffect (.keywordsUntilEot raph1.id #[Keyword.haste])
  let g5 := attackThen g4 #["Raphael, Most Attitude"] #[]
  let bearsExileObj := (g5.objects.find? (fun o => o.zone == .exile && o.name == "Grizzly Bears")).get!
  let cantCastOldExile := isErr3 ((everyColor g5 ⟨0⟩ 6).apply ⟨0⟩ (.cast bearsExileObj.id))
  bearsExiled && cantCastOldExile

/-! ## 3997–3998 — `Raphael, Ninja Destroyer` (mustBeBlockedIfAble + Enrage mana retention + multi-blocker single trigger) -/

#guard
  -- Two 2/2 blockers (Grizzly Bears + Hill Giant): opponent MUST block if able (CR 509.1c),
  -- and blocking with BOTH deals 5 lethal damage simultaneously -> triggers Enrage ONCE adding {R}{R}{R}{R}{R}
  -- that persists into postcombat main phase!
  let g0 := addPermanent (addPermanent (addPermanent tmtMain3 raphaelNinjaDestroyer ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let raph := namedPermanent g1 "Raphael, Ninja Destroyer"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[raph.id])
  let g3 := skipToPending g2 .declareBlockers 80
  -- Declaring NO blockers rejected because Raphael must be blocked if able!
  let emptyBlocksRejected := isErr3 (g3.apply ⟨1⟩ (.declareBlockers #[]))
  -- Block with BOTH Grizzly Bears (2) and Hill Giant (3) = 5 lethal damage simultaneously!
  let bears := namedPermanent g3 "Grizzly Bears"
  let giant := namedPermanent g3 "Hill Giant"
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[(bears.id, raph.id), (giant.id, raph.id)])
  let gPost := Idle.settle (skipTo g4 .postcombatMain 80) 40
  -- Raphael died, Enrage triggered ONCE for 5 red mana, and that {R}{R}{R}{R}{R} stayed in pool into postcombat main!
  emptyBlocksRejected && !onBattlefield gPost "Raphael, Ninja Destroyer" &&
    (gPost.player ⟨0⟩).manaPool.red == 5

/-! ## 4000 — `Rocksteady, Crash Courser` (menace + max-1-blocker = unblockable!) -/

#guard
  -- Bebop grants Rhinos menace; Rocksteady (Rhino) can't be blocked by > 1 creature -> CANNOT be blocked by 1 OR 2!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent tmtMain3
    rocksteadyCrashCourser ⟨0⟩ ⟨0⟩) bebopWarthogWarrior ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let rock := namedPermanent g1 "Rocksteady, Crash Courser"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[rock.id])
  let g3 := skipToPending g2 .declareBlockers 80
  let bears := namedPermanent g3 "Grizzly Bears"
  let giant := namedPermanent g3 "Hill Giant"
  let oneRejected := isErr3 (g3.apply ⟨1⟩ (.declareBlockers #[(bears.id, rock.id)]))
  let twoRejected := isErr3 (g3.apply ⟨1⟩ (.declareBlockers #[(bears.id, rock.id), (giant.id, rock.id)]))
  let noneOk := (g3.apply ⟨1⟩ (.declareBlockers #[])).isOk
  oneRejected && twoRejected && noneOk

/-! ## 4002–4003 — `Savanti Romero, Time's Exile` (counts ALL counter kinds) -/

#guard
  let g0 := addPermanent tmtMain3 savantiRomeroTimesExile ⟨0⟩ ⟨0⟩
  let sr := namedPermanent g0 "Savanti Romero, Time's Exile"
  -- Put 2 charge counters on Savanti; beginning of combat adds 1 +1/+1 counter -> 3 total counters -> draw 3, lose 3 life!
  let g1 := g0.recordPutCounters sr.id .charge 2
  let g2 := Idle.settle (skipTo g1 .beginningOfCombat 80) 40
  counters g2 "Savanti Romero, Time's Exile" == 1 && handSize g2 ⟨0⟩ == 3 && life g2 ⟨0⟩ == 17

/-! ## 4004–4005 — `Shark Shredder, Killer Clone` (first strike reanimates opp creature tapped & attacking -> deals regular combat damage!) -/

#guard
  -- Shark Shredder (4/4 first strike) attacks unblocked while Hill Giant (3/3) is in opp's graveyard:
  -- First strike damage deals 4 (opp 20 -> 16), reanimates Hill Giant under player 0 tapped & attacking opp,
  -- THEN regular combat damage step has Hill Giant deal 3 more damage (opp 16 -> 13)!
  let g0 := addToGraveyard (addPermanent tmtMain3 sharkShredderKillerClone ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 80)
  let ss := namedPermanent g1 "Shark Shredder, Killer Clone"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[ss.id])
  let g3 := mustApply (skipToPending g2 .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  -- Advance into postcombat main, letting default trigger target pick Hill Giant in opp's graveyard
  let gPost := Idle.settle (skipTo g3 .postcombatMain 100) 40
  onBattlefield gPost "Hill Giant" &&
    gPost.controllerOf (namedPermanent gPost "Hill Giant") == some ⟨0⟩ &&
    life gPost ⟨1⟩ == 13

/-! ## 4011–4012, 34 — `Splinter, Radical Rat` (Ninja triggers trigger an additional time) -/

#guard
  -- Splinter, Radical Rat + casting Foot Ninjas (Ninja ETB gain 3 life) -> triggers TWICE -> gain 6 life (20 -> 26)!
  let g0 := addPermanent (everyColor (addToHand tmtMain3 footNinjas ⟨0⟩) ⟨0⟩ 8)
    splinterRadicalRat ⟨0⟩ ⟨0⟩
  let fn := handCardNamed g0 ⟨0⟩ "Foot Ninjas"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast fn.id)) ⟨0⟩ .pay) 60
  life g1 ⟨0⟩ == 26

/-! ## 4016–4018 — `The Cloning of Shredder` (non-legendary Mutant token copy coexists with legendary original) -/

#guard
  let g0 := addToGraveyard (addPermanent (everyColor (addToHand tmtMain3 theCloningOfShredder ⟨0⟩) ⟨0⟩ 8)
    shredderUnrelenting ⟨0⟩ ⟨0⟩) shredderUnrelenting ⟨0⟩
  let cos := handCardNamed g0 ⟨0⟩ "The Cloning of Shredder"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cos.id)) ⟨0⟩ .pay) 60
  let shredders := g1.battlefield.filter (·.name == "Shredder, Unrelenting")
  let tok? := shredders.find? (·.printed.isToken)
  let ch1Ok := shredders.size == 2 && match tok? with
    | none => false
    | some t =>
      !g1.isLegendary t && (g1.currentSubtypes t).contains .mutant && (g1.currentSubtypes t).contains .ninja
  -- Chapter II creates a second non-legendary Mutant copy of the exiled card!
  let g2 := Idle.addSagaLore g1 "The Cloning of Shredder"
  let ch2Ok := (g2.battlefield.filter (·.name == "Shredder, Unrelenting")).size == 3
  ch1Ok && ch2Ok

/-! ## 4019, 4020–4021 — `The Last Ronin` & `The Last Ronin's Technique` -/

#guard
  -- The Last Ronin's Technique cast with Sneak creates 3 tapped attacking 1/1 tokens without attack triggers!
  let attackWatcher : CardDef :=
    fromOracle ["Attack Watcher", "{1}{W}", "Enchantment",
      "Whenever a creature you control attacks, you gain 5 life."]
  let g0 := addPermanent (addPermanent
    (addToHand tmtMain3 theLastRoninsTechnique ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) attackWatcher ⟨0⟩ ⟨0⟩
  let gDB := everyColor (advanceToDeclareBlockersUnblocked3 g0 #["Grizzly Bears"]) ⟨0⟩ 6
  let bears := namedPermanent gDB "Grizzly Bears"
  let lrt := handCardNamed gDB ⟨0⟩ "The Last Ronin's Technique"
  let g1 := Idle.settle (mustApply (mustApply gDB ⟨0⟩ (.castWithSneak lrt.id bears.id)) ⟨0⟩ .pay) 40
  let toks := g1.battlefield.filter (·.name == "Ninja Turtle Spirit")
  toks.size == 3 && toks.all (fun t => t.status.tapped && t.status.attacking) && life g1 ⟨0⟩ == 25

/-! ## 4022–4024 — `The Neutrinos` (immediate flicker returns tapped & attacking, stripping counters, no attack trigger) -/

#guard
  let attackWatcher : CardDef :=
    fromOracle ["Attack Watcher", "{1}{W}", "Enchantment",
      "Whenever a creature you control attacks, you gain 5 life."]
  let g0 := addPermanent (addPermanent (addPermanent tmtMain3 theNeutrinos ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) attackWatcher ⟨0⟩ ⟨0⟩
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears0.id .plusOnePlusOne 2
  let gC := passBoth (skipTo g1 .beginningOfCombat 80)
  let neu := namedPermanent gC "The Neutrinos"
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[neu.id])
  let gOrd := match gAtt.pending with
    | .chooseTriggerToStack ⟨0⟩ => mustApply gAtt ⟨0⟩ (.stackTriggers #[0, 1])
    | _ => gAtt
  let gTgt := match gOrd.pending with
    | .chooseTargets ⟨0⟩ => mustApply gOrd ⟨0⟩ (.target (.permanent bears0.id))
    | _ => gOrd
  let gRes := Idle.settle gTgt 60
  let bearsAfter := namedPermanent gRes "Grizzly Bears"
  -- Bears returned tapped & attacking, counters stripped (4023), Alliance gave Neutrinos +1/+0,
  -- and Attack Watcher triggered ONLY ONCE (for Neutrinos, NOT for Bears entering attacking, 4022)!
  bearsAfter.status.tapped && bearsAfter.status.attacking &&
    bearsAfter.status.plusOnePlusOne == 0 &&
    gRes.power (namedPermanent gRes "The Neutrinos") == 3 &&
    life gRes ⟨0⟩ == 25

/-! ## 4025 — `The Ooze` (CR 704.5f/704.5q simultaneous `+1/+1` and `-1 / -1` LKI counter count) -/

#guard
  -- Creature (Grizzly Bears 2/2) with three +1/+1 counters gets four -1/-1 counters simultaneously ->
  -- dies to 0 toughness? No: 2+3-4 = 1, so use a 1/1 (`Squirrelanoids`) with three +1/+1 counters getting four -1/-1 counters!
  -- Effective toughness = 1 + 3 - 4 = 0 -> dies simultaneously with counter annihilation, LKI sees 3 +1/+1 counters -> 3 Mutagen tokens!
  let putFourMinus : CardDef :=
    fromOracle ["Four Minus", "{B}", "Instant", "Put four -1/-1 counters on target creature."]
  let g0 := addPermanent (addPermanent (withBlackMana (addToHand tmtMain3 putFourMinus ⟨0⟩) ⟨0⟩ 2)
    theOoze ⟨0⟩ ⟨0⟩) squirrelanoids ⟨0⟩ ⟨0⟩
  let sq := namedPermanent g0 "Squirrelanoids"
  let g1 := g0.recordPutCounters sq.id .plusOnePlusOne 3
  let fm := handCardNamed g1 ⟨0⟩ "Four Minus"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ fm.id (.permanent sq.id)) ⟨0⟩ .pay) 40
  !onBattlefield g2 "Squirrelanoids" && (g2.battlefield.filter (·.name == "Mutagen")).size == 3

/-! ## 4026–4027, 416, 993 — `Tokka & Rahzar, Terrible Twos` (uncounterable + deals 3 when mana spent < MV even if countered) -/

#guard
  -- Player 1 casts Saved by the Shell ({1}{G}, MV 2) for {G} (1 mana spent < 2 MV because opp controls a Turtle!)
  -- -> Tokka & Rahzar triggers and deals 3 damage to player 1!
  let g0 := addPermanent (addPermanent (withGreenMana (addToHand tmtMain3 savedByTheShell ⟨1⟩) ⟨1⟩ 2)
    tokkaAndRahzarTerribleTwos ⟨0⟩ ⟨0⟩) leonardoCuttingEdge ⟨1⟩ ⟨1⟩
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sbs := handCardNamed g1 ⟨1⟩ "Saved by the Shell"
  let leo := namedPermanent g1 "Leonardo, Cutting Edge"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨1⟩ sbs.id (.permanent leo.id)) ⟨1⟩ .pay) 40
  life g2 ⟨1⟩ == 17

/-! ## 4028 — `Turncoat Kunoichi` (non-sneak exile-until-LTB vs. sneak permanent exile) -/

#guard
  -- Sneak cast Turncoat Kunoichi exiles opp's Hill Giant PERMANENTLY (doesn't return when Turncoat dies!)
  let g0 := addPermanent (addPermanent (addToHand (addToHand tmtMain3 turncoatKunoichi ⟨0⟩) shock ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let gDB := everyColor (advanceToDeclareBlockersUnblocked3 g0 #["Grizzly Bears"]) ⟨0⟩ 8
  let bears := namedPermanent gDB "Grizzly Bears"
  let tk := handCardNamed gDB ⟨0⟩ "Turncoat Kunoichi"
  let g1 := passBoth (mustApply (mustApply gDB ⟨0⟩ (.castWithSneak tk.id bears.id)) ⟨0⟩ .pay)
  let giant := namedPermanent g1 "Hill Giant"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent giant.id))) 40
  let exiledBySneak := inExile g2 "Hill Giant"
  -- Kill Turncoat Kunoichi with Shock -> Hill Giant STAYS exiled (permanent exile, NOT until-LTB)!
  let tkPerm := namedPermanent g2 "Turncoat Kunoichi"
  let sh := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ sh.id (.permanent tkPerm.id)) ⟨0⟩ .pay) 40
  exiledBySneak && !onBattlefield g3 "Turncoat Kunoichi" && inExile g3 "Hill Giant" && !onBattlefield g3 "Hill Giant"

/-! ## 4030 — `Turtles Forever` (library + sideboard search for 4 distinct legendary creatures, opp chooses 2 to hand) -/

#guard
  -- Put 2 legendary creatures in library and 2 in sideboard (4 distinct names total)
  let g0 := addToLibraryTop (addToLibraryTop
    (withWhiteMana (addToHand tmtMain3 turtlesForever ⟨0⟩) ⟨0⟩ 6)
    leonardoBigBrother ⟨0⟩) donatelloGadgetMaster ⟨0⟩
  let g1 := { g0 with
    players := g0.players.modify 0 fun pl =>
      { pl with sideboard := #[raphaelMostAttitude, michelangeloImproviser] } }
  let tf := handCardNamed g1 ⟨0⟩ "Turtles Forever"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast tf.id)) ⟨0⟩ .pay)
  let picks4 := match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents picks4)
  -- Opponent (player 1) chooses 2 of the 4 revealed cards -> those 2 go to player 0's hand, other 2 shuffled into library!
  let oppChoice := match g3.pending with
    | .resolutionChoice ⟨1⟩ (.chooseObjects spec) =>
      spec.candidates.extract 0 2
    | _ => #[]
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ (.choosePermanents oppChoice)) 40
  picks4.size == 4 && oppChoice.size == 2 && handSize g4 ⟨0⟩ == 2

/-! ## 4031 — `Turtles in Time` (bounce all creatures, APNAP wheel choices, shuffle hand+GY & draw 7, exiles itself) -/

#guard
  let g0 := addToGraveyard (addToGraveyard (addPermanent (addPermanent
    (withBlueMana (addToHand tmtMain3 turtlesInTime ⟨0⟩) ⟨0⟩ 8)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
    forest ⟨0⟩) mountain ⟨1⟩
  let tit := handCardNamed g0 ⟨0⟩ "Turtles in Time"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast tit.id)) ⟨0⟩ .pay)
  -- Creatures bounced to hands first; active player (0) decides first (accepts), then opponent (1) decides (declines)!
  let bouncedFirst := !onBattlefield g1 "Grizzly Bears" && !onBattlefield g1 "Hill Giant" &&
    inHand g1 ⟨0⟩ "Grizzly Bears" && inHand g1 ⟨1⟩ "Hill Giant"
  let g2 := mustApply g1 ⟨0⟩ .accept
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ .decline) 40
  -- Player 0 shuffled hand+GY into library & drew 7; Player 1 kept Hill Giant in hand & Mountain in GY;
  -- Turtles in Time exiled itself!
  bouncedFirst &&
    handSize g3 ⟨0⟩ == 7 && (g3.player ⟨0⟩).graveyard.isEmpty &&
    inHand g3 ⟨1⟩ "Hill Giant" && inGraveyard g3 ⟨1⟩ "Mountain" &&
    inExile g3 "Turtles in Time"


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (3899, "Discarding the card is part of the cost"),
  (3900, "supertypes, not card types"),
  (3901, "won't cause April to become unblocked"),
  (3902, "not just due to lethal damage"),
  (3903, "doesn't remove any abilities"),
  (3904, "when [this artifact] enters"),
  (3908, "doesn't copy whether that artifact is tapped"),
  (3909, "uses the stack and can be responded to"),
  (3911, "Each Class starts at level 1"),
  (3912, "Gaining a level won't remove abilities"),
  (3913, "tracks its own level separately"),
  (3914, "already that level or higher"),
  (3919, "doesn't remove any abilities"),
  (3922, "becomes unattached"),
  (3950, "resolves before the spell"),
  (3915, "predefined token"),
  (3916, "The Mutagen token won't be created"),
  (3917, "declare blockers step on your turn"),
  (438, "never declared as an attacking creature"),
  (510, "enters tapped and attacking"),
  (3918, "the target creature won't be exiled"),
  (3938, "the target creature won't be exiled"),
  (3926, "multiple instances of affinity for artifacts"),
  (3949, "four or more cards in hand"),
  (3929, "won't trigger at all"),
  (3932, "intervening if clauses"),
  (3930, "still can't be blocked that turn"),
  (3933, "multiple targets"),
  (3934, "leaves the battlefield"),
  (3935, "reflexive"),
  (3951, "reflexive"),
  (3936, "doesn't use the stack"),
  (3939, "last on the battlefield"),
  (3941, "create copies of itself"),
  (3943, "doesn't cause you to gain control of any Auras"),
  (3944, "the exchange won't happen"),
  (3945, "new object"),
  (3946, "leaves the battlefield before the delayed triggered ability"),
  (3947, "without paying its mana cost"),
  (3948, "while Krang & Shredder's last ability is resolving"),
  (153, "choose 0 as the value of X"),
  (3952, "separate life-gaining event"),
  (3953, "won't receive a counter from his last ability in time"),
  (3957, "pay all costs and follow all timing rules"),
  (383, "Finality counters aren't keyword counters"),
  (384, "put into its owner's hand"),
  (3958, "doesn't count as playing a land"),
  (3965, "even if you've already played a land"),
  (3959, "enters at the same time"),
  (580, "removed from the stack with no effect"),
  (3962, "determine how much life you may pay"),
  (3963, "won't get to put a card"),
  (3967, "increase the number of +1/+1 counters"),
  (3968, "Mutant, Ninja, or Turtle spell"),
  (386, "top card of your library changes"),
  (3970, "counters that change its power and/or toughness"),
  (3999, "overwrites all previous effects"),
  (3972, "mana ability"),
  (3973, "only the chosen color"),
  (3975, "remain attacking"),
  (3976, "cost to activate an ability of an artifact token to be {0}"),
  (3977, "declare blockers step on your turn"),
  (3978, "multiple sneak abilities"),
  (3982, "won't trigger again"),
  (3994, "zero cards"),
  (3995, "new object"),
  (3997, "lethal damage"),
  (3998, "multiple sources deal damage to Raphael at the same time"),
  (4000, "can't be blocked at all"),
  (4002, "counts all counters"),
  (4004, "first strike combat damage step"),
  (4012, "trigger an additional time"),
  (4018, "isn't legendary and is a Mutant"),
  (4019, "reflexive"),
  (4020, "never declared as attacking creatures"),
  (4022, "never declared as an attacking creature"),
  (4023, "counters on the exiled creature will cease to exist"),
  (4025, "three Mutagen tokens"),
  (4026, "last existed on the stack"),
  (4027, "even if that spell is countered"),
  (4028, "sneak cost wasn't paid"),
  (4030, "sideboard"),
  (4031, "decide and announce in turn order")
] == none

end Mtg.Engine.TmtRulingTests.Part3
end

/-! ## Consolidated from `SdsOracleTests.lean` -/

section
-- Merged from SdsOracleTests.lean
/-!
# Star Trek Stardates (SDS) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Star Trek
Stardates* (SDS) is recorded in `uniqueOracleRulings`. Full SDS
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SDS rulings live in `Mtg.Engine.SdsOracleTests2`,
`Mtg.Engine.SdsOracleTests3`, and `Mtg.Engine.Tests.StarTrekStardates`.
-/

namespace Mtg.Engine.SdsRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13704
#guard uniqueSdsOracleRulingCount == 99
#guard uniqueSdsOracleRulings.all (fun r => (sdsRuling r.id).id == r.id)
#guard uniqueSdsOracleRulings.all (fun r => r.sets.any (· == "sds"))

end Mtg.Engine.SdsRulingTests.Part1

-- Merged from SdsOracleTests2.lean
/-
# Engine behavior for Star Trek Stardates (SDS) judge rulings (part 1)

Live `Game` checks for official Gatherer Oracle rulings on SDS cards
(`Arcum Dagsson` through `Loot, Exuberant Explorer`), tagged with their ids in
`uniqueOracleRulings`.
-/

namespace Mtg.Engine.SdsRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def sdsMain : Game :=
  skipTo started .precombatMain 40

private def sdsNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

/-!
## 1695–1697 — Arcum Dagsson
-/

/- Ruling 1695 & 1696: Arcum Dagsson targets an artifact creature (even when its
controller has hexproof); if the target is legal when resolving, its controller
sacrifices it and may search their library for a noncreature artifact card. If
the target becomes illegal before resolution, no player searches. If the target
is legal but cannot be sacrificed (e.g. a static preventing sacrificing), its
controller still searches. -/
#guard
  let artCreature := fromOracle ["Test Automaton", "{2}", "Artifact Creature — Construct", "2/2"]
  let noncreatureArt := fromOracle ["Test Relic", "{1}", "Artifact"]
  let cantSacAura := fromOracle ["No-Sac Seal", "{1}{W}", "Enchantment", "You can't sacrifice permanents."]
  let oppHexproof := fromOracle ["Hexproof Ward", "{W}", "Enchantment", "You have hexproof."]
  let g0 := addPermanent sdsMain arcumDagsson ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 oppHexproof ⟨1⟩ ⟨1⟩
  let g0 := addPermanent g0 artCreature ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop g0 noncreatureArt ⟨1⟩
  let arcum := namedPermanent g0 "Arcum Dagsson"
  let auto := namedPermanent g0 "Test Automaton"
  -- Ruling 1695: targets opponent's artifact creature even though opponent has hexproof.
  let g1 := mustApply g0 ⟨0⟩ (.activate arcum.id 0)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent auto.id))
  -- Normal resolution: opponent sacrifices Test Automaton and searches their library for Test Relic.
  let gNorm := passBoth g1
  let gNorm := mustApply gNorm ⟨1⟩ .accept
  let relic := (gNorm.objects.find? (fun o => o.name == "Test Relic")).get!
  let gNorm := mustApply gNorm ⟨1⟩ (.choosePermanents #[relic.id])
  let normOk := !onBattlefield gNorm "Test Automaton" && onBattlefield gNorm "Test Relic" &&
    (gNorm.controllerOf (namedPermanent gNorm "Test Relic") == some ⟨1⟩)
  -- Ruling 1696 (part 1): if target becomes illegal (leaves battlefield), no search happens.
  let gIll := g1.moveToOwnerGraveyard (namedPermanent g1 "Test Automaton") "removed"
  let gIll := passBoth gIll
  let illOk := gIll.pending == .none && !onBattlefield gIll "Test Relic"
  -- Ruling 1696 (part 2): if target is legal but cannot be sacrificed, controller still searches.
  let gCant := addPermanent g1 cantSacAura ⟨1⟩ ⟨1⟩
  let gCant := passBoth gCant
  let gCant := mustApply gCant ⟨1⟩ .accept
  let relic2 := (gCant.objects.find? (fun o => o.name == "Test Relic")).get!
  let gCant := mustApply gCant ⟨1⟩ (.choosePermanents #[relic2.id])
  let cantOk := onBattlefield gCant "Test Automaton" && onBattlefield gCant "Test Relic"
  normOk && illOk && cantOk

/- Ruling 1697: triggered abilities from the sacrifice and from the noncreature
artifact entering wait and go on the stack at the same time once Arcum's ability
finishes resolving. -/
#guard
  let artCreature := fromOracle ["Sac Bot", "{2}", "Artifact Creature — Construct", "2/2"]
  let noncreatureArt := fromOracle ["Enter Relic", "{1}", "Artifact"]
  let watcher := fromOracle [
    "Dual Watcher", "{2}", "Artifact",
    "Whenever you sacrifice a permanent, you gain 1 life.",
    "Whenever another artifact enters, you gain 2 life."
  ]
  let g := addPermanent sdsMain arcumDagsson ⟨0⟩ ⟨0⟩
  let g := addPermanent g artCreature ⟨0⟩ ⟨0⟩
  let g := addPermanent g watcher ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g noncreatureArt ⟨0⟩
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Arcum Dagsson").id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Sac Bot").id))
  let g := passBoth g
  let g := mustApply g ⟨0⟩ .accept
  let relic := (g.objects.find? (fun o => o.name == "Enter Relic")).get!
  let g := mustApply g ⟨0⟩ (.choosePermanents #[relic.id])
  -- Both triggers fire together, so player 0 gets a CR 603.3b trigger-order choice!
  let bothQueued := g.pending == .chooseTriggerToStack ⟨0⟩ && g.waitingTriggers.size == 2
  let g := Idle.settle g 20
  bothQueued && (g.player ⟨0⟩).life == 23

/-!
## 19, 20, 1555, 1698 — Bristly Bill, Spine Sower
-/

/- Ruling 20 & 1698: Bristly Bill's landfall triggers when a land enters, and
its activated ability doubles +1/+1 counters by putting that many +1/+1 counters
on each creature (interacting with counter-putting modifiers). -/
#guard
  let counterPlus := fromOracle [
    "Counter Booster", "{2}{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]
  let g := addPermanent sdsMain bristlyBillSpineSower ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addToHand g forest ⟨0⟩
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
  let g := passBoth g
  let afterLandfall := (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 1
  -- Add counter-doubler/plus-1 replacement and activate Bristly Bill's {3}{G}{G} doubling ability:
  -- Bears has 1 counter -> doubling tries to put 1 -> boosted to +2 -> total 3 counters!
  let g := addPermanent g counterPlus ⟨0⟩ ⟨0⟩
  let g := withGreenMana g ⟨0⟩ 5
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Bristly Bill, Spine Sower").id 0)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  afterLandfall && (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 3

/-!
## 1699–1701 — Bruvac the Grandiloquent
-/

/- Rulings 1699 & 1701: one Bruvac doubles opponent's mill (2 -> 4); two Bruvacs
quadruple it (2 -> 8); three octuple it (1 -> 8); controller's own mill is
unaffected; non-mill graveyard moves (like discarding) are unaffected. -/
#guard
  let g1 := addPermanent sdsMain bruvacTheGrandiloquent ⟨0⟩ ⟨0⟩
  let oppLibBefore := (g1.player ⟨1⟩).library.size
  let myLibBefore := (g1.player ⟨0⟩).library.size
  let g1Opp := g1.mill ⟨1⟩ 2
  let g1Me := g1.mill ⟨0⟩ 2
  let oneOk := (g1Opp.player ⟨1⟩).library.size == oppLibBefore - 4 &&
    (g1Me.player ⟨0⟩).library.size == myLibBefore - 2
  -- Two Bruvacs (legend rule off): 2 * 4 = 8 cards milled.
  let g2 := g1.createEffect (.legendRuleOffThisTurn ⟨0⟩)
  let g2 := addPermanent g2 bruvacTheGrandiloquent ⟨0⟩ ⟨0⟩
  let g2Opp := g2.mill ⟨1⟩ 2
  let twoOk := (g2Opp.player ⟨1⟩).library.size == oppLibBefore - 8
  -- Three Bruvacs: 1 * 8 = 8 cards milled.
  let g3 := addPermanent g2 bruvacTheGrandiloquent ⟨0⟩ ⟨0⟩
  let g3Opp := g3.mill ⟨1⟩ 1
  let threeOk := (g3Opp.player ⟨1⟩).library.size == oppLibBefore - 8
  -- Non-mill move (discard) is untouched by Bruvac (Ruling 1699).
  let gyBefore := (g1.player ⟨1⟩).graveyard.size
  let gDisc := (g1.move ((g1.player ⟨1⟩).hand[0]!) (.graveyard ⟨1⟩) none (verb := some .discard)).1
  let discOk := (gDisc.player ⟨1⟩).graveyard.size == gyBefore + 1
  oneOk && twoOk && threeOk && discOk

/- CR 616.1 + CR 701.17c: `millThenPutFromGy` and `millThenChooseForHand` must
defer slicing the library until non-commuting mill replacements (Bruvac's ×2
plus an additive +1 mill replacement) are ordered by the affected player, so
cards milled only because of the chosen order (including cards redirected to a
public zone such as exile) are still eligible to move to hand. -/
#guard
  let land5 : CardDef := { island with name := "SDS Mill Land 5" }
  let land6 : CardDef := { island with name := "SDS Mill Land 6" }
  let g0 := addPermanent sdsMain bruvacTheGrandiloquent ⟨0⟩ ⟨0⟩
  let g0 :=
    [land6, land5, grizzlyBears, grizzlyBears, grizzlyBears, grizzlyBears].foldl
      (fun g c => addToLibraryTop g c ⟨1⟩) g0
  let addMillId : ReplacementId := { kind := .addMill, object := none }
  let bruvacId : ReplacementId :=
    { kind := .multiplyMill, object := some (namedPermanent g0 "Bruvac the Grandiloquent").id }
  let g0 := g0.createEffect
    (.replacement { id := addMillId, affectedPlayer := ⟨1⟩, kind := .modifyMill ⟨1⟩ 1 1 })
  -- 1. `millThenPutFromGy` with `types := #[.land]` and `types := #[]` under both CR 616.1 orders.
  let gPutTyped := g0.millThenPutFromGy ⟨1⟩ 2 (fun o => o.printed.isLand) (types := #[.land])
  let putTypedPaused :=
    match gPutTyped.pending with
    | .chooseReplacement p cs => p == ⟨1⟩ && cs.size == 2
    | _ => false
  -- Additive first: (2 + 1) * 2 = 6 -> both Land 5 and Land 6 move to hand.
  let gPutAdd := mustApply gPutTyped ⟨1⟩ (.chooseReplacement addMillId)
  let putAddOk :=
    gPutAdd.pending == .none &&
    (gPutAdd.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 5") &&
    (gPutAdd.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 6") &&
    Game.replayEvents gPutAdd.events == gPutAdd
  -- Bruvac first: 2 * 2 + 1 = 5 -> Land 5 moves to hand, Land 6 stays in library.
  let gPutMult := mustApply gPutTyped ⟨1⟩ (.chooseReplacement bruvacId)
  let putMultOk :=
    gPutMult.pending == .none &&
    (gPutMult.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 5") &&
    !(gPutMult.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 6") &&
    (gPutMult.player ⟨1⟩).library.any (fun id => (gPutMult.object! id).name == "SDS Mill Land 6") &&
    Game.replayEvents gPutMult.events == gPutMult
  -- Same check with `types := #[]` (custom predicate matched via `matchedPreIds`).
  let gPutUntyped := g0.millThenPutFromGy ⟨1⟩ 2 (fun o => o.printed.isLand)
  let gPutUntypedAdd := mustApply gPutUntyped ⟨1⟩ (.chooseReplacement addMillId)
  let putUntypedOk :=
    gPutUntypedAdd.pending == .none &&
    (gPutUntypedAdd.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 5") &&
    (gPutUntypedAdd.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 6")
  -- 2. `millThenChooseForHand` (`types := #[]`) combined with graveyard-to-exile redirect (CR 701.17c).
  let exileId : ReplacementId := { kind := .exileOppDeath, object := none }
  let gEx := g0.createEffect
    (.replacement { id := exileId, affectedPlayer := ⟨1⟩, kind := .exileInsteadOfGraveyard none false })
  let gChoose := gEx.millThenChooseForHand ⟨1⟩ 2 (fun o => o.printed.isLand) 2 false
  let choosePaused :=
    match gChoose.pending with
    | .chooseReplacement p cs => p == ⟨1⟩ && cs.size == 2
    | _ => false
  -- Additive first (6 milled to exile): both Land 5 and Land 6 offered and moved to hand.
  let gChooseAddPrompt := mustApply gChoose ⟨1⟩ (.chooseReplacement addMillId)
  let offeredAdd :=
    match gChooseAddPrompt.pending with
    | .resolutionChoice p (.chooseObjects { candidates := ids, .. }) =>
      if p == ⟨1⟩ then ids else #[]
    | _ => #[]
  let gChooseAddDone :=
    match gChooseAddPrompt.answerResolutionChoice ⟨1⟩ (.objects offeredAdd) with
    | .ok g' => g'
    | .error _ => gChooseAddPrompt
  let chooseAddOk :=
    offeredAdd.size == 2 &&
    gChooseAddDone.pending == .none &&
    (gChooseAddDone.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 5") &&
    (gChooseAddDone.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 6") &&
    Game.replayEvents gChooseAddDone.events == gChooseAddDone
  -- Bruvac first (5 milled to exile): only Land 5 offered; Land 6 stays in library.
  let gChooseMultPrompt := mustApply gChoose ⟨1⟩ (.chooseReplacement bruvacId)
  let offeredMult :=
    match gChooseMultPrompt.pending with
    | .resolutionChoice p (.chooseObjects { candidates := ids, .. }) =>
      if p == ⟨1⟩ then ids else #[]
    | _ => #[]
  let gChooseMultDone :=
    match gChooseMultPrompt.answerResolutionChoice ⟨1⟩ (.objects offeredMult) with
    | .ok g' => g'
    | .error _ => gChooseMultPrompt
  let chooseMultOk :=
    offeredMult.size == 1 &&
    gChooseMultDone.pending == .none &&
    (gChooseMultDone.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 5") &&
    !(gChooseMultDone.handObjects ⟨1⟩).any (·.name == "SDS Mill Land 6") &&
    (gChooseMultDone.player ⟨1⟩).library.any (fun id => (gChooseMultDone.object! id).name == "SDS Mill Land 6") &&
    Game.replayEvents gChooseMultDone.events == gChooseMultDone
  putTypedPaused && putAddOk && putMultOk && putUntypedOk &&
    choosePaused && chooseAddOk && chooseMultOk

/-!
## 94 — Captain Sisay
-/

/- Ruling 94: Captain Sisay searches for a legendary card, and the player may
decline to find one even when a legendary card is in their library. -/
#guard
  let g := addPermanent sdsMain captainSisay ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g kenrithTheReturnedKing ⟨0⟩
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Captain Sisay").id 0)
  let g := passBoth g
  -- Finding the legendary card puts it into hand.
  let ken := (g.objects.find? (fun o => o.name == "Kenrith, the Returned King")).get!
  let gFound := mustApply g ⟨0⟩ (.choosePermanents #[ken.id])
  let foundOk := (gFound.handObjects ⟨0⟩).any (·.name == "Kenrith, the Returned King")
  -- Declining finds nothing even though Kenrith is in the library.
  let gDecl := mustApply g ⟨0⟩ .decline
  let declOk := !(gDecl.handObjects ⟨0⟩).any (·.name == "Kenrith, the Returned King") &&
    gDecl.pending == .none
  foundOk && declOk

/-!
## 1702–1703 — Decree of Pain
-/

-- Rulings 1702 & 1703: cycling Decree of Pain puts cycling on the stack first
-- and its -2/-2 trigger on top of it, so creatures shrink before the draw resolves;
-- countering the trigger still lets the cycling ability draw a card.
#guard
  let g := addPermanent sdsMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addToHand g decreeOfPain ⟨0⟩
  let g := withBlackMana g ⟨0⟩ 5
  let handBefore := (g.player ⟨0⟩).hand.size - 1 -- after discarding Decree
  let g := mustApply g ⟨0⟩ (.activate (handCardNamed g ⟨0⟩ "Decree of Pain").id 0)
  let g := mustApply g ⟨0⟩ .pay
  -- Stack has cycling ability below (idx 0) and triggered ability on top (idx 1).
  let stackOk := g.stack.size == 2 &&
    (g.object! g.stack[1]!.objectId).triggeredAbility.isSome &&
    (g.object! g.stack[0]!.objectId).abilityEffect.isSome
  -- Resolving top of stack shrinks and kills Grizzly Bears BEFORE drawing.
  let gAfterTrig := passBoth g
  let trigBeforeDrawOk := !onBattlefield gAfterTrig "Grizzly Bears" &&
    (gAfterTrig.player ⟨0⟩).hand.size == handBefore &&
    gAfterTrig.stack.size == 1
  -- Resolving the cycling ability draws a card.
  let gAfterCycle := passBoth gAfterTrig
  let drawOk := (gAfterCycle.player ⟨0⟩).hand.size == handBefore + 1
  -- Ruling 1703: countering the triggered ability leaves cycling on stack to still draw.
  let gCountered := g.counterStackSpell g.stack[1]!.objectId
  let gCounteredDone := passBoth gCountered
  let separateOk := onBattlefield gCounteredDone "Grizzly Bears" &&
    (gCounteredDone.player ⟨0⟩).hand.size == handBefore + 1
  stackOk && trigBeforeDrawOk && drawOk && separateOk

/-!
## 1704–1713 — Drivnod, Carnage Dominus
-/

/- Rulings 1704, 1706, 1707, 1708: Drivnod doubles own dies triggers, artifact-to-GY
triggers on an artifact creature, and LTB triggers when dying, but does NOT double
"whenever you sacrifice a creature" triggers. -/
#guard
  let selfDie := fromOracle ["Dying Imp", "{B}", "Creature — Imp", "1/1", "When this creature dies, you gain 1 life."]
  let artBot := fromOracle ["Test Bot", "{2}", "Artifact Creature — Construct", "1/1"]
  let artWatch := fromOracle ["Art Watch", "{2}", "Artifact", "Whenever an artifact is put into a graveyard from the battlefield, you gain 1 life."]
  let ltbWatch := fromOracle ["LTB Watch", "{2}", "Enchantment", "Whenever a creature leaves the battlefield, you gain 1 life."]
  let sacWatch := fromOracle ["Sac Watch", "{2}", "Enchantment", "Whenever you sacrifice a creature, you gain 1 life."]
  -- 1704: own dies trigger fires twice (+2 life).
  let g1 := addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩) selfDie ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Dying Imp")) 20
  let r1704 := (g1.player ⟨0⟩).life == 22
  -- 1706 & 1707: artifact creature dying triggers artWatch twice (+2) and ltbWatch twice (+2).
  let g2 := addPermanent (addPermanent (addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩)
    artBot ⟨0⟩ ⟨0⟩) artWatch ⟨0⟩ ⟨0⟩) ltbWatch ⟨0⟩ ⟨0⟩
  let g2 := Idle.settle (g2.destroyPermanent (namedPermanent g2 "Test Bot")) 20
  let r1706_1707 := (g2.player ⟨0⟩).life == 24
  -- 1708: sacrificing a creature triggers sacWatch only ONCE (+1), not twice.
  let g3 := addPermanent (addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) sacWatch ⟨0⟩ ⟨0⟩
  let g3 := Idle.settle (g3.sacrificeToGraveyard (namedPermanent g3 "Grizzly Bears") "sac") 20
  let r1708 := (g3.player ⟨0⟩).life == 21
  r1704 && r1706_1707 && r1708

/- Rulings 1711 & 1712: Drivnod dying triggers a dies-watcher twice; controlling
two Drivnods (including when the second enters and dies to the legend rule!)
causes dies triggers to fire THREE times, not four. -/
#guard
  let dieWatch := fromOracle ["Death Watcher", "{1}{B}", "Enchantment", "Whenever a creature dies, you gain 1 life."]
  -- 1711: Drivnod itself dying still doubles Death Watcher (+2 life).
  let g1 := addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩) dieWatch ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Drivnod, Carnage Dominus")) 20
  let r1711 := (g1.player ⟨0⟩).life == 22
  -- 1712: Two Drivnods + legend rule -> 3 triggers (+3 life)!
  let g2 := addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩) dieWatch ⟨0⟩ ⟨0⟩
  let g2 := addToHand g2 drivnodCarnageDominus ⟨0⟩
  let g2 := withBlackMana g2 ⟨0⟩ 5
  let g2 := mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Drivnod, Carnage Dominus").id)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let g2 := passBoth g2
  -- Legend rule prompts to keep one; keep the first one, the other dies with 2 Drivnods on board.
  let keepId := (g2.battlefield.find? (·.name == "Drivnod, Carnage Dominus")).get!.id
  let g2 := mustApply g2 ⟨0⟩ (.keepLegend keepId)
  let g2 := Idle.settle g2 20
  let r1712 := (g2.player ⟨0⟩).life == 23
  r1711 && r1712

/- Ruling 1713: "from anywhere" trigger fires twice when Drivnod stays on the
battlefield, but only ONCE (or zero if watcher also died) if Drivnod dies at the
same time as the creature. -/
#guard
  let fromAnywhere := fromOracle [
    "Anywhere Watcher", "{2}{B}", "Enchantment",
    "Whenever a creature card is put into a graveyard from anywhere, you gain 1 life."
  ]
  -- Drivnod survives: nontoken creature dying triggers Anywhere Watcher twice (+2).
  let g1 := addPermanent (addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩)
    fromAnywhere ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Grizzly Bears")) 20
  let survivesOk := (g1.player ⟨0⟩).life == 22
  -- Drivnod dies simultaneously with Grizzly Bears (Decree of Pain):
  -- Drivnod is NOT on the battlefield immediately after the batch, so Anywhere Watcher
  -- triggers ONCE per dying creature (2 creatures = +2 life, NOT +4 life!).
  let g2 := addPermanent (addPermanent (addPermanent sdsMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩)
    fromAnywhere ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g2 := addToHand g2 decreeOfPain ⟨0⟩
  let g2 := withBlackMana g2 ⟨0⟩ 8
  let g2 := mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Decree of Pain").id)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let g2 := Idle.settle g2 30
  let simultaneousOk := (g2.player ⟨0⟩).life == 22
  survivesOk && simultaneousOk

/-!
## 1446–1448, 1714 — Ertai Resurrected
-/

/- Ertai Resurrected: flash + choose up to one ETB (0 modes, mode 1 counters a
spell/ability and draws its controller a card, mode 2 destroys another creature
and draws its controller a card). -/
#guard
  let g0 := addPermanent sdsMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 ertaiResurrected ⟨0⟩
  let g0 := withBlueMana (withBlackMana g0 ⟨0⟩ 3) ⟨0⟩ 1
  -- Mode 2: destroy Grizzly Bears, opponent draws 1 card.
  let oppHandBefore := (g0.player ⟨1⟩).hand.size
  let g1 := mustApply g0 ⟨0⟩ (.cast (handCardNamed g0 ⟨0⟩ "Ertai Resurrected").id)
  let g1 := mustApply g1 ⟨0⟩ .pay
  let g1 := passBoth g1
  let g1 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let g1 := mustApply g1 ⟨0⟩ (.target (.permanent (namedPermanent g1 "Grizzly Bears").id))
  let g1 := passBoth g1
  let mode2Ok := !onBattlefield g1 "Grizzly Bears" &&
    (g1.player ⟨1⟩).hand.size == oppHandBefore + 1
  -- Up to one: declining to choose a mode resolves cleanly with 0 modes!
  let g2 := mustApply g0 ⟨0⟩ (.cast (handCardNamed g0 ⟨0⟩ "Ertai Resurrected").id)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let g2 := passBoth g2
  let g2 := mustApply g2 ⟨0⟩ .decline
  let g2 := passBoth g2
  let zeroModeOk := onBattlefield g2 "Ertai Resurrected" && onBattlefield g2 "Grizzly Bears" &&
    (g2.player ⟨1⟩).hand.size == oppHandBefore
  mode2Ok && zeroModeOk

/-!
## 1715–1723 — Flare of Fortitude
-/

/- Rulings 1715–1721: casting Flare of Fortitude via its alternative cost
(sacrificing a nontoken white creature) locks your life total (gain/lose/set all
do nothing, paying >0 life is illegal while paying 0 is allowed, lifelink damage
to you still gains the attacker's controller life while your life stays 20, and
damage-dealt triggers still trigger) and grants permanents you control hexproof
and indestructible until end of turn. -/
#guard
  let whiteGuy := fromOracle ["White Squire", "{W}", "Creature — Human", "1/1"]
  let lifelinkOpp := fromOracle ["Vampire Raider", "{2}{B}", "Creature — Vampire", "2/2", "Lifelink"]
  let dmgTrig := fromOracle ["Pain Alarm", "{1}", "Artifact", "Whenever a source deals damage to you, draw a card."]
  let g := addPermanent sdsMain whiteGuy ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g dmgTrig ⟨0⟩ ⟨0⟩
  let g := addPermanent g lifelinkOpp ⟨1⟩ ⟨1⟩
  let g := addToHand g flareOfFortitude ⟨0⟩
  -- Cast Flare of Fortitude with 0 mana by sacrificing White Squire!
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Flare of Fortitude").id)
  let g := mustApply g ⟨0⟩ (.announceAlternativeCast true)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "White Squire").id])
  let g := passBoth g
  let permsProtected := !onBattlefield g "White Squire" &&
    g.hasHexproof (namedPermanent g "Grizzly Bears") &&
    g.hasIndestructible (namedPermanent g "Grizzly Bears")
  -- 1715 & 1721: gainLife, loseLife, setLife do not change player 0's life total.
  let gNoChg := (g.gainLife ⟨0⟩ 5).loseLife ⟨0⟩ 3 |>.setLife ⟨0⟩ 10 "set 10"
  let lockedOk := (gNoChg.player ⟨0⟩).life == 20
  -- 1716: cannot pay >0 life, CAN pay 0 life.
  let payCostOk := !g.canPayLife ⟨0⟩ 2 && g.canPayLife ⟨0⟩ 0
  -- 1717 & 1718: Vampire Raider (lifelink) deals 2 damage to player 0 -> player 0 stays at 20,
  -- opponent STILL gains 2 life (22), and Pain Alarm STILL triggers (draws a card)!
  let handBefore := (g.player ⟨0⟩).hand.size
  let vamp := namedPermanent g "Vampire Raider"
  let gDmg := Idle.settle (g.dealDamageToPlayer ⟨0⟩ 2 (source := some vamp)) 20
  let dmgOk := (gDmg.player ⟨0⟩).life == 20 && (gDmg.player ⟨1⟩).life == 22 &&
    (gDmg.player ⟨0⟩).hand.size == handBefore + 1
  permsProtected && lockedOk && payCostOk && dmgOk

/-!
## 1724–1725 — Isshin, Two Heavens as One
-/

/- Rulings 1724 & 1725: Isshin doubles attack triggers (e.g. "whenever this
creature attacks, you gain 1 life" -> +2 life) but does NOT double "whenever
this creature becomes tapped" triggers (+1 life). -/
#guard
  let atkGuy := fromOracle ["Attack Healer", "{1}{W}", "Creature — Human", "2/2", "Whenever this creature attacks, you gain 1 life."]
  let tapGuy := fromOracle ["Tap Healer", "{1}{W}", "Creature — Human", "2/2", "Whenever this creature becomes tapped, you gain 1 life."]
  let g := addPermanent sdsMain isshinTwoHeavensAsOne ⟨0⟩ ⟨0⟩
  let g := addPermanent g atkGuy ⟨0⟩ ⟨0⟩
  let g := addPermanent g tapGuy ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Attack Healer").id, (namedPermanent g "Tap Healer").id])
  let g := Idle.settle g 20
  -- Attack Healer triggers TWICE (+2), Tap Healer triggers ONCE (+1) -> total 23 life!
  (g.player ⟨0⟩).life == 23

/-!
## 995, 1726 — Jhoira, Weatherlight Captain
-/

/- Rulings 995 & 1726: casting a legendary artifact (two historic qualities) still
triggers Jhoira only ONCE, and Jhoira's draw trigger resolves before the spell
(and even if the spell is countered). Casting a non-historic creature does not
trigger Jhoira. -/
#guard
  let legArt := fromOracle ["Test Mox", "{0}", "Legendary Artifact"]
  let g := addPermanent sdsMain jhoiraWeatherlightCaptain ⟨0⟩ ⟨0⟩
  let g := addToHand g legArt ⟨0⟩
  let g := addToHand g grizzlyBears ⟨0⟩
  -- Cast Legendary Artifact -> exactly 1 trigger on top of stack!
  let handAfterCast := (g.player ⟨0⟩).hand.size - 1
  let g1 := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Test Mox").id)
  let oneTriggerOnTop := g1.stack.size == 2 &&
    (g1.object! g1.stack[1]!.objectId).triggeredAbility.isSome
  -- Counter Test Mox; Jhoira's trigger still resolves and draws 1 card!
  let g1c := g1.counterStackSpell g1.stack[0]!.objectId
  let g1c := passBoth g1c
  let counterStillDraws := (g1c.player ⟨0⟩).hand.size == handAfterCast + 1
  -- Non-historic Grizzly Bears does not trigger Jhoira.
  let g2 := withGreenMana g ⟨0⟩ 2
  let g2 := mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Grizzly Bears").id)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let nonHistNoTrig := g2.stack.size == 1
  oneTriggerOnTop && counterStillDraws && nonHistNoTrig

/-!
## 1727–1728 — Kenrith, the Returned King
-/

/- Rulings 1727 & 1728: Kenrith's {R} ability grants trample & haste only to
creatures already on the battlefield (not creatures entering later in the turn),
and Kenrith's {4}{B} ability can return an opponent's graveyard creature under
its owner's control (plus {1}{G} +1/+1 counter, {2}{W} gain 5, {3}{U} draw 1). -/
#guard
  let g := addPermanent sdsMain kenrithTheReturnedKing ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g hillGiant ⟨1⟩
  let g := withRedMana g ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Kenrith, the Returned King").id 0)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  -- Existing Grizzly Bears has trample + haste; newly added Gray Ogre does not (Ruling 1727).
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let r1727 := g.hasTrample (namedPermanent g "Grizzly Bears") &&
    g.hasHaste (namedPermanent g "Grizzly Bears") &&
    !g.hasTrample (namedPermanent g "Gray Ogre") &&
    !g.hasHaste (namedPermanent g "Gray Ogre")
  -- Ruling 1728: {4}{B} returns Hill Giant from opponent's graveyard under opponent's control!
  let g := withBlackMana g ⟨0⟩ 5
  let hg := namedGraveyardCard g ⟨1⟩ "Hill Giant"
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Kenrith, the Returned King").id 4)
  let g := mustApply g ⟨0⟩ (.target (.card hg.id))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let r1728 := onBattlefield g "Hill Giant" &&
    g.controllerOf (namedPermanent g "Hill Giant") == some ⟨1⟩
  r1727 && r1728

/-!
## 1729–1730 — Loot, Exuberant Explorer
-/

/- Rulings 1729 & 1730: Loot allows an additional land play cumulatively (two
additional-land effects = 3 lands per turn), and its {4}{G}{G}, {T} ability
treats {X} as 0 when checking mana value <= lands you control (e.g. Mikaeus,
the Lunarch `{X}{W}` has MV 1 with 1 Forest on board). -/
#guard
  let exploration := fromOracle ["Test Exploration", "{G}", "Enchantment", "You may play an additional land on each of your turns."]
  let g := addPermanent sdsMain lootExuberantExplorer ⟨0⟩ ⟨0⟩
  let g := addPermanent g exploration ⟨0⟩ ⟨0⟩
  let g := addToHand (addToHand (addToHand g forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)
  let threeLandsOk := GameEvent.landsPlayed g.events g.turnNumber ⟨0⟩ == 3
  -- Ruling 1730: with 1 Forest and Mikaeus ({X}{W}, MV 1) on top of library, Loot can put Mikaeus into play!
  let g2 := addPermanent (addPermanent sdsMain lootExuberantExplorer ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let g2 := addToLibraryTop g2 mikaeusTheLunarch ⟨0⟩
  let g2 := withGreenMana g2 ⟨0⟩ 6
  let g2 := mustApply g2 ⟨0⟩ (.activate (namedPermanent g2 "Loot, Exuberant Explorer").id 0)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let g2 := passBoth g2
  let mik := (g2.objects.find? (fun o => o.name == "Mikaeus, the Lunarch")).get!
  let r1730 := (g2.apply ⟨0⟩ (.choosePermanents #[mik.id])).isOk
  threeLandsOk && r1730

end Mtg.Engine.SdsRulingTests.Part2

-- Merged from SdsOracleTests3.lean
/-
# Engine behavior for Star Trek Stardates (SDS) judge rulings (part 2)

Live `Game` checks for official Gatherer Oracle rulings on SDS cards
(`Mogis, God of Slaughter` through `Torbran, Thane of Red Fell`), tagged with
their ids in `uniqueOracleRulings`.
-/

namespace Mtg.Engine.SdsRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def sdsMain : Game :=
  skipTo started .precombatMain 40

private def sdsNextUpkeep (g : Game) : Game :=
  passBoth (skipTo g .end 40)

/-!
## 1731–1744 — Mogis, God of Slaughter
-/

/- Rulings 1731, 1732, 1733, 1736, 1737, 1740, 1743, 1744:
Devotion to black and red ignores numeric symbols and text-box symbols, counts
hybrid `{B/R}` ONCE, counts Phyrexian `{B/P}`, keeps Mogis a creature card in
hand/graveyard/stack, strips Creature + God when devotion < 7, retains counters
when not a creature, and still makes Mogis non-creature even if a Layer 6 effect
causes Mogis to lose all abilities. -/
#guard
  let brHybrid := fromOracle ["Rakdos Hybrid", "{B/R}{B/R}", "Enchantment"]
  let phyBlack := fromOracle ["Phyrexian Charm", "{B/P}{B/P}", "Artifact"]
  let textOnly := fromOracle ["Text Box Red", "{5}", "Artifact", "{R}{R}{R}: Add {R}."]
  let loseAll := fromOracle ["Humility Blanket", "{3}{W}", "Enchantment", "Creatures lose all abilities."]
  let g0 := addToHand sdsMain mogisGodOfSlaughter ⟨0⟩
  -- 1737: always a creature card in hand regardless of devotion (0).
  let handIsCreature := g0.isCreature (handCardNamed g0 ⟨0⟩ "Mogis, God of Slaughter")
  -- On battlefield alone: devotion = 2 ({B}{R} from Mogis, numeric {2} ignored) < 7 -> NOT a creature, NOT a God!
  let g1 := addPermanent sdsMain mogisGodOfSlaughter ⟨0⟩ ⟨0⟩
  let g1 := addPermanent g1 textOnly ⟨0⟩ ⟨0⟩ -- {5} and text-box {R}{R}{R} don't count!
  let m1 := namedPermanent g1 "Mogis, God of Slaughter"
  let lowDevOk := !g1.isCreature m1 && !g1.hasSubtype m1 .god &&
    g1.hasType m1 .enchantment && g1.hasSupertype m1 .legendary
  -- Add Rakdos Hybrid ({B/R}{B/R} = +2, NOT +4!) and Phyrexian Charm ({B/P}{B/P} = +2) -> 2+2+2 = 6 < 7!
  let g6 := addPermanent (addPermanent g1 brHybrid ⟨0⟩ ⟨0⟩) phyBlack ⟨0⟩ ⟨0⟩
  let dev6NotCreature := !g6.isCreature (namedPermanent g6 "Mogis, God of Slaughter")
  -- Add one more {R} permanent -> devotion = 7 -> IS a creature and IS a God!
  let g7 := addPermanent g6 ragingGoblin ⟨0⟩ ⟨0⟩
  let m7 := namedPermanent g7 "Mogis, God of Slaughter"
  let dev7IsCreature := g7.isCreature m7 && g7.hasSubtype m7 .god
  -- 1743: +1/+1 counter placed on Mogis remains when devotion drops below 7.
  let gCtr := g7.addCounters m7 .plusOnePlusOne 2
  let gCtr := gCtr.destroyPermanent (namedPermanent gCtr "Raging Goblin")
  let ctrOk := !gCtr.isCreature (namedPermanent gCtr "Mogis, God of Slaughter") &&
    (namedPermanent gCtr "Mogis, God of Slaughter").status.plusOnePlusOne == 2
  -- 1744: losing all abilities in Layer 6 still leaves Mogis a non-creature in Layer 4 when devotion < 7!
  let gLose := addPermanent g1 loseAll ⟨1⟩ ⟨1⟩
  let loseAllOk := !gLose.isCreature (namedPermanent gLose "Mogis, God of Slaughter")
  handIsCreature && lowDevOk && dev6NotCreature && dev7IsCreature && ctrOk && loseAllOk

/- Rulings 1738 & 1739: with devotion 5 on board BEFORE Mogis enters:
- During ETB replacement (CR 614.12), Mogis's own `{B}{R}` is NOT counted (5 < 7),
  so "Other creatures you control enter with an additional +1/+1 counter on them."
  does NOT give Mogis a +1/+1 counter!
- After Mogis enters, Mogis's `{B}{R}` IS counted (5 + 2 = 7), so "Whenever a
  creature enters" DOES trigger! -/
#guard
  let devotion5 := fromOracle ["Five Red", "{R}{R}{R}{R}{R}", "Enchantment"]
  let creaturesBonus := fromOracle ["ETB Counter Test", "{1}{W}", "Enchantment", "Other creatures you control enter with an additional +1/+1 counter on them."]
  let etbTrig := fromOracle ["Soul Sister Test", "{W}", "Enchantment", "Whenever a creature enters, you gain 1 life."]
  let g := addPermanent sdsMain devotion5 ⟨0⟩ ⟨0⟩
  let g := addPermanent g creaturesBonus ⟨0⟩ ⟨0⟩
  let g := addPermanent g etbTrig ⟨0⟩ ⟨0⟩
  let g := addToHand g mogisGodOfSlaughter ⟨0⟩
  let g := withBlackMana (withRedMana g ⟨0⟩ 3) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mogis, God of Slaughter").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := Idle.settle g 20
  let mogis := namedPermanent g "Mogis, God of Slaughter"
  g.isCreature mogis && mogis.status.plusOnePlusOne == 0 && (g.player ⟨0⟩).life == 21

/- Rulings 1735, 1741, 1742:
- Upkeep trigger still functions when Mogis is not a creature (1741) and deals 2
  damage if opponent controls no creatures to sacrifice (1735).
- If Mogis is attacking and stops being a creature mid-combat, it is removed
  from combat (CR 506.4) and stays out of combat even if devotion returns to 7 (1742). -/
#guard
  let devotion5 := fromOracle ["Five Red", "{R}{R}{R}{R}{R}", "Enchantment"]
  -- 1735 & 1741: non-creature Mogis deals 2 damage on opponent's upkeep when opponent has no creatures.
  let gUpk := addPermanent sdsMain mogisGodOfSlaughter ⟨0⟩ ⟨0⟩
  let gUpk := passBoth (sdsNextUpkeep gUpk)
  let upkeepDmgOk := (gUpk.player ⟨1⟩).life == 18
  -- 1742: attacking Mogis loses devotion mid-combat -> removed from combat and doesn't rejoin.
  let gCmb := addPermanent (addPermanent sdsMain mogisGodOfSlaughter ⟨0⟩ ⟨0⟩) devotion5 ⟨0⟩ ⟨0⟩
  let gCmb := passBoth (skipTo gCmb .beginningOfCombat 40)
  let gCmb := mustApply gCmb ⟨0⟩ (.declareAttackers #[(namedPermanent gCmb "Mogis, God of Slaughter").id])
  let wasAtk := (namedPermanent gCmb "Mogis, God of Slaughter").status.attacking
  let gCmb := gCmb.destroyPermanent (namedPermanent gCmb "Five Red")
  let removedOk := !(namedPermanent gCmb "Mogis, God of Slaughter").status.attacking
  let gCmb := addPermanent gCmb devotion5 ⟨0⟩ ⟨0⟩
  let staysRemoved := gCmb.isCreature (namedPermanent gCmb "Mogis, God of Slaughter") &&
    !(namedPermanent gCmb "Mogis, God of Slaughter").status.attacking
  upkeepDmgOk && wasAtk && removedOk && staysRemoved

/-!
## 1745–1746 — Prosper, Tome-Bound
-/

/- Rulings 1745 & 1746: Prosper's Mystic Arcanum exiles top card at end step
playable until end of your next turn (paying normal costs/timing); Pact Boon
triggers to create a Treasure whenever you play ANY card from exile (including
lands or cards exiled by another effect). -/
#guard
  let g := addPermanent sdsMain prosperTomeBound ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g ragingGoblin ⟨0⟩
  let g := passBoth (skipTo g .end 40)
  -- Raging Goblin is exiled at end step; advance to our next precombat main.
  let g := skipTo (sdsNextUpkeep (sdsNextUpkeep g)) .precombatMain 40
  let gobEx := (g.objects.find? (fun o => o.name == "Raging Goblin" && o.zone == .exile)).get!
  -- Cannot cast without paying mana (Ruling 1745: paying with empty pool reverses the cast).
  let gUnpaid := mustApply (mustApply g ⟨0⟩ (.cast gobEx.id)) ⟨0⟩ .pay
  let cantFree := gUnpaid.stack.isEmpty && !onBattlefield gUnpaid "Raging Goblin" &&
    gUnpaid.objects.any (fun o => o.name == "Raging Goblin" && o.zone == .exile)
  let g := withRedMana g ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast gobEx.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := Idle.settle g 20
  let treasureCount := (g.permanentsOf ⟨0⟩).filter (fun o => g.hasSubtype o .treasure) |>.size
  cantFree && onBattlefield g "Raging Goblin" && treasureCount == 1

/-!
## 1747–1751 — Riku of Many Paths
-/

/- Rulings 1747, 1749, 1750: casting a modal spell (Hull Breach, 1 mode chosen)
triggers Riku with X = 1; casting a non-modal spell (Shock) does NOT trigger
Riku; casting a modal spell with 2 modes chosen triggers Riku with X = 2 and
forbids picking the same Riku mode twice. -/
#guard
  let twoModeSpell := fromOracle [
    "Twin Choice", "{1}{U}", "Instant",
    "Choose two —",
    "• You gain 1 life.",
    "• You gain 2 life."
  ]
  let g0 := addPermanent sdsMain rikuOfManyPaths ⟨0⟩ ⟨0⟩
  -- Non-modal spell (Shock) does NOT trigger Riku.
  let gNonModal := addToHand (withRedMana g0 ⟨0⟩ 1) shock ⟨0⟩
  let gNonModal := mustApply gNonModal ⟨0⟩ (.cast (handCardNamed gNonModal ⟨0⟩ "Shock").id)
  let gNonModal := mustApply gNonModal ⟨0⟩ (.target (.player ⟨1⟩))
  let gNonModal := mustApply gNonModal ⟨0⟩ .pay
  let nonModalOk := gNonModal.stack.size == 1
  -- Modal spell with 2 modes chosen -> Riku allows up to 2 distinct modes (mode 1: +1/+1 & trample, mode 2: 1/1 Bird).
  let gMod := addToHand (withBlueMana g0 ⟨0⟩ 2) twoModeSpell ⟨0⟩
  let gMod := mustApply gMod ⟨0⟩ (.cast (handCardNamed gMod ⟨0⟩ "Twin Choice").id)
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 0)
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 1)
  let gMod := mustApply gMod ⟨0⟩ .pay
  -- Riku trigger asks for modes (up to 2): pick mode 1 (+1/+1 & trample), reject repeating mode 1 (1750), pick mode 2 (Bird).
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 1)
  let rejectDup := !(gMod.apply ⟨0⟩ (.chooseMode 1)).isOk
  let gMod := mustApply gMod ⟨0⟩ (.chooseMode 2)
  let gMod := Idle.settle gMod 20
  let riku := namedPermanent gMod "Riku of Many Paths"
  let birdOk := (gMod.permanentsOf ⟨0⟩).any (fun o => gMod.hasSubtype o .bird && gMod.hasFlying o)
  nonModalOk && rejectDup && riku.status.plusOnePlusOne == 1 && gMod.hasTrample riku && birdOk

/-!
## 1752–1754 — Rishkar, Peema Renegade
-/

/- Rulings 1752, 1753, 1754: Rishkar can target itself with its ETB (not twice),
and ANY counter (e.g. a shield counter, not just +1/+1) grants `{T}: Add {G}`. -/
#guard
  let g := addPermanent sdsMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.addCounters (namedPermanent g "Grizzly Bears") .shield 1
  let g := addToHand (withGreenMana g ⟨0⟩ 3) rishkarPeemaRenegade ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Rishkar, Peema Renegade").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let rish := namedPermanent g "Rishkar, Peema Renegade"
  -- 1753: cannot target Rishkar twice.
  let noDup := !(g.apply ⟨0⟩ (.targets #[.permanent rish.id, .permanent rish.id])).isOk
  -- 1752: Rishkar targets itself.
  let g := mustApply g ⟨0⟩ (.target (.permanent rish.id))
  let g := passBoth g
  -- 1754: Grizzly Bears (which only has a shield counter, no +1/+1) can tap for {G}!
  let bears := namedPermanent g "Grizzly Bears"
  let g := mustApply g ⟨0⟩ (.tapForMana bears.id (.colored .green))
  noDup && (namedPermanent g "Rishkar, Peema Renegade").status.plusOnePlusOne == 1 &&
    (g.player ⟨0⟩).manaPool.green == 1

/-!
## 1755–1760 — Sen Triplets
-/

/- Rulings 1755, 1757, 1759, 1760: Sen Triplets' upkeep trigger locks target
opponent from casting spells or activating ANY abilities (including mana
abilities!), reveals their hand, lets you play lands (still max 1/turn) and cast
spells from their hand, does NOT let you activate hand abilities of cards in
their hand, and leaves their triggered abilities unaffected. -/
#guard
  let g := addPermanent sdsMain senTriplets ⟨0⟩ ⟨0⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let g := emptyHand g ⟨1⟩
  let g := addToHand (addToHand (addToHand g plains ⟨1⟩) ragingGoblin ⟨1⟩) talonGatesOfMadara ⟨1⟩
  -- Advance to our next upkeep (skip opponent's turn, then our upkeep).
  let g := sdsNextUpkeep (sdsNextUpkeep g)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := passBoth g
  -- Opponent's hand is revealed, opponent cannot cast spells or activate abilities (even tapping Forest for mana!).
  let rulesOk := g.handRevealedThisTurn ⟨1⟩ && g.cantCastSpellsThisTurn ⟨1⟩ &&
    g.cantActivateAbilitiesThisTurn ⟨1⟩ && g.mayPlayFromHandOfThisTurn ⟨0⟩ ⟨1⟩ true &&
    g.mayPlayFromHandOfThisTurn ⟨0⟩ ⟨1⟩ false
  let oppCantMana := !(g.apply ⟨1⟩ (.tapForMana (namedPermanent g "Forest").id (.colored .green))).isOk
  -- Advance to precombat main: player 0 plays Plains from opponent's hand, cannot play a second land (1760),
  -- casts Raging Goblin from opponent's hand, and cannot activate Talon Gates in opponent's hand (1759).
  let g := skipTo g .precombatMain 40
  let oppPlains := handCardNamed g ⟨1⟩ "Plains"
  let oppGob := handCardNamed g ⟨1⟩ "Raging Goblin"
  let oppTalon := handCardNamed g ⟨1⟩ "Talon Gates of Madara"
  let g := mustApply g ⟨0⟩ (.playLand oppPlains.id)
  let g := addToHand g forest ⟨0⟩
  let noExtraLand := !(g.apply ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)).isOk
  let g := withRedMana g ⟨0⟩ 5
  let noOppHandAct := !(g.apply ⟨0⟩ (.activate oppTalon.id 2)).isOk
  let g := mustApply g ⟨0⟩ (.cast oppGob.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  rulesOk && oppCantMana && noExtraLand && noOppHandAct &&
    onBattlefield g "Plains" && g.controllerOf (namedPermanent g "Plains") == some ⟨0⟩ &&
    onBattlefield g "Raging Goblin" && g.controllerOf (namedPermanent g "Raging Goblin") == some ⟨0⟩

/-!
## 1761 — Sheoldred, the Apocalypse
-/

/- Ruling 1761: when both you and an opponent draw a card simultaneously,
Sheoldred's two triggers both belong to you, so you choose their order (and get
+2 life while opponent loses 2 life). -/
#guard
  let g := addPermanent sdsMain sheoldredTheApocalypse ⟨0⟩ ⟨0⟩
  let g := g.withBatch none (fun g => (g.draw ⟨0⟩ 1).draw ⟨1⟩ 1)
  let g := g.receivePriority ⟨0⟩
  let orderPrompt := g.pending == .chooseTriggerToStack ⟨0⟩ && g.waitingTriggers.size == 2
  let g := Idle.settle g 20
  orderPrompt && (g.player ⟨0⟩).life == 22 && (g.player ⟨1⟩).life == 18

/-!
## 1762–1763 — Sisay, Weatherlight Captain
-/

/- Rulings 1762 & 1763: Sisay gets +1/+1 for each color among other legendary
permanents you control; if Sisay leaves the battlefield before her search
ability resolves, it uses her last-known power; and `{X}` counts as 0 (so
Mikaeus `{X}{W}` has MV 1 < Sisay's power 2). -/
#guard
  -- 1762: Sisay (2/2) + Mogis (B/R -> +2/+2 -> 4/4) -> activate {W}{U}{B}{R}{G}, destroy Sisay before resolve -> LKI power 4 finds MV 3 (Loot)!
  let g := addPermanent (addPermanent sdsMain sisayWeatherlightCaptain ⟨0⟩ ⟨0⟩) mogisGodOfSlaughter ⟨0⟩ ⟨0⟩
  let sisayBoosted := g.power (namedPermanent g "Sisay, Weatherlight Captain") == 4
  let g := addToLibraryTop (addToLibraryTop g lootExuberantExplorer ⟨0⟩) mikaeusTheLunarch ⟨0⟩
  let g := withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana g ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Sisay, Weatherlight Captain").id 0)
  let g := mustApply g ⟨0⟩ .pay
  -- Destroy Sisay while ability is on the stack!
  let g := g.destroyPermanent (namedPermanent g "Sisay, Weatherlight Captain")
  let g := passBoth g
  -- Both Loot (MV 3 < LKI power 4) and Mikaeus ({X}{W} -> MV 1 < 4) are legal choices!
  -- (Mikaeus enters with X=0 as a 0/0 and immediately goes to the graveyard via SBA.)
  let lootCard := (g.objects.find? (fun o => o.name == "Loot, Exuberant Explorer")).get!
  let mikCard := (g.objects.find? (fun o => o.name == "Mikaeus, the Lunarch")).get!
  let gLoot := mustApply g ⟨0⟩ (.choosePermanents #[lootCard.id])
  let gMik := mustApply g ⟨0⟩ (.choosePermanents #[mikCard.id])
  sisayBoosted && onBattlefield gLoot "Loot, Exuberant Explorer" &&
    gMik.objects.any (fun o => o.name == "Mikaeus, the Lunarch" && o.zone == .graveyard ⟨0⟩)

/-!
## 403, 1764–1770 — Stella Lee, Wild Card
-/

/- Rulings 1764, 1766, 1770: casting Stella Lee as spell #1 means the next spell
is spell #2 (triggering Stella's exile impulse); on spell #3 (Shock), tapping
Stella copies it on the stack (not cast, so cast triggers don't re-fire) and
both original + copy resolve (4 total damage). -/
#guard
  let g := addToHand (addToHand (addToHand sdsMain stellaLeeWildCard ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩
  let g := addToLibraryTop g forest ⟨0⟩
  let g := withBlueMana (withRedMana g ⟨0⟩ 4) ⟨0⟩ 1
  -- Spell #1: Stella Lee (with haste so we can tap her on spell #3).
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Stella Lee, Wild Card").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := g.createEffect (.keywordsUntilEot (namedPermanent g "Stella Lee, Wild Card").id #[Keyword.haste])
  -- Spell #2: Shock -> triggers Stella Lee's 2nd-spell impulse!
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Shock").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let g := Idle.settle g 20
  let secondExiled := g.objects.any (fun o => o.name == "Forest" && o.zone == .exile)
  -- Spell #3: Shock -> hold priority and tap Stella Lee to copy Shock!
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Shock").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let shockOnStack := g.stack.back!.objectId
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Stella Lee, Wild Card").id 0)
  let g := mustApply g ⟨0⟩ (.target (.card shockOnStack))
  let g := passBoth g -- resolve copy ability -> prompts to choose new targets (decline to keep opp)
  let g := mustApply g ⟨0⟩ .decline
  let g := Idle.settle g 20
  -- 3 shocks total dealt 6 damage -> opponent at 14 life; copy was NOT cast (spellsCast == 3).
  secondExiled && (g.player ⟨1⟩).life == 14 && GameEvent.spellsCast g.events g.turnNumber ⟨0⟩ == 3

/-!
## 76, 77, 107, 253–255, 1279, 1771 — Talon Gates of Madara
-/

/- Ruling 1771 & 254: activating Talon Gates of Madara's `{4}` hand ability puts
it onto the battlefield (triggering its ETB phase-out); if Talon Gates leaves
your hand before that ability resolves, nothing happens. -/
#guard
  let g0 := addPermanent sdsMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 talonGatesOfMadara ⟨0⟩
  let g0 := withGreenMana g0 ⟨0⟩ 4
  let tg := handCardNamed g0 ⟨0⟩ "Talon Gates of Madara"
  let gAct := mustApply g0 ⟨0⟩ (.activate tg.id 2)
  let gAct := mustApply gAct ⟨0⟩ .pay
  -- Normal resolution: Talon Gates enters the battlefield and phases out Grizzly Bears!
  let gNorm := passBoth gAct
  let gNorm := mustApply gNorm ⟨0⟩ (.target (.permanent (namedPermanent gNorm "Grizzly Bears").id))
  let gNorm := passBoth gNorm
  let normOk := onBattlefield gNorm "Talon Gates of Madara" &&
    !onBattlefield gNorm "Grizzly Bears" &&
    gNorm.objects.any (fun o => o.name == "Grizzly Bears" && o.status.phasedOut)
  -- Ruling 1771: if Talon Gates is discarded from hand before the ability resolves, nothing happens!
  let gDisc := (gAct.move tg.id (.graveyard ⟨0⟩) none (verb := some .discard)).1
  let gDisc := passBoth gDisc
  let leftHandNoOp := !onBattlefield gDisc "Talon Gates of Madara" &&
    gDisc.objects.any (fun o => o.name == "Talon Gates of Madara" && o.zone == .graveyard ⟨0⟩)
  normOk && leftHandNoOp

/-!
## 19, 20, 1555 — Tatyova, Benthic Druid
-/

/- Tatyova's Landfall triggers whenever a land enters under your control, gaining
1 life and drawing 1 card. -/
#guard
  let g := addPermanent sdsMain tatyovaBenthicDruid ⟨0⟩ ⟨0⟩
  let g := addToHand g island ⟨0⟩
  let handAfterPlay := (g.player ⟨0⟩).hand.size - 1
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Island").id)
  let g := passBoth g
  (g.player ⟨0⟩).life == 21 && (g.player ⟨0⟩).hand.size == handAfterPlay + 1

/-!
## 1772–1774 — Thada Adel, Acquisitor
-/

/- Rulings 1772–1774: Thada Adel has islandwalk; dealing combat damage searches
the damaged opponent's library for an artifact card, exiles it, shuffles their
library, and lets you play it until end of turn (not during combat without flash,
and it stays exiled if unplayed at end of turn). -/
#guard
  let oppRelic := fromOracle ["Opp Bauble", "{1}", "Artifact"]
  let g := addPermanent sdsMain thadaAdelAcquisitor ⟨0⟩ ⟨0⟩
  let g := addPermanent g island ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addToLibraryTop g oppRelic ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let thada := namedPermanent g "Thada Adel, Acquisitor"
  let bears := namedPermanent g "Grizzly Bears"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[thada.id])
  let g := passBoth g
  -- Islandwalk: Grizzly Bears cannot block Thada Adel!
  let cantBlock := !(g.apply ⟨1⟩ (.declareBlockers #[(bears.id, thada.id)])).isOk
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let g := passBoth g -- combat damage -> Thada triggers
  let g := passBoth g -- resolve trigger -> search opponent's library!
  let relic := (g.objects.find? (fun o => o.name == "Opp Bauble")).get!
  let g := mustApply g ⟨0⟩ (.choosePermanents #[relic.id])
  let exiledOk := g.objects.any (fun o => o.name == "Opp Bauble" && o.zone == .exile)
  -- Ruling 1773: cannot cast sorcery-speed artifact during combat; CAN cast in postcombat main!
  let exObj := (g.objects.find? (fun o => o.name == "Opp Bauble" && o.zone == .exile)).get!
  let cantInCombat := !(withBlueMana g ⟨0⟩ 1 |>.apply ⟨0⟩ (.cast exObj.id)).isOk
  let gMain := withBlueMana (skipTo g .postcombatMain 40) ⟨0⟩ 1
  let gCast := mustApply gMain ⟨0⟩ (.cast exObj.id)
  let gCast := mustApply gCast ⟨0⟩ .pay
  let gCast := passBoth gCast
  let castInMainOk := onBattlefield gCast "Opp Bauble" &&
    gCast.controllerOf (namedPermanent gCast "Opp Bauble") == some ⟨0⟩
  -- Ruling 1774: if not played before turn ends, it remains exiled and permission expires.
  let gNext := skipTo (sdsNextUpkeep (sdsNextUpkeep gMain)) .precombatMain 40
  let staysExiled := gNext.objects.any (fun o => o.name == "Opp Bauble" && o.zone == .exile) &&
    !(withBlueMana gNext ⟨0⟩ 1 |>.apply ⟨0⟩ (.cast exObj.id)).isOk
  cantBlock && exiledOk && cantInCombat && castInMainOk && staysExiled

/-!
## 1775–1777 — Torbran, Thane of Red Fell
-/

/- Rulings 1775–1777:
- Red spell (Shock) deals 2 + 2 = 4 damage to opponent; non-red source is unaffected.
- If all damage is prevented (prevent 2), Torbran's +2 does NOT apply (0 damage dealt).
- Trample: a 5/5 red creature with trample blocked by a 2/2 assigns 2 to blocker
  and 3 to defending player BEFORE adding 2 -> blocker takes 4, defender takes 5! -/
#guard
  let g := addPermanent sdsMain torbranThaneOfRedFell ⟨0⟩ ⟨0⟩
  -- 1775: Shock deals 4 damage to opponent (20 -> 16).
  let gShock := addToHand (withRedMana g ⟨0⟩ 1) shock ⟨0⟩
  let gShock := mustApply gShock ⟨0⟩ (.cast (handCardNamed gShock ⟨0⟩ "Shock").id)
  let gShock := mustApply gShock ⟨0⟩ (.target (.player ⟨1⟩))
  let gShock := mustApply gShock ⟨0⟩ .pay
  let gShock := passBoth gShock
  let shockOk := (gShock.player ⟨1⟩).life == 16
  -- 1776: preventing all 2 damage from Shock prevents Torbran's +2 (opponent stays at 20).
  let gPrev := g.createEffect
    (.prevention { id := { kind := .preventDamageGrantedBy, player := some ⟨1⟩ },
                   kind := .preventNextDamageToPlayer ⟨1⟩ 2 } .untilEndOfTurn)
  let gPrev := addToHand (withRedMana gPrev ⟨0⟩ 1) shock ⟨0⟩
  let gPrev := mustApply gPrev ⟨0⟩ (.cast (handCardNamed gPrev ⟨0⟩ "Shock").id)
  let gPrev := mustApply gPrev ⟨0⟩ (.target (.player ⟨1⟩))
  let gPrev := mustApply gPrev ⟨0⟩ .pay
  let gPrev := passBoth gPrev
  -- Opponent chooses to apply prevention first (preventing 2 -> 0 -> Torbran no longer applies!).
  let gPrev : Game :=
    match gPrev.pending with
    | .chooseReplacement p opts =>
      match opts.find? (fun (rid : ReplacementId) => rid.kind == .preventDamageGrantedBy) with
      | some rid => mustApply gPrev p (.chooseReplacement rid)
      | none => gPrev
    | _ => gPrev
  let prevOk := (gPrev.player ⟨1⟩).life == 20
  -- 1777: 5/5 red trample creature blocked by 2/2 assigns 2 to blocker, 3 to defender -> 4 to blocker, 5 to defender!
  let bigRed := fromOracle ["Red Trample Beast", "{3}{R}{R}", "Creature — Beast", "5/5", "Trample"]
  let gTr := addPermanent (addPermanent g bigRed ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gTr := passBoth (skipTo gTr .beginningOfCombat 40)
  let beast := namedPermanent gTr "Red Trample Beast"
  let bears := namedPermanent gTr "Grizzly Bears"
  let gTr := mustApply gTr ⟨0⟩ (.declareAttackers #[beast.id])
  let gTr := passBoth gTr
  let gTr := mustApply gTr ⟨1⟩ (.declareBlockers #[(bears.id, beast.id)])
  let gTr := passBoth gTr
  let gTr := Idle.settle gTr 20
  let trampleOk := !onBattlefield gTr "Grizzly Bears" && (gTr.player ⟨1⟩).life == 15 &&
    gTr.log.any (·.contains "Red Trample Beast deals 4 combat damage to Grizzly Bears") &&
    gTr.log.any (·.contains "Red Trample Beast tramples for 5 to Nissa")
  shockOk && prevOk && trampleOk


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (1695, "targets an artifact creature, not the player who controls it"),
  (1696, "If the target is legal but not sacrificed"),
  (1697, "will be put onto the stack at the same time"),
  (19, "doesn't trigger if a permanent already on the battlefield becomes a land"),
  (20, "triggers whenever a land you control enters for any reason"),
  (1555, "put them on the stack in any order"),
  (1698, "put a number of +1/+1 counters on it equal to the number it already has"),
  (1699, "without using the word \"mill,\" Bruvac's ability doesn't apply"),
  (1700, "errata to instruct a player to mill cards"),
  (1701, "each opponent mills four times as many cards"),
  (94, "you don't have to find the card if you don't want to"),
  (1702, "triggered ability will resolve before you draw a card from the cycling ability"),
  (1703, "cycling ability and the triggered ability are separate"),
  (1704, "creature's own \"when this creature dies\" triggered abilities"),
  (1705, "causes the ability to trigger twice"),
  (1706, "artifact is put into a graveyard from the battlefield"),
  (1707, "leaves the battlefield\" will trigger twice if that creature leaves the battlefield by dying"),
  (1708, "whenever you sacrifice a creature\" triggers only once"),
  (1709, "land that has become a creature dies"),
  (1710, "at the same time that another permanent you control leaves the battlefield"),
  (1711, "at the same time as Drivnod (including Drivnod itself dying)"),
  (1712, "trigger three times, not four"),
  (1713, "from anywhere\" to trigger twice only if Drivnod and that permanent are both still on the battlefield"),
  (1446, "Activated abilities are written in the form"),
  (1447, "Triggered abilities use the word"),
  (1448, "delayed triggered ability"),
  (1714, "replacement effects, such as a permanent entering the battlefield tapped"),
  (1715, "life-gain or life-loss part simply has no effect"),
  (1716, "payment of any amount of life other than 0 life"),
  (1717, "doesn't prevent damage. Rather, it changes the results"),
  (1718, "trigger whenever damage is dealt to you will still trigger"),
  (1719, "replace having you gain life with some other event won't be able to be applied"),
  (1720, "replace an event with having you gain life"),
  (1721, "set your life total to a certain number"),
  (1722, "exchange life totals with another player"),
  (1723, "damage dealt to you by commanders will still be counted"),
  (1724, "directly related to attacking"),
  (1725, "causes the ability to trigger twice"),
  (995, "resolves before the spell that caused it to trigger"),
  (1726, "legendary supertype, the artifact card type, or the Saga enchantment subtype"),
  (1727, "affects only creatures on the battlefield at the time it resolves"),
  (1728, "target a creature card in any player's graveyard. Its owner will control"),
  (1729, "cumulative with similar effects"),
  (1730, "X is 0 for the purpose of determining its mana value"),
  (1731, "Numeric mana symbols"),
  (1732, "Mana symbols in the text boxes"),
  (1733, "Hybrid mana symbols, monocolored hybrid mana symbols, and Phyrexian mana symbols"),
  (1734, "as the ability resolves"),
  (1735, "can't sacrifice a creature"),
  (1736, "hybrid symbol that is both of those colors is counted just once"),
  (1737, "always a creature card in other zones"),
  (1738, "mana symbols in its mana cost won't be counted"),
  (1739, "including the mana symbols in the mana cost of the God itself"),
  (1740, "loses the type creature and the creature type God"),
  (1741, "regardless of whether they're creatures"),
  (1742, "removed from combat. It won't rejoin combat"),
  (1743, "Counters put on a God remain on it while it's not a creature"),
  (1744, "lose all abilities, its ability that causes it to stop being a creature still applies"),
  (1745, "pay all costs and follow all timing rules"),
  (1746, "triggers whenever you play any cards from exile"),
  (1747, "spell is modal if it has two or more options in a bulleted list"),
  (1748, "Khans of Tarkir"),
  (1749, "number of times you chose a mode for the modal spell you cast"),
  (1750, "can't choose the same mode of Riku's triggered ability more than once"),
  (1751, "pay all costs and follow all normal timing rules for cards played from exile"),
  (1752, "Rishkar can be a target of its own triggered ability"),
  (1753, "can't target the same creature twice"),
  (1754, "any kind of counter on it"),
  (1755, "can't activate any abilities, including mana abilities"),
  (1756, "Activated abilities are written in the form"),
  (1757, "Triggered abilities are unaffected by Sen Triplets"),
  (1758, "replacement effects"),
  (1759, "can't activate abilities of cards in the target opponent's hand"),
  (1760, "doesn't allow you to play more than one land during your turn"),
  (1761, "choose the order that the triggered abilities will resolve in"),
  (1762, "last known existence on the battlefield"),
  (1763, "X is considered to be 0"),
  (403, "divides damage or distributes counters"),
  (1764, "If Stella Lee was the first spell you cast this turn, the next spell you cast this turn is your second spell"),
  (1765, "pay all costs and follow all normal timing rules for cards played from exile"),
  (1766, "choose new ones"),
  (1767, "copy will have the same mode or modes"),
  (1768, "same value of X"),
  (1769, "can't choose to pay any additional costs for the copy"),
  (1770, "created on the stack, so it's not \"cast.\""),
  (76, "attacking or blocking creature that phases out is removed from combat"),
  (77, "for as long as"),
  (107, "remembered when they phase in"),
  (253, "phase back in during their controller's untap step"),
  (254, "treated as though they don't exist"),
  (255, "doesn't cause any \"leaves the battlefield\" abilities"),
  (1279, "Auras and Equipment attached to it also phase out"),
  (1771, "If Talon Gates of Madara isn't still in your hand as that ability resolves, nothing happens"),
  (1772, "must search that player's library (and they must shuffle it)"),
  (1773, "played using the normal timing rules for an artifact"),
  (1774, "If you don't play the card before the turn ends, it simply remains exiled"),
  (1775, "dealt by the same source as the original source of damage"),
  (1776, "If all of the damage is prevented, Torbran's effect no longer applies"),
  (1777, "divide the original amount before adding 2")
] == none

end Mtg.Engine.SdsRulingTests.Part3
end
