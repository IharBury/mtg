import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OmenpathsBonusSheet
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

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

#guard uniqueOracleRulingCount == 6357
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

#guard (tdmRuling 6193).comment.contains "An omen card is a creature card in every zone except the stack"
#guard (tdmRuling 6194).comment.contains "the player chooses whether they cast the card normally or as an Omen"
#guard (tdmRuling 6195).comment.contains "Casting a card as an Omen isn't casting it for an alternative cost"
#guard (tdmRuling 6196).comment.contains "its controller shuffles it into its owner's library instead of putting it into its owner's graveyard as it resolves"
#guard (tdmRuling 6197).comment.contains "all of those targets are illegal when the spell tries to resolve"
#guard (tdmRuling 6198).comment.contains "that copy is also an Omen and is shuffled into its owner's library as it resolves"
#guard (tdmRuling 6199).comment.contains "If an Omen spell is countered or an effect causes it to otherwise leave the stack"
#guard (tdmRuling 6200).comment.contains "If an effect instructs you to choose a card name, you may choose the alternative Omen name"
#guard (tdmRuling 6201).comment.contains "If you cast an omen card as an Omen, use only its alternative characteristics"
#guard (tdmRuling 6202).comment.contains "When casting a spell as an Omen, use the alternative characteristics"
#guard (tdmRuling 6279).comment.contains "If the target creature's power becomes greater than 3 before Petty Revenge resolves"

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

#guard (tdmRuling 6203).comment.contains "Although the Warrior tokens enter as attacking creatures, they were never declared as attacking creatures"
#guard (tdmRuling 6205).comment.contains "You choose the player, planeswalker, or battle each Warrior token is attacking"
#guard (tdmRuling 6220).comment.contains "Activating Dalkovan Encampment's last ability creates a delayed triggered ability"
#guard (tdmRuling 6237).comment.contains "Everything that is specified by the effect creating the original token or tokens will also be true"
#guard (tdmRuling 6255).comment.contains "If a permanent can't be sacrificed, you can't choose it for effects or costs"
#guard (tdmRuling 6317).comment.contains "The delayed triggered ability that causes the Warrior tokens created by a mobilize ability to be sacrificed happens only once"
#guard (tdmRuling 6324).comment.contains "The value of X is calculated only once, as Avenger of the Fallen's mobilize ability resolves"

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

#guard (tdmRuling 6206).comment.contains "\"Harmonize [cost]\" means"
#guard (tdmRuling 6207).comment.contains "A spell cast using harmonize will always be exiled afterward"
#guard (tdmRuling 6208).comment.contains "If a card with harmonize is put into your graveyard during your turn"
#guard (tdmRuling 6209).comment.contains "Tapping a creature won't reduce colored mana components of harmonize costs"
#guard (tdmRuling 6210).comment.contains "The mana value of the spell is determined only by its mana cost"
#guard (tdmRuling 6211).comment.contains "You can cast a spell using harmonize even if it was somehow put into your graveyard"
#guard (tdmRuling 6212).comment.contains "You must still follow any timing restrictions and permissions"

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

#guard (tdmRuling 6213).comment.contains "If a noncreature permanent is instructed to endure"
#guard (tdmRuling 6214).comment.contains "If you can't put +1/+1 counters on the creature for any reason as an endure ability resolves"
#guard (tdmRuling 6215).comment.contains "You choose whether to put +1/+1 counters on the creature or create a Spirit token"
#guard (tdmRuling 6245).comment.contains "If Anafenza dies at the same time as one or more other nontoken creatures"
#guard (tdmRuling 6329).comment.contains "If Warden of the Grove is no longer on the battlefield at that time"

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

#guard (tdmRuling 413).comment.contains "The copy is created on the stack, so it's not \"cast.\""
#guard (tdmRuling 6216).comment.contains "Spells that were cast before a permanent with flurry count"
#guard (tdmRuling 6240).comment.contains "Highspire Bell-Ringer can't reduce its own cost"
#guard (tdmRuling 6310).comment.contains "Spells that were cast before Highspire Bell-Ringer entered the battlefield count"
#guard (tdmRuling 6311).comment.contains "Taigam's ability and the copy it creates resolve before the spell it's copying"
#guard (tdmRuling 6315).comment.contains "The copy will have the same targets and modes as the original spell"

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

#guard (tdmRuling 117).comment.contains "Effects that say \"If a [quality] was beheld\" only care"
#guard (tdmRuling 146).comment.contains "If a card in your hand is already revealed"
#guard (tdmRuling 4218).comment.contains "If a cost to cast a spell includes revealing a card"
#guard (tdmRuling 6217).comment.contains "If an effect refers to a \"[subtype] card,\" it refers only to a card that has that subtype"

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

#guard (tdmRuling 6204).comment.contains "If a card with a renew ability is put into your graveyard during your turn"
#guard (tdmRuling 6225).comment.contains "Activating its renew ability doesn't cause any creatures to enter the battlefield"
#guard (tdmRuling 6232).comment.contains "Both of Naga Fleshcrafter's abilities copy exactly what was printed"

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

#guard (tdmRuling 6229).comment.contains "nonlethal damage dealt to a Dragon you control may become lethal"
#guard (tdmRuling 6292).comment.contains "you may put more than one +1/+1 counter on it with the last ability of Call the Spirit Dragons"
#guard (tdmRuling 6318).comment.contains "The last ability will only cause you to win the game if you put a +1/+1 counter on each of five different Dragons with it"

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

#guard (tdmRuling 6262).comment.contains "If another effect (or effects) modifies how much damage the chosen source would deal to you this turn"
#guard (tdmRuling 6304).comment.contains "New Way Forward doesn't target any permanent or player. You choose a source as New Way Forward resolves."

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

#guard (tdmRuling 6333).comment.contains "You can find multicolored cards with Lotuslight Dancers's last ability"
#guard (tdmRuling 6348).comment.contains "You don't have to find all three cards"
#guard (tdmRuling 6226).comment.contains "the target land's controller gets to search for a basic land card even if the target land wasn't destroyed"
#guard (tdmRuling 6281).comment.contains "If the target land is an illegal target as Magmatic Hellkite's last ability tries to resolve"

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

#guard (tdmRuling 348).comment.contains "You may choose to discard your hand even if your hand contains zero cards"
#guard (tdmRuling 6250).comment.contains "If Hundred-Battle Veteran is countered after being cast from your graveyard"
#guard (tdmRuling 6251).comment.contains "If Karakyk Guardian leaves the battlefield and returns"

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

end Mtg.Engine.TdmRulingTests.Part4
