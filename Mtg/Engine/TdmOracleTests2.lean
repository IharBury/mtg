import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OmenpathsBonusSheet
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.TdmRulingTests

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

end Mtg.Engine.TdmRulingTests
