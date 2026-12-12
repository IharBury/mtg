import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for FINAL FANTASY (FIN) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for core FIN mechanics:
- **Tiered (`CR 702.183`)** (`Fire Magic`, `Thunder Magic`, rulings `2959`,
  `5542`, `5544`, `5681`, `5748`, `5759`): choose exactly one mode and pay its
  associated additional cost, mana value determined strictly by printed mana
  cost, and free casts (`"without paying its mana cost"`) still require paying
  the chosen mode's additional cost.
- **Meld (`CR 701.42` / `CR 713`)** (`Fang, Fearless l'Cie` + `Vanille,
  Cheerful l'Cie` → `Ragnarok, Divine Deliverance`, rulings `5475`, `5558`,
  `5627`, `5630`, `5631`, `5679`, `5730`, `5734`, `5735`, `5736`, `5737`):
  own-and-control intervening-if, melding into a single untapped object that
  drops prior counters, mana value equal to the sum of both front faces (`7`),
  copies of melded permanents having mana value `0`, immunity to transform
  (`CR 713.1c`), dies trigger and splitting back into both face-up front cards
  via real zone-change events (`CR 713.8`, including `713.8c`/`713.8e`),
  multi-partner selection (`5630`), and non-meld clones staying in exile (`701.42b–c`).
- **Adventure Lands (`CR 716.3d`)** (`Ishgard, the Holy See // Faith & Grief`,
  `Lindblum, Industrial Regency // Mage Siege`, rulings `2046`, `2047`, `2048`,
  `2049`, `2050`, `2051`, `5658`, `5713`): casting as Adventure exiles the card
  and grants play-from-exile permission for the main Land face obeying main-phase
  empty-stack land-play timing; non-Adventure exile does not grant permission;
  Town land subtype and Wizard noncreature-cast trigger.
- **`Esper Origins // Summon: Esper Maduin`** (`5476`, `5488`, `5502`, `5638`,
  `5650`): casting from hand vs. Flashback from graveyard entering transformed
  with a finality counter and lore counter, Chapter II stack-using mana trigger,
  inability to transform into a Sorcery or enter face-up as a Sorcery on blink,
  and finality counter exiling on death.
-/

namespace Mtg.Engine.FinRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def finMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFin2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFin2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## Tiered (`CR 702.183`): `Fire Magic` & `Thunder Magic` (`2959`, `5542`, `5544`, `5681`, `5748`, `5759`) -/

#guard (finRuling 2959).comment.contains "select that mode only if there's a legal target available"
#guard (finRuling 5542).comment.contains "If a spell with tiered is copied"
#guard (finRuling 5544).comment.contains "still choose exactly one mode and pay the associated additional cost"
#guard (finRuling 5681).comment.contains "The mana value of a spell with tiered is determined only by its mana cost"
#guard (finRuling 5748).comment.contains "You choose the mode as you cast the spell with tiered"
#guard (finRuling 5759).comment.contains "You must choose exactly one of the listed modes"

#guard
  -- Fire Magic ({R}, Tiered: {0}->1, {2}->2, {5}->3 damage to each creature):
  -- Choosing mode 1 (Fira, +{2}) requires {2}{R} (rejects {R} alone), keeps MV == 1 on the stack (5681),
  -- kills 2/2 Grizzly Bears, and leaves 3/3 Hill Giant alive with 2 damage marked.
  let g0 := addPermanent (addPermanent (addToHand finMain2 fireMagic ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let fm := handCardNamed g0 ⟨0⟩ "Fire Magic"
  let gShort := mustApply (mustApply (withRedMana g0 ⟨0⟩ 1) ⟨0⟩ (.cast fm.id)) ⟨0⟩ (.chooseMode 1)
  let shortReversed :=
    match gShort.apply ⟨0⟩ .pay with
    | .ok g' => g'.stack.isEmpty && inHand g' ⟨0⟩ "Fire Magic"
    | .error _ => true
  let gPaid := mustApply (mustApply (mustApply (withRedMana g0 ⟨0⟩ 3) ⟨0⟩ (.cast fm.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay
  let mvStillOne :=
    match gPaid.stack.back? with
    | some entry => gPaid.objectManaValue (gPaid.object! entry.objectId) == 1
    | none => false
  let gRes := Idle.settle gPaid 40
  let bearsDied := !onBattlefield gRes "Grizzly Bears" && inGraveyard gRes ⟨1⟩ "Grizzly Bears"
  let giantSurvived := onBattlefield gRes "Hill Giant" && (namedPermanent gRes "Hill Giant").status.damage == 2
  shortReversed && mvStillOne && bearsDied && giantSurvived

#guard
  -- 5544: Casting Fire Magic "without paying its mana cost" from exile still requires paying the
  -- chosen mode's additional cost ({2} for Fira): 0 mana reverses the cast, {2} succeeds!
  let (g0, fmObj) := finMain2.allocObject fireMagic ⟨0⟩ .exile none
  let g0 := addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := g0.createEffect (.playPermission fmObj.id { player := ⟨0⟩, whileExiled := true, withoutManaCost := true })
  let gProp := mustApply (mustApply g0 ⟨0⟩ (.cast fmObj.id)) ⟨0⟩ (.chooseMode 1)
  let freeWithoutModeCostRejected :=
    match gProp.apply ⟨0⟩ .pay with
    | .ok g' => g'.stack.isEmpty && inExile g' "Fire Magic"
    | .error _ => true
  let gPaid := mustApply (gProp.addMana ⟨0⟩ .colorless 2) ⟨0⟩ .pay
  let gRes := Idle.settle gPaid 40
  freeWithoutModeCostRejected && !onBattlefield gRes "Grizzly Bears"

#guard
  -- 2959 & 5681: Thunder Magic ({R}, Tiered target creature: {0}->2, {3}->4, {5}{R}->8):
  -- Cannot be cast when no creatures exist (every mode requires a target); with Hill Giant (3/3),
  -- mode 1 (Thundara, +{3}) kills it while keeping stack MV == 1.
  let gEmpty := withRedMana (addToHand finMain2 thunderMagic ⟨0⟩) ⟨0⟩ 5
  let noTargetRejected := isErrFin2 (gEmpty.apply ⟨0⟩ (.cast (handCardNamed gEmpty ⟨0⟩ "Thunder Magic").id))
  let g0 := withRedMana (addPermanent (addToHand finMain2 thunderMagic ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let tm := handCardNamed g0 ⟨0⟩ "Thunder Magic"
  let hg := namedPermanent g0 "Hill Giant"
  let gPaid := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast tm.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.permanent hg.id))) ⟨0⟩ .pay
  let mvOne :=
    match gPaid.stack.back? with
    | some entry => gPaid.objectManaValue (gPaid.object! entry.objectId) == 1
    | none => false
  let gRes := Idle.settle gPaid 40
  noTargetRejected && mvOne && !onBattlefield gRes "Hill Giant"

/-! ## Meld (`CR 701.42` / `CR 713`): `Fang` + `Vanille` → `Ragnarok, Divine Deliverance` -/

#guard (finRuling 5475).comment.contains "may name the combined back face"
#guard (finRuling 5558).comment.contains "Fang's ability will trigger only once"
#guard (finRuling 5627).comment.contains "colorless unless it has a color indicator"
#guard (finRuling 5630).comment.contains "exile the two cards and meld them"
#guard (finRuling 5631).comment.contains "Tokens, cards that aren't meld cards, or meld cards that don't form a meld pair can't be melded"
#guard (finRuling 5679).comment.contains "The mana value of a melded permanent is the sum of the mana values of its front faces"
#guard (finRuling 5730).comment.contains "own and control Vanille and a creature named Fang, Fearless l'Cie"
#guard (finRuling 5734).comment.contains "Ragnarok, Divine Deliverance"
#guard (finRuling 5735).comment.contains "one new untapped object with no relation to either of the objects"
#guard (finRuling 5736).comment.contains "has only the characteristics of its front face"
#guard (finRuling 5737).comment.contains "has only the characteristics of its combined back face"

#guard
  -- 5730: Intervening-if requires owning AND controlling both Vanille and Fang at beginning of first main.
  -- Missing Fang or controlling opponent-owned Fang does NOT trigger Vanille's meld ability.
  let gUpkeep := emptyHand (emptyHand (skipTo started .upkeep 40) ⟨0⟩) ⟨1⟩
  let gOnlyVanille := addPermanent gUpkeep vanilleCheerfulLCie ⟨0⟩ ⟨0⟩
  let gMainNoFang := skipTo gOnlyVanille .precombatMain 40
  let noFangNoTrig := gMainNoFang.stack.isEmpty && gMainNoFang.pending == .none
  -- Stolen Fang (owner = ⟨1⟩, controller = ⟨0⟩): still must NOT trigger!
  let gStolenFang := addPermanent (addPermanent gUpkeep vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨1⟩ ⟨0⟩
  let gMainStolen := skipTo gStolenFang .precombatMain 40
  let stolenNoTrig := gMainStolen.stack.isEmpty && gMainStolen.pending == .none
  noFangNoTrig && stolenNoTrig

#guard
  -- 5627, 5630, 5679, 5734, 5735, 5737: Full Meld lifecycle!
  -- Own & control Fang (with +1/+1 counter) and Vanille (tapped) -> first main phase triggers ->
  -- pay {3}{B}{G} -> both exile and meld into untapped 7/6 black+green Ragnarok, Divine Deliverance
  -- (no counters, MV == 7 = 3 + 4, immune to transform per CR 713.1c).
  -- Copying Ragnarok produces MV == 0 (5679).
  -- Destroying Ragnarok fires its dies trigger AND splits both face-up cards into ⟨0⟩'s graveyard (5734)!
  let gUpkeep := emptyHand (emptyHand (skipTo started .upkeep 40) ⟨0⟩) ⟨1⟩
  let g0 := addPermanent (addPermanent gUpkeep vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addToGraveyard g0 grizzlyBears ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := plusOnes g0 "Fang, Fearless l'Cie" 2
  let g0 := tapped g0 "Vanille, Cheerful l'Cie"
  let g0 := everyColor g0 ⟨0⟩ 6
  let g1 := skipTo g0 .precombatMain 40
  -- Meld trigger is on stack; pass both so payment prompt appears, then add {3}{B}{G} and accept!
  let g2 := everyColor (passBoth g1) ⟨0⟩ 6
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  let rag := namedPermanent g3 "Ragnarok, Divine Deliverance"
  let meldedStats :=
    !onBattlefield g3 "Fang, Fearless l'Cie" &&
    !onBattlefield g3 "Vanille, Cheerful l'Cie" &&
    !rag.status.tapped &&
    rag.status.plusOnePlusOne == 0 &&
    rag.meldCards.isSome &&
    g3.power rag == 7 && g3.toughness rag == 6 &&
    g3.colors rag == { black := true, green := true } &&
    g3.objectManaValue rag == 7
  -- CR 713.1c: Melded permanent cannot transform
  let gNoTf := g3.transformPermanent ⟨0⟩ (some rag.id)
  let cantTransform := (gNoTf.object! rag.id).name == "Ragnarok, Divine Deliverance" &&
    !(gNoTf.object! rag.id).status.transformed
  -- 5679: A copy of Ragnarok has only the combined back face and mana value 0!
  let (gCopy0, copyBase) := g3.allocObject grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩)
  let gCopy1 := gCopy0.createEffect (.layered (.objects #[copyBase.id]) (.copy (gCopy0.copiableValues rag)) .indefinite)
  let copyMvZero := gCopy1.name (gCopy1.object! copyBase.id) == "Ragnarok, Divine Deliverance" &&
    gCopy1.objectManaValue (gCopy1.object! copyBase.id) == 0
  -- 5734: Destroying Ragnarok triggers its dies ability (destroys Hill Giant + reanimates Grizzly Bears)
  -- AND puts BOTH face-up front cards (Fang + Vanille) into ⟨0⟩'s graveyard!
  let murder : CardDef := fromOracle ["Test Murder", "{B}", "Instant", "Destroy target creature."]
  let gKill := withBlackMana (addToHand g3 murder ⟨0⟩) ⟨0⟩ 2
  let mCard := handCardNamed gKill ⟨0⟩ "Test Murder"
  let gKill := mustApply (mustApply (mustApply gKill ⟨0⟩ (.cast mCard.id)) ⟨0⟩ (.target (.permanent rag.id))) ⟨0⟩ .pay
  let gAfter := Idle.settle gKill 60
  let splitToGy :=
    !onBattlefield gAfter "Ragnarok, Divine Deliverance" &&
    inGraveyard gAfter ⟨0⟩ "Fang, Fearless l'Cie" &&
    inGraveyard gAfter ⟨0⟩ "Vanille, Cheerful l'Cie" &&
    !inGraveyard gAfter ⟨0⟩ "Ragnarok, Divine Deliverance" &&
    !onBattlefield gAfter "Hill Giant" &&
    onBattlefield gAfter "Grizzly Bears"
  meldedStats && cantTransform && copyMvZero && splitToGy

#guard
  -- 5734 (library split): Moving Ragnarok to bottom of library puts BOTH face-up front cards into library!
  let gUpkeep := emptyHand (emptyHand (skipTo started .upkeep 40) ⟨0⟩) ⟨1⟩
  let g0 := everyColor (addPermanent (addPermanent gUpkeep vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let gMeld := Idle.settle (mustApply (everyColor (passBoth (skipTo g0 .precombatMain 40)) ⟨0⟩ 6) ⟨0⟩ .accept) 40
  let rag := namedPermanent gMeld "Ragnarok, Divine Deliverance"
  let libBefore := (gMeld.player ⟨0⟩).library.size
  let (gBot, _) := gMeld.move rag.id (.library ⟨0⟩) (libraryPosition := some .bottom)
  let libAfter := (gBot.player ⟨0⟩).library
  let bothInLib := libAfter.size == libBefore + 2 &&
    libAfter.any (fun id => (gBot.object! id).name == "Fang, Fearless l'Cie") &&
    libAfter.any (fun id => (gBot.object! id).name == "Vanille, Cheerful l'Cie")
  !onBattlefield gBot "Ragnarok, Divine Deliverance" && bothInLib

#guard
  -- 5631: If "Fang" is actually a non-meld Clone copying Fang, paying {3}{B}{G} exiles both and
  -- NEITHER melds — both stay in exile!
  let gUpkeep := emptyHand (emptyHand (skipTo started .upkeep 40) ⟨0⟩) ⟨1⟩
  let g0 := everyColor (addPermanent gUpkeep vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let (g0, fakeFang) := g0.allocObject grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩)
  let g0 := g0.createEffect (.layered (.objects #[fakeFang.id]) (.copy fangFearlessLCie) .indefinite)
  let g1 := skipTo g0 .precombatMain 40
  let g2 := everyColor (passBoth g1) ⟨0⟩ 6
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  !onBattlefield g3 "Ragnarok, Divine Deliverance" &&
    !onBattlefield g3 "Vanille, Cheerful l'Cie" &&
    inExile g3 "Vanille, Cheerful l'Cie" &&
    inExile g3 "Grizzly Bears"

#guard
  -- 5630 / CR 701.42b–c: When more than one matching partner permanent is owned and controlled,
  -- prompt BEFORE exiling either permanent and meld only with the chosen partner!
  -- (A) Two real Fangs: choosing Fang #2 melds Vanille + Fang #2 and leaves Fang #1 on battlefield.
  let noLegend : CardDef := fromOracle ["Test Mirror", "{1}", "Enchantment", "The \"legend rule\" doesn't apply to permanents you control."]
  let gUpkeep := addPermanent (emptyHand (emptyHand (skipTo started .upkeep 40) ⟨0⟩) ⟨1⟩) noLegend ⟨0⟩ ⟨0⟩
  let gA0 := everyColor (addPermanent (addPermanent (addPermanent gUpkeep vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let fangsA := gA0.battlefield.filter (·.name == "Fang, Fearless l'Cie")
  let fang1Id := fangsA[0]!.id
  let fang2Id := fangsA[1]!.id
  let gA1 := mustApply (everyColor (passBoth (skipTo gA0 .precombatMain 40)) ⟨0⟩ 6) ⟨0⟩ .accept
  let promptedBeforeExileA :=
    (match gA1.pending with | .resolutionChoice ⟨0⟩ (.chooseObjects _) => true | _ => false) &&
    onBattlefield gA1 "Vanille, Cheerful l'Cie" &&
    (gA1.findObject? fang1Id).any (·.isOnBattlefield) &&
    (gA1.findObject? fang2Id).any (·.isOnBattlefield)
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ (.choosePermanents #[fang2Id])) 40
  let choseSecondFangOk :=
    onBattlefield gA2 "Ragnarok, Divine Deliverance" &&
    (gA2.findObject? fang1Id).any (·.isOnBattlefield) &&
    (gA2.findObject? fang2Id).isNone
  -- (B) Non-meld Clone copying Fang added EARLIER on battlefield + real Fang added LATER:
  -- Must prompt rather than blindly exiling the Clone!
  -- Choosing real Fang melds into Ragnarok (Clone stays on battlefield);
  -- choosing Clone exiles Vanille + Clone and fails to meld (real Fang stays on battlefield).
  let gB0 := everyColor (addPermanent gUpkeep vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let (gB0, cloneObj) := gB0.allocObject grizzlyBears ⟨0⟩ .battlefield (some ⟨0⟩)
  let gB0 := gB0.createEffect (.layered (.objects #[cloneObj.id]) (.copy fangFearlessLCie) .indefinite)
  let (gB0, realFang) := gB0.allocObject fangFearlessLCie ⟨0⟩ .battlefield (some ⟨0⟩)
  let gB1 := mustApply (everyColor (passBoth (skipTo gB0 .precombatMain 40)) ⟨0⟩ 6) ⟨0⟩ .accept
  let promptedCloneCase :=
    (match gB1.pending with | .resolutionChoice ⟨0⟩ (.chooseObjects _) => true | _ => false) &&
    onBattlefield gB1 "Vanille, Cheerful l'Cie"
  let gBReal := Idle.settle (mustApply gB1 ⟨0⟩ (.choosePermanents #[realFang.id])) 40
  let pickRealMelds :=
    onBattlefield gBReal "Ragnarok, Divine Deliverance" &&
    (gBReal.findObject? cloneObj.id).any (·.isOnBattlefield)
  let gBClone := Idle.settle (mustApply gB1 ⟨0⟩ (.choosePermanents #[cloneObj.id])) 40
  let pickCloneFails :=
    !onBattlefield gBClone "Ragnarok, Divine Deliverance" &&
    inExile gBClone "Vanille, Cheerful l'Cie" &&
    inExile gBClone "Grizzly Bears" &&
    (gBClone.findObject? realFang.id).any (·.isOnBattlefield)
  promptedBeforeExileA && choseSecondFangOk && promptedCloneCase && pickRealMelds && pickCloneFails

#guard
  -- CR 713.8, 713.8c, 713.8e: Second meld card leaves as a real ZoneEvent.moved in the same batch!
  -- 1) CR 713.8 triggers: killing Ragnarok fires "creature dies" ONCE (+1 life) and
  --    "card is put into a graveyard from anywhere" TWICE (+10 * 2 = +20 life -> total +21 life).
  -- 2) CR 713.8c new-object lookup: flickering Ragnarok AND Banishing Light leaving BOTH return
  --    BOTH Fang and Vanille face up to the battlefield.
  -- 3) CR 713.8e zone-change count: "Exile target creature. Draw a card for each card exiled this way."
  --    draws 2 cards when exiling Ragnarok.
  let gUpkeep := emptyHand (emptyHand (skipTo started .upkeep 40) ⟨0⟩) ⟨1⟩
  let g0 := everyColor (addPermanent (addPermanent gUpkeep vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let gMeld := Idle.settle (mustApply (everyColor (passBoth (skipTo g0 .precombatMain 40)) ⟨0⟩ 6) ⟨0⟩ .accept) 40
  let rag := namedPermanent gMeld "Ragnarok, Divine Deliverance"
  -- (1) CR 713.8: dies trigger once (+1), graveyard-arrival trigger twice (+20),
  --     and BOTH Fang and Vanille satisfy graveyard-arrival history predicates!
  let diesWatcher : CardDef := fromOracle ["Dies Watcher", "{1}", "Enchantment", "Whenever a creature dies, you gain 1 life."]
  let gyWatcher : CardDef := fromOracle ["GY Watcher", "{1}", "Enchantment", "Whenever a creature card is put into a graveyard from anywhere, you gain 10 life."]
  let murder : CardDef := fromOracle ["Test Murder", "{B}", "Instant", "Destroy target creature."]
  let gTrig0 := withBlackMana (addToHand (addPermanent (addPermanent gMeld diesWatcher ⟨0⟩ ⟨0⟩) gyWatcher ⟨0⟩ ⟨0⟩) murder ⟨0⟩) ⟨0⟩ 2
  let life0 := life gTrig0 ⟨0⟩
  let mCard := handCardNamed gTrig0 ⟨0⟩ "Test Murder"
  let gTrig1 := Idle.settle (mustApply (mustApply (mustApply gTrig0 ⟨0⟩ (.cast mCard.id)) ⟨0⟩ (.target (.permanent rag.id))) ⟨0⟩ .pay) 60
  let fangGy := graveyardCard gTrig1 ⟨0⟩ "Fang, Fearless l'Cie"
  let vanilleGy := graveyardCard gTrig1 ⟨0⟩ "Vanille, Cheerful l'Cie"
  let histEnv : EvalEnv := { controller := ⟨0⟩ }
  let triggersOk := life gTrig1 ⟨0⟩ == life0 + 21 &&
    inGraveyard gTrig1 ⟨0⟩ "Fang, Fearless l'Cie" && inGraveyard gTrig1 ⟨0⟩ "Vanille, Cheerful l'Cie" &&
    (GameEvent.creaturesToGraveyard gTrig1.events gTrig1.turnNumber).size == 1 &&
    EvalExpr.evalObjectPred gTrig1 histEnv (.live fangGy) (.history .putIntoGraveyardFromAnywhereThisTurn) &&
    EvalExpr.evalObjectPred gTrig1 histEnv (.live vanilleGy) (.history .putIntoGraveyardFromAnywhereThisTurn) &&
    EvalExpr.evalObjectPred gTrig1 histEnv (.live fangGy) (.history .putIntoGraveyardFromBattlefieldThisTurn) &&
    EvalExpr.evalObjectPred gTrig1 histEnv (.live vanilleGy) (.history .putIntoGraveyardFromBattlefieldThisTurn)
  -- (2a) CR 713.8c: flicker returns BOTH front-face cards to the battlefield face up
  let blink : CardDef := fromOracle ["Test Blink", "{W}", "Instant", "Exile target creature you control, then return it to the battlefield under its owner's control."]
  let gBlink0 := everyColor (addToHand gMeld blink ⟨0⟩) ⟨0⟩ 2
  let bCard := handCardNamed gBlink0 ⟨0⟩ "Test Blink"
  let gBlink1 := Idle.settle (mustApply (mustApply (mustApply gBlink0 ⟨0⟩ (.cast bCard.id)) ⟨0⟩ (.target (.permanent rag.id))) ⟨0⟩ .pay) 60
  let blinkReturnedBoth := !onBattlefield gBlink1 "Ragnarok, Divine Deliverance" &&
    onBattlefield gBlink1 "Fang, Fearless l'Cie" && onBattlefield gBlink1 "Vanille, Cheerful l'Cie"
  -- (2b) CR 713.8c: exile-until-source-leaves links BOTH cards and returns BOTH when source leaves
  let oRing : CardDef := fromOracle ["Test O-Ring", "{W}", "Enchantment", "When this enchantment enters, exile target creature until this enchantment leaves the battlefield."]
  let disench : CardDef := fromOracle ["Test Disenchant", "{W}", "Instant", "Destroy target enchantment."]
  let gRing0 := everyColor (addToHand (addToHand gMeld oRing ⟨0⟩) disench ⟨0⟩) ⟨0⟩ 4
  let rCard := handCardNamed gRing0 ⟨0⟩ "Test O-Ring"
  let gRing1 := Idle.settle (mustApply (passBoth (mustApply (mustApply gRing0 ⟨0⟩ (.cast rCard.id)) ⟨0⟩ .pay)) ⟨0⟩ (.target (.permanent rag.id))) 60
  let bothExiledUnderRing := inExile gRing1 "Fang, Fearless l'Cie" && inExile gRing1 "Vanille, Cheerful l'Cie"
  let ringPerm := namedPermanent gRing1 "Test O-Ring"
  let dCard := handCardNamed gRing1 ⟨0⟩ "Test Disenchant"
  let gRing2 := Idle.settle (mustApply (mustApply (mustApply gRing1 ⟨0⟩ (.cast dCard.id)) ⟨0⟩ (.target (.permanent ringPerm.id))) ⟨0⟩ .pay) 60
  let ringReturnedBoth := onBattlefield gRing2 "Fang, Fearless l'Cie" && onBattlefield gRing2 "Vanille, Cheerful l'Cie"
  -- (2c) CR 713.8c: a self-referential LTB/dies ability (`When this creature dies, exile it.`)
  --      follows `.this` into the graveyard and exiles BOTH front-face cards!
  let grantSelfExile : CardDef := fromOracle ["Test Self-Exile Granter", "{1}", "Enchantment",
    "Creatures you control have \"When this creature dies, exile it.\""]
  let gSelf0 := withBlackMana (addToHand (addPermanent gMeld grantSelfExile ⟨0⟩ ⟨0⟩) murder ⟨0⟩) ⟨0⟩ 2
  let mSelf := handCardNamed gSelf0 ⟨0⟩ "Test Murder"
  let gSelf1 := Idle.settle (mustApply (mustApply (mustApply gSelf0 ⟨0⟩ (.cast mSelf.id)) ⟨0⟩ (.target (.permanent rag.id))) ⟨0⟩ .pay) 60
  let selfDiesExiledBoth :=
    !inGraveyard gSelf1 ⟨0⟩ "Fang, Fearless l'Cie" && !inGraveyard gSelf1 ⟨0⟩ "Vanille, Cheerful l'Cie" &&
    inExile gSelf1 "Fang, Fearless l'Cie" && inExile gSelf1 "Vanille, Cheerful l'Cie"
  -- (3) CR 713.8e: exiling Ragnarok counts as 2 cards exiled (`movedCardsCount == 2`)
  --     AND 1 permanent exiled (`movedCount == 1`)!
  let exDraw : CardDef := fromOracle ["Test Exile Draw", "{W}", "Sorcery", "Exile target creature. Draw a card for each card exiled this way."]
  let gCnt0 := everyColor (addToHand gMeld exDraw ⟨0⟩) ⟨0⟩ 2
  let handBefore := handSize gCnt0 ⟨0⟩
  let edCard := handCardNamed gCnt0 ⟨0⟩ "Test Exile Draw"
  let gCnt1 := Idle.settle (mustApply (mustApply (mustApply gCnt0 ⟨0⟩ (.cast edCard.id)) ⟨0⟩ (.target (.permanent rag.id))) ⟨0⟩ .pay) 60
  let countedTwoCards := handSize gCnt1 ⟨0⟩ == handBefore - 1 + 2 &&
    inExile gCnt1 "Fang, Fearless l'Cie" && inExile gCnt1 "Vanille, Cheerful l'Cie"
  let exPermLose : CardDef := fromOracle ["Test Exile Perm Count", "{W}", "Sorcery", "Exile target creature. You lose 1 life for each permanent exiled this way."]
  let gPerm0 := everyColor (addToHand gMeld exPermLose ⟨0⟩) ⟨0⟩ 2
  let lifeBeforePerm := life gPerm0 ⟨0⟩
  let epCard := handCardNamed gPerm0 ⟨0⟩ "Test Exile Perm Count"
  let gPerm1 := Idle.settle (mustApply (mustApply (mustApply gPerm0 ⟨0⟩ (.cast epCard.id)) ⟨0⟩ (.target (.permanent rag.id))) ⟨0⟩ .pay) 60
  let countedOnePerm := life gPerm1 ⟨0⟩ == lifeBeforePerm - 1 &&
    inExile gPerm1 "Fang, Fearless l'Cie" && inExile gPerm1 "Vanille, Cheerful l'Cie"
  triggersOk && blinkReturnedBoth && bothExiledUnderRing && ringReturnedBoth &&
    selfDiesExiledBoth && countedTwoCards && countedOnePerm

#guard
  -- CR 111.6 / 713.8e:
  -- 1) `mergeStepOutcomeResult` and `mergeStepOutcomeOverride` never substitute `movedCount`
  --    for an unset `movedCardsCount?`: token `some 0` stays `some 0`, meld `some 2` stays `some 2`.
  -- 2) Exiling a token with `"for each card exiled this way"` draws 0 cards.
  -- 3) Modified card nouns (`"for each creature card exiled this way"`) count 2 cards for Ragnarok
  --    and 0 cards for a creature token across life gain, card draw, and +1/+1 counters.
  let tokMerged := Game.mergeStepOutcomeResult
    { movedCount := 1, movedCardsCount? := some 0, succeeded := true }
    (some { objects := #[⟨99⟩], movedCount := 1, succeeded := true })
  let meldMerged := Game.mergeStepOutcomeResult
    { movedCount := 1, movedCardsCount? := some 2, succeeded := true }
    (some { objects := #[⟨1⟩, ⟨2⟩, ⟨3⟩], movedCount := 3, succeeded := true })
  let ovMerged := Game.mergeStepOutcomeOverride
    (some { objects := #[⟨1⟩], movedCount := 1, succeeded := true })
    { objects := #[⟨2⟩], movedCount := 1, succeeded := true }
    (appendObjects := true)
  let mergePreserves :=
    tokMerged.movedCardsCount? == some 0 &&
    meldMerged.movedCardsCount? == some 2 &&
    ovMerged.movedCardsCount? == none
  let gUpkeep := emptyHand (emptyHand (skipTo started .upkeep 40) ⟨0⟩) ⟨1⟩
  let g0 := everyColor (addPermanent (addPermanent gUpkeep vanilleCheerfulLCie ⟨0⟩ ⟨0⟩) fangFearlessLCie ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let gMeld := Idle.settle (mustApply (everyColor (passBoth (skipTo g0 .precombatMain 40)) ⟨0⟩ 6) ⟨0⟩ .accept) 40
  let rag := namedPermanent gMeld "Ragnarok, Divine Deliverance"
  let (gWithTok, _) := gMeld.createToken ⟨0⟩ Game.soldier11whiteToken
  let gBase := addPermanent gWithTok grizzlyBears ⟨0⟩ ⟨0⟩
  let tok := namedPermanent gBase "Soldier"
  let bear := namedPermanent gBase "Grizzly Bears"
  let exCardDraw : CardDef := fromOracle ["Test Exile Card Draw", "{W}", "Sorcery",
    "Exile target creature. Draw a card for each card exiled this way."]
  let exCreCardDraw : CardDef := fromOracle ["Test Exile CreCard Draw", "{W}", "Sorcery",
    "Exile target creature. Draw a card for each creature card exiled this way."]
  let exCreCardGain : CardDef := fromOracle ["Test Exile CreCard Gain", "{W}", "Sorcery",
    "Exile target creature. You gain 1 life for each creature card exiled this way."]
  let exCreCardCtr : CardDef := fromOracle ["Test Exile CreCard Ctr", "{W}", "Sorcery",
    "Exile target creature. Put a +1/+1 counter on target creature you control for each creature card exiled this way."]
  -- Token exiled -> 0 cards drawn
  let gTokDraw0 := everyColor (addToHand gBase exCardDraw ⟨0⟩) ⟨0⟩ 2
  let hTok0 := handSize gTokDraw0 ⟨0⟩
  let gTokDraw1 := Idle.settle (mustApply (mustApply (mustApply gTokDraw0 ⟨0⟩ (.cast (handCardNamed gTokDraw0 ⟨0⟩ "Test Exile Card Draw").id)) ⟨0⟩ (.target (.permanent tok.id))) ⟨0⟩ .pay) 60
  let tokCardDrawZero := handSize gTokDraw1 ⟨0⟩ == hTok0 - 1
  -- `"creature card exiled this way"` -> draw 2 on Ragnarok, 0 on token
  let gRagDraw0 := everyColor (addToHand gBase exCreCardDraw ⟨0⟩) ⟨0⟩ 2
  let hRag0 := handSize gRagDraw0 ⟨0⟩
  let gRagDraw1 := Idle.settle (mustApply (mustApply (mustApply gRagDraw0 ⟨0⟩ (.cast (handCardNamed gRagDraw0 ⟨0⟩ "Test Exile CreCard Draw").id)) ⟨0⟩ (.target (.permanent rag.id))) ⟨0⟩ .pay) 60
  let gTokCreDraw0 := everyColor (addToHand gBase exCreCardDraw ⟨0⟩) ⟨0⟩ 2
  let hTokCre0 := handSize gTokCreDraw0 ⟨0⟩
  let gTokCreDraw1 := Idle.settle (mustApply (mustApply (mustApply gTokCreDraw0 ⟨0⟩ (.cast (handCardNamed gTokCreDraw0 ⟨0⟩ "Test Exile CreCard Draw").id)) ⟨0⟩ (.target (.permanent tok.id))) ⟨0⟩ .pay) 60
  let creCardDrawOk := handSize gRagDraw1 ⟨0⟩ == hRag0 - 1 + 2 && handSize gTokCreDraw1 ⟨0⟩ == hTokCre0 - 1
  -- `"creature card exiled this way"` -> gain 2 life on Ragnarok, 0 on token
  let gRagGain0 := everyColor (addToHand gBase exCreCardGain ⟨0⟩) ⟨0⟩ 2
  let lRag0 := life gRagGain0 ⟨0⟩
  let gRagGain1 := Idle.settle (mustApply (mustApply (mustApply gRagGain0 ⟨0⟩ (.cast (handCardNamed gRagGain0 ⟨0⟩ "Test Exile CreCard Gain").id)) ⟨0⟩ (.target (.permanent rag.id))) ⟨0⟩ .pay) 60
  let gTokGain0 := everyColor (addToHand gBase exCreCardGain ⟨0⟩) ⟨0⟩ 2
  let lTok0 := life gTokGain0 ⟨0⟩
  let gTokGain1 := Idle.settle (mustApply (mustApply (mustApply gTokGain0 ⟨0⟩ (.cast (handCardNamed gTokGain0 ⟨0⟩ "Test Exile CreCard Gain").id)) ⟨0⟩ (.target (.permanent tok.id))) ⟨0⟩ .pay) 60
  let creCardGainOk := life gRagGain1 ⟨0⟩ == lRag0 + 2 && life gTokGain1 ⟨0⟩ == lTok0
  -- `"creature card exiled this way"` -> put 2 +1/+1 counters on Bear for Ragnarok, 0 for token
  let gRagCtr0 := everyColor (addToHand gBase exCreCardCtr ⟨0⟩) ⟨0⟩ 2
  let gRagCtr1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gRagCtr0 ⟨0⟩ (.cast (handCardNamed gRagCtr0 ⟨0⟩ "Test Exile CreCard Ctr").id)) ⟨0⟩ (.target (.permanent rag.id))) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 60
  let gTokCtr0 := everyColor (addToHand gBase exCreCardCtr ⟨0⟩) ⟨0⟩ 2
  let gTokCtr1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gTokCtr0 ⟨0⟩ (.cast (handCardNamed gTokCtr0 ⟨0⟩ "Test Exile CreCard Ctr").id)) ⟨0⟩ (.target (.permanent tok.id))) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 60
  let creCardCtrOk :=
    (namedPermanent gRagCtr1 "Grizzly Bears").status.plusOnePlusOne == 2 &&
    (namedPermanent gTokCtr1 "Grizzly Bears").status.plusOnePlusOne == 0
  -- CR 707.2 / 713.8e: A nontoken permanent under a Layer 1 copy effect is STILL a real card
  -- (and a copied melded permanent is STILL 2 cards when exiled!).
  let gCopyBear := gBase.createEffect (.layered (.objects #[bear.id]) (.copy hillGiant) .untilEndOfTurn)
  let gCopyBear0 := everyColor (addToHand gCopyBear exCardDraw ⟨0⟩) ⟨0⟩ 2
  let hCopyBear0 := handSize gCopyBear0 ⟨0⟩
  let gCopyBear1 := Idle.settle (mustApply (mustApply (mustApply gCopyBear0 ⟨0⟩ (.cast (handCardNamed gCopyBear0 ⟨0⟩ "Test Exile Card Draw").id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 60
  let copyCardDrawsOne := (gCopyBear.snapshot bear).isCopy &&
    handSize gCopyBear1 ⟨0⟩ == hCopyBear0 - 1 + 1
  let gCopyRag := gBase.createEffect (.layered (.objects #[rag.id]) (.copy grizzlyBears) .untilEndOfTurn)
  let gCopyRag0 := everyColor (addToHand gCopyRag exCardDraw ⟨0⟩) ⟨0⟩ 2
  let hCopyRag0 := handSize gCopyRag0 ⟨0⟩
  let gCopyRag1 := Idle.settle (mustApply (mustApply (mustApply gCopyRag0 ⟨0⟩ (.cast (handCardNamed gCopyRag0 ⟨0⟩ "Test Exile Card Draw").id)) ⟨0⟩ (.target (.permanent rag.id))) ⟨0⟩ .pay) 60
  let copyMeldDrawsTwo := (gCopyRag.snapshot rag).isCopy &&
    handSize gCopyRag1 ⟨0⟩ == hCopyRag0 - 1 + 2 &&
    inExile gCopyRag1 "Fang, Fearless l'Cie" && inExile gCopyRag1 "Vanille, Cheerful l'Cie"
  mergePreserves && tokCardDrawZero && creCardDrawOk && creCardGainOk && creCardCtrOk &&
    copyCardDrawsOne && copyMeldDrawsTwo

#guard
  -- 5558: Multiple cards leaving your graveyard simultaneously trigger Fang, Fearless l'Cie only once!
  let g0 := addToGraveyard (addToGraveyard (addPermanent finMain2 fangFearlessLCie ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let handBefore := handSize g0 ⟨0⟩
  let lifeBefore := life g0 ⟨0⟩
  let g1 := addToHand g0 (fromOracle ["Test Exile Two", "{B}", "Sorcery", "Exile two target cards from your graveyard."]) ⟨0⟩
  let exCard := handCardNamed g1 ⟨0⟩ "Test Exile Two"
  let bGy := graveyardCard g1 ⟨0⟩ "Grizzly Bears"
  let hGy := graveyardCard g1 ⟨0⟩ "Hill Giant"
  let g2 := mustApply (mustApply (mustApply (withBlackMana g1 ⟨0⟩ 2) ⟨0⟩ (.cast exCard.id)) ⟨0⟩
    (.targets #[.card bGy.id, .card hGy.id])) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  handSize g3 ⟨0⟩ == handBefore + 1 && life g3 ⟨0⟩ == lifeBefore - 1

/-! ## Adventure Lands (`CR 716.3d`): `Ishgard, the Holy See` & `Lindblum, Industrial Regency` -/

#guard (finRuling 2046).comment.contains "non-Adventure characteristics in every zone except the stack"
#guard (finRuling 2049).comment.contains "exiles it instead of putting it into its owner's graveyard as it resolves"
#guard (finRuling 2050).comment.contains "ends up in exile for any other reason"
#guard (finRuling 2051).comment.contains "In the case of any of the five lands in this release"
#guard (finRuling 5658).comment.contains "The Wizard token's ability resolves before the spell that caused it to trigger"
#guard (finRuling 5713).comment.contains "Town is a land type with no special meaning"

#guard
  -- 2049, 2050, 2051, 5713: Cast Faith & Grief (Adventure of Ishgard, the Holy See) returning an
  -- artifact card from graveyard to hand -> Ishgard exiles itself -> play Ishgard from exile as a
  -- tapped Town land (obeying land-play limit); cannot recast Adventure from exile; non-Adventure
  -- exile cannot be played!
  let testArt : CardDef := fromOracle ["Test Relic", "{1}", "Artifact"]
  let g0 := withWhiteMana (addToGraveyard (addToHand finMain2 ishgardTheHolySee ⟨0⟩) testArt ⟨0⟩) ⟨0⟩ 6
  let ish := handCardNamed g0 ⟨0⟩ "Ishgard, the Holy See"
  let rel := graveyardCard g0 ⟨0⟩ "Test Relic"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.castAdventure ish.id)) ⟨0⟩ (.targets #[.card rel.id])) ⟨0⟩ .pay
  let gRes := Idle.settle gCast 40
  let returnedArtifact := inHand gRes ⟨0⟩ "Test Relic"
  let ishExiled := (exiledCopies gRes "Ishgard, the Holy See")[0]!
  let mayPlayFromExile := gRes.mayPlayFromExile ⟨0⟩ ishExiled && !gRes.canCastAdventure ⟨0⟩ ishExiled
  -- Playing Ishgard as land from exile succeeds when land play is available, fails if already used (2051)!
  let gLandUsed := gRes.recordLandPlayed ⟨0⟩
  let blockedWhenLandUsed := isErrFin2 (gLandUsed.apply ⟨0⟩ (.playLand ishExiled.id))
  let gPlayed := mustApply gRes ⟨0⟩ (.playLand ishExiled.id)
  let ishPerm := namedPermanent gPlayed "Ishgard, the Holy See"
  let playedOk := ishPerm.status.tapped && gPlayed.hasSubtype ishPerm (CardSubtype.ofName "Town")
  -- 2050: Exiled by another reason does NOT allow playing from exile
  let (gOtherEx, ishOther) := finMain2.allocObject ishgardTheHolySee ⟨0⟩ .exile none
  let nonAdvRejected := isErrFin2 (gOtherEx.apply ⟨0⟩ (.playLand ishOther.id))
  returnedArtifact && mayPlayFromExile && blockedWhenLandUsed && playedOk && nonAdvRejected

#guard
  -- 5658 & 2049: Lindblum, Industrial Regency // Mage Siege creates 0/1 black Wizard token whose
  -- noncreature cast trigger resolves BEFORE the triggering spell, and allows playing Lindblum from exile.
  let g0 := withRedMana (addToHand finMain2 lindblumIndustrialRegency ⟨0⟩) ⟨0⟩ 6
  let lind := handCardNamed g0 ⟨0⟩ "Lindblum, Industrial Regency"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.castAdventure lind.id)) ⟨0⟩ .pay) 40
  let wizOk := onBattlefield g1 "Wizard" &&
    g1.power (namedPermanent g1 "Wizard") == 0 && g1.toughness (namedPermanent g1 "Wizard") == 1
  let lindEx := (exiledCopies g1 "Lindblum, Industrial Regency")[0]!
  let g2 := mustApply g1 ⟨0⟩ (.playLand lindEx.id)
  let landPlayed := onBattlefield g2 "Lindblum, Industrial Regency"
  -- Cast Shock (noncreature spell): Wizard trigger goes ON TOP of Shock and deals 1 before Shock resolves!
  let g3 := addToHand g2 shock ⟨0⟩
  let sh := handCardNamed g3 ⟨0⟩ "Shock"
  let g4 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let stackHasWizAboveShock := g4.stack.size == 2 && (topOfStack g4).contains "Wizard"
  let g5 := passBoth g4
  let wizResolvedFirst := life g5 ⟨1⟩ == 19 && g5.stack.size == 1 && topOfStack g5 == "Shock"
  let g6 := passBoth g5
  let shockResolvedSecond := life g6 ⟨1⟩ == 17 && g6.stack.isEmpty
  wizOk && landPlayed && stackHasWizAboveShock && wizResolvedFirst && shockResolvedSecond

/-! ## `Esper Origins // Summon: Esper Maduin` (`5476`, `5488`, `5502`, `5638`, `5650`) -/

#guard (finRuling 5476).comment.contains "A sorcery can't be put onto the battlefield and a permanent can't transform into a sorcery"
#guard (finRuling 5488).comment.contains "As a Saga enters, its controller puts a lore counter on it"
#guard (finRuling 5502).comment.contains "a Saga that somehow loses all of its chapter abilities will not be sacrificed"
#guard (finRuling 5638).comment.contains "Saga creatures have two sections to their text boxes"
#guard (finRuling 5650).comment.contains "Summon: Esper Maduin's second chapter ability isn't a mana ability. It uses the stack"

#guard
  -- Cast Esper Origins from hand -> surveil 2, gain 2 life, goes to graveyard (NOT battlefield).
  -- Then cast Esper Origins from graveyard via Flashback {3}{G} -> surveil 2, gain 2 life, enters
  -- transformed as 4/4 green Summon: Esper Maduin with finality counter + 1 lore counter (Ch I reveals
  -- permanent card to hand); Ch II uses the stack (5650); transform is ignored (5476); non-transformed
  -- blink leaves Esper Origins in exile (5476); destroying it exiles it due to finality counter!
  let g0 := withGreenMana (addToHand finMain2 esperOrigins ⟨0⟩) ⟨0⟩ 10
  let eoHand := handCardNamed g0 ⟨0⟩ "Esper Origins"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast eoHand.id)) ⟨0⟩ .pay) 40
  let handCastOk := life g1 ⟨0⟩ == 22 && inGraveyard g1 ⟨0⟩ "Esper Origins" && !onBattlefield g1 "Summon: Esper Maduin"
  -- Put a permanent card on top of library for Chapter I reveal, then Flashback from graveyard!
  let g2 := addToLibraryTop g1 grizzlyBears ⟨0⟩
  let eoGy := graveyardCard g2 ⟨0⟩ "Esper Origins"
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.cast eoGy.id)) ⟨0⟩ .pay
  -- Resolve Flashback: accept surveil putting cards on top (idle defaults), resolve Chapter I
  let g4 := Idle.settle g3 40
  let maduin := namedPermanent g4 "Summon: Esper Maduin"
  let enteredTransformed :=
    maduin.status.transformed &&
    maduin.status.finality == 1 &&
    maduin.status.lore == 1 &&
    g4.power maduin == 4 && g4.toughness maduin == 4 &&
    g4.isCreature maduin && g4.isEnchantment maduin &&
    g4.hasSubtype maduin .saga &&
    life g4 ⟨0⟩ == 24
  -- 5650: Chapter II ("Add {G}{G}.") is NOT a mana ability — adding 2nd lore counter puts it on stack!
  let g5 := (g4.addOneLoreCounter maduin).receivePriority ⟨0⟩
  let ch2UsesStack := !g5.stack.isEmpty
  let greenBefore := (g5.player ⟨0⟩).manaPool.get (.colored .green)
  let g6 := Idle.settle g5 40
  let ch2AddedGG := (g6.player ⟨0⟩).manaPool.get (.colored .green) == greenBefore + 2
  -- 5476 (transform): Attempting to transform Summon: Esper Maduin into Sorcery Esper Origins is ignored!
  let gNoTf := g6.transformPermanent ⟨0⟩ (some maduin.id)
  let refusedTransform := (gNoTf.object! maduin.id).name == "Summon: Esper Maduin" &&
    (gNoTf.object! maduin.id).status.transformed
  -- 5476 (blink non-transformed): Exiling Summon: Esper Maduin and returning front-face-up leaves it in exile!
  let (gEx, exId) := g6.move maduin.id .exile
  let (gRet, _) := gEx.putOntoBattlefield exId ⟨0⟩
  let refusedSorceryEtb := !onBattlefield gRet "Esper Origins" && !onBattlefield gRet "Summon: Esper Maduin" &&
    inExile gRet "Esper Origins"
  -- Finality counter: destroying Summon: Esper Maduin exiles it instead of putting it into graveyard!
  let (gDie, _) := g6.move maduin.id (.graveyard ⟨0⟩)
  let finalityExiled := !inGraveyard gDie ⟨0⟩ "Esper Origins" && inExile gDie "Esper Origins"
  handCastOk && enteredTransformed && ch2UsesStack && ch2AddedGG &&
    refusedTransform && refusedSorceryEtb && finalityExiled

end Mtg.Engine.FinRulingTests
