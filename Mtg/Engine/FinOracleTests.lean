import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from FinOracleTests.lean
/-!
# Magic: The Gathering—FINAL FANTASY (FIN) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering—FINAL FANTASY*
(FIN) is recorded in `uniqueOracleRulings`. Full FIN catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for FIN rulings and mechanics live in
`Mtg.Engine.FinOracleTests2`, `Mtg.Engine.FinOracleTests3`,
`Mtg.Engine.FinOracleTests4`, and `Mtg.Engine.Tests.FinalFantasy`.
-/

namespace Mtg.Engine.FinRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueFinOracleRulingCount == 392
#guard uniqueFinOracleRulings.all (fun r => (finRuling r.id).id == r.id)
#guard uniqueFinOracleRulings.all (fun r => r.sets.any (· == "fin"))
#guard (uniqueFinOracleRulings.filter (fun r => r.id ≥ 5471)).size == 296

end Mtg.Engine.FinRulingTests.Part1

-- Merged from FinOracleTests2.lean
/-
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

namespace Mtg.Engine.FinRulingTests.Part2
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

end Mtg.Engine.FinRulingTests.Part2

-- Merged from FinOracleTests3.lean
/-
# Engine behavior for FINAL FANTASY (FIN) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for flagship FIN legends and
artifacts:
- **`Absolute Virtue`** (`5633`): uncounterable spell, player protection from
  opponent spells and combat damage, and protection from controllerless objects
  owned by opponents (such as cards in an opponent's graveyard).
- **`Ancient Adamantoise`** (`5507`, `5600`, `5621`): redirects damage from you
  and other permanents you control, retains marked damage across cleanup steps,
  loses marked damage during cleanup when phased out, loses marked damage on
  regeneration, and exiles itself to create ten tapped Treasures on death.
- **`Edgar, King of Figaro`** (`5547`, `5609`, `5647`): ETB artifact draw,
  first coin-flip action each turn forces all coins in that flip to heads
  (even multi-coin flips), second flip in the same turn is not forced, and
  flipping before Edgar enters consumes the turn's first flip.
- **`The Masamune` + `Sephiroth, Fabled SOLDIER // Sephiroth, One-Winged
  Angel`** (`1708`, `5483`, `5527`, `5536`, `5594`, `5608`, `5676`, `5678`,
  `5693`): 4th death transforms Sephiroth and creates the command-zone emblem
  (entering back-face-up without transforming creates no emblem), `The Masamune`
  doubles equipped creature and owned-emblem dies triggers, and two copies of
  `The Masamune` cause three triggers rather than four.
- **`The Wandering Minstrel`** (`5531`, `5538`, `5657`, `5703`): CR 616.1
  choice on enters-tapped lands, direct tapped land placement entering untapped,
  five-Towns intervening-if Elemental creation, and `{3}{W}{U}{B}{R}{G}`
  Town-count pump.
- **`Gogo, Master of Mimicry`** (`391`, `415`, `5515`, `5516`, `5665`, `5686`):
  `X = 0` rejected, copying untargeted activated/triggered abilities `X` times
  on top of the stack, and Gogo's own ability marked `abilityCantBeCopied`.
- **`The Darkness Crystal`** (`5530`, `5537`, `5666`, `5705`, `5741`): black
  spell generic cost reduction, opponent nontoken death replaced with exile +
  2 life (suppressing dies triggers), opponent tokens dying normally, and
  linked reanimation tapped with two `+1/+1` counters.
- **`Ultima, Origin of Oblivion`** (`5662`, `5717`): blight counter strips all
  land types and abilities while preserving non-land types/supertypes and
  granting `{T}: Add {C}`, plus stackless triggered mana ability adding an
  extra `{C}`.
-/

namespace Mtg.Engine.FinRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def finMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFin3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFin3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Absolute Virtue` (`5633`) -/

#guard (finRuling 5633).comment.contains "If an object has no controller (such as a card in a graveyard), its owner is considered its controller"

#guard
  -- 5633: Absolute Virtue can't be countered; on battlefield, ⟨0⟩ has protection from opponent spells,
  -- opponent combat damage, AND opponent-owned controllerless graveyard cards (not own cards)!
  let g0 := everyColor (addToHand (addToHand finMain3 absoluteVirtue ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 8
  let g0 := withBlueMana g0 ⟨1⟩ 4
  let avHand := handCardNamed g0 ⟨0⟩ "Absolute Virtue"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast avHand.id)) ⟨0⟩ .pay
  let avStackId := gCast.stack.back!.objectId
  -- Opponent tries to Counterspell Absolute Virtue -> resolves without countering!
  let gPass := mustApply gCast ⟨0⟩ .pass
  let csHand := handCardNamed gPass ⟨1⟩ "Counterspell"
  let gCtr := mustApply (mustApply (mustApply gPass ⟨1⟩ (.cast csHand.id)) ⟨1⟩ (.target (.card avStackId))) ⟨1⟩ .pay
  let gRes := Idle.settle gCtr 40
  let uncounterableOk := onBattlefield gRes "Absolute Virtue"
  -- Protection from opponent's Shock targeting ⟨0⟩ (illegal target) & opponent graveyard card (5633)
  let gProt := addToGraveyard (addToGraveyard (addToHand (addToHand gRes shock ⟨1⟩) shock ⟨0⟩) mountain ⟨1⟩) mountain ⟨0⟩
  let gProt := withRedMana (withRedMana gProt ⟨1⟩ 2) ⟨0⟩ 2
  let oppShock := handCardNamed gProt ⟨1⟩ "Shock"
  let gOppTurn := mustApply gProt ⟨0⟩ .pass
  let oppShockRejected := isErrFin3
    ((gOppTurn.apply ⟨1⟩ (.cast oppShock.id)).bind fun g => g.apply ⟨1⟩ (.target (.player ⟨0⟩)))
  let oppGyCard := graveyardCard gProt ⟨1⟩ "Mountain"
  let ownGyCard := graveyardCard gProt ⟨0⟩ "Mountain"
  let protFromOppGy := gProt.playerProtectedFrom ⟨0⟩ (some oppGyCard)
  let notProtFromOwnGy := !gProt.playerProtectedFrom ⟨0⟩ (some ownGyCard)
  uncounterableOk && oppShockRejected && protFromOppGy && notProtFromOwnGy

/-! ## `Ancient Adamantoise` (`5507`, `5600`, `5621`) -/

#guard (finRuling 5507).comment.contains "Effects that remove all damage from a permanent (such as regeneration) will still remove damage from Ancient Adamantoise"
#guard (finRuling 5600).comment.contains "If you control more than one Ancient Adamantoise, you choose which redirection effect to apply"
#guard (finRuling 5621).comment.contains "phased out with damage marked on it, Ancient Adamantoise's second ability won't apply"

#guard
  -- Ancient Adamantoise redirects player & creature damage to itself, retains damage across cleanup,
  -- clears damage if phased out during cleanup (5621), clears damage on regeneration (5507),
  -- and exiles itself + creates 10 tapped Treasures when it dies!
  let g0 := addPermanent (addPermanent finMain3 ancientAdamantoise ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand (addToHand g0 shock ⟨1⟩) shock ⟨1⟩) ⟨1⟩ 4
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sh1 := handCardNamed g1 ⟨1⟩ "Shock"
  -- Opponent Shocks ⟨0⟩ -> redirected to Ancient Adamantoise!
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast sh1.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let adam2 := namedPermanent g2 "Ancient Adamantoise"
  let redirPlayerOk := life g2 ⟨0⟩ == 20 && adam2.status.damage == 2
  -- Opponent Shocks Hill Giant -> redirected to Ancient Adamantoise (total 4)!
  let g2p := mustApply g2 ⟨0⟩ .pass
  let sh2 := handCardNamed g2p ⟨1⟩ "Shock"
  let hg := namedPermanent g2p "Hill Giant"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2p ⟨1⟩ (.cast sh2.id)) ⟨1⟩ (.target (.permanent hg.id))) ⟨1⟩ .pay) 40
  let redirPermOk := (namedPermanent g3 "Hill Giant").status.damage == 0 &&
    (namedPermanent g3 "Ancient Adamantoise").status.damage == 4
  -- Cross cleanup step into opponent's precombat main -> Ancient Adamantoise KEEPS 4 damage!
  let gNextTurn := skipTo (passBoth (skipTo g3 .end 60)) .precombatMain 60
  let keptAcrossCleanup := (namedPermanent gNextTurn "Ancient Adamantoise").status.damage == 4
  -- 5621: If phased out during cleanup, damage IS removed!
  let adamId := (namedPermanent g3 "Ancient Adamantoise").id
  let gPhased := g3.record (GameEvent.phasedOut g3.turnNumber (g3.snapshot (g3.object! adamId)) (cause := .turnBased .phaseInOut))
  let gPhasedNext := skipTo (passBoth (skipTo gPhased .end 60)) .precombatMain 60
  let phasedCleared := (gPhasedNext.object! adamId).status.damage == 0
  -- 5507: Regenerating Ancient Adamantoise clears marked damage!
  let regenSpell : CardDef := fromOracle ["Test Regen", "{G}", "Instant", "Regenerate target creature."]
  let murder : CardDef := fromOracle ["Test Kill", "{B}", "Instant", "Destroy target creature."]
  let gReg0 := withBlackMana (withGreenMana (addToHand (addToHand g3 regenSpell ⟨0⟩) murder ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let regC := handCardNamed gReg0 ⟨0⟩ "Test Regen"
  let gReg1 := Idle.settle (mustApply (mustApply (mustApply gReg0 ⟨0⟩ (.cast regC.id)) ⟨0⟩ (.target (.permanent adamId))) ⟨0⟩ .pay) 40
  let killC := handCardNamed gReg1 ⟨0⟩ "Test Kill"
  let gReg2 := Idle.settle (mustApply (mustApply (mustApply gReg1 ⟨0⟩ (.cast killC.id)) ⟨0⟩ (.target (.permanent adamId))) ⟨0⟩ .pay) 40
  let regenCleared := onBattlefield gReg2 "Ancient Adamantoise" &&
    (namedPermanent gReg2 "Ancient Adamantoise").status.damage == 0
  -- Dies trigger: exiles Ancient Adamantoise and creates 10 tapped Treasure tokens!
  let gDie0 := withBlackMana (addToHand g3 murder ⟨0⟩) ⟨0⟩ 2
  let killD := handCardNamed gDie0 ⟨0⟩ "Test Kill"
  let gDie1 := Idle.settle (mustApply (mustApply (mustApply gDie0 ⟨0⟩ (.cast killD.id)) ⟨0⟩ (.target (.permanent adamId))) ⟨0⟩ .pay) 40
  let treasures := gDie1.battlefield.filter (fun o => o.name == "Treasure" && o.status.tapped)
  let diesOk := !onBattlefield gDie1 "Ancient Adamantoise" && inExile gDie1 "Ancient Adamantoise" &&
    treasures.size == 10
  redirPlayerOk && redirPermOk && keptAcrossCleanup && phasedCleared && regenCleared && diesOk

/-! ## `Edgar, King of Figaro` (`5547`, `5609`, `5647`) -/

#guard (finRuling 5547).comment.contains "If an effect tells you to flip multiple coins at once and you haven't flipped one or more coins already during that turn"
#guard (finRuling 5609).comment.contains "Ignore the actual results of the coin or coins flipped"
#guard (finRuling 5647).comment.contains "Edgar's last ability can cause you to win coin flips"

#guard
  -- 5547 & 5609: First multi-coin flip of the turn while controlling Edgar forces ALL coins to heads!
  -- Using Ral Zarek, Guest Lecturer's −7 (the exact Gatherer ruling 5547 example: flip 5 coins,
  -- opponent skips a turn per heads):
  -- 1st activation with Edgar -> opponent skips all 5 turns (all 5 forced heads!).
  -- Pre-flipped earlier this turn -> NOT forced heads; records 5 more flips (total 6).
  let g0 := addPermanent (addPermanent finMain3 edgarKingOfFigaro ⟨0⟩ ⟨0⟩) ralZarekGuestLecturer ⟨0⟩ ⟨0⟩
  let ral0 := namedPermanent g0 "Ral Zarek, Guest Lecturer"
  let g0 := g0.addCounters ral0 .loyalty 7
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate ral0.id 3)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let firstFlipAllFiveHeads := (g1.player ⟨1⟩).skippedTurns == 5
  let flipEventCount := (g1.events.filter fun ev =>
    match ev.change with | .rules (.player (.coinFlipped p _)) => p == ⟨0⟩ | _ => false).size
  let recordedFive := flipEventCount == 5
  -- Pre-flipped earlier this turn: record a coin flip before activating Ral −7 -> total 6 flips
  let gPre := g0.record (GameEvent.coinFlipped g0.turnNumber ⟨0⟩ true (.gameRule .spellCast))
  let gPre1 := Idle.settle (mustApply (mustApply gPre ⟨0⟩ (.activate ral0.id 3)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let preFlipOk := (gPre1.player ⟨1⟩).skippedTurns ≤ 5 &&
    (gPre1.events.filter fun ev =>
      match ev.change with | .rules (.player (.coinFlipped p _)) => p == ⟨0⟩ | _ => false).size == 6
  -- Verify Edgar's ETB also draws for each artifact you control
  let testArt : CardDef := fromOracle ["Test Artifact", "{1}", "Artifact"]
  let gEtb0 := addPermanent (addPermanent finMain3 testArt ⟨0⟩ ⟨0⟩) testArt ⟨0⟩ ⟨0⟩
  let handBefore := handSize gEtb0 ⟨0⟩
  let gEtb1 := Idle.settle (enterPermanent gEtb0 edgarKingOfFigaro ⟨0⟩) 40
  let etbDrewTwo := handSize gEtb1 ⟨0⟩ == handBefore + 2
  firstFlipAllFiveHeads && recordedFive && preFlipOk && etbDrewTwo

/-! ## `The Masamune` + `Sephiroth, Fabled SOLDIER // Sephiroth, One-Winged Angel` (`5527`, `5536`, `5594`, `5608`, `5676`) -/

#guard (finRuling 5527).comment.contains "If Sephiroth, Fabled SOLDIER and one or more other creatures die at the same time"
#guard (finRuling 5536).comment.contains "including the equipped creature itself dying"
#guard (finRuling 5594).comment.contains "enters the battlefield with its back face up, it didn't transform, so you won't get an emblem"
#guard (finRuling 5608).comment.contains "trigger three times, not four"
#guard (finRuling 5676).comment.contains "equipped creature's own \"when this creature dies\" triggered abilities"

#guard
  -- Sephiroth transforms on 4th death resolution this turn AND creates the command-zone emblem!
  -- Equipping The Masamune to a creature causes the emblem's dies trigger to trigger TWICE (drain 2)!
  -- Two copies of The Masamune cause it to trigger THREE times (drain 3), not four (5608)!
  -- Entering directly back-face-up without transforming does NOT create an emblem (5594)!
  let wrath : CardDef := fromOracle ["Test Kill One", "{B}", "Instant", "Destroy target creature."]
  let g0 := addPermanent finMain3 sephirothFabledSOLDIER ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := everyColor g0 ⟨0⟩ 10
  -- Kill 4 opposing Grizzly Bears one by one so Sephiroth's trigger resolves 4 times!
  let killOne := fun (g : Game) =>
    let g := addToHand g wrath ⟨0⟩
    let k := handCardNamed g ⟨0⟩ "Test Kill One"
    let b := namedPermanent g "Grizzly Bears"
    Idle.settle (mustApply (mustApply (mustApply g ⟨0⟩ (.cast k.id)) ⟨0⟩ (.target (.permanent b.id))) ⟨0⟩ .pay) 40
  let g4 := killOne (killOne (killOne (killOne g0)))
  let sephTransformed := onBattlefield g4 "Sephiroth, One-Winged Angel" &&
    !onBattlefield g4 "Sephiroth, Fabled SOLDIER"
  let hasEmblem := g4.objects.any (fun o => o.zone == .command && o.owner == ⟨0⟩ && !o.printed.triggeredAbilities.isEmpty)
  let drainedFour := life g4 ⟨1⟩ == 16 && life g4 ⟨0⟩ == 24
  -- Attach The Masamune to Sephiroth, One-Winged Angel -> next creature death triggers emblem TWICE (drain 2)!
  let seph := namedPermanent g4 "Sephiroth, One-Winged Angel"
  let (g5, masa1) := g4.allocObject theMasamune ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some seph.id)
  let g5 := addPermanent g5 grizzlyBears ⟨1⟩ ⟨1⟩
  let g6 := killOne g5
  let masamuneDoubledEmblem := life g6 ⟨1⟩ == 14 && life g6 ⟨0⟩ == 26
  -- 5608: A second (nonlegendary) Masamune attached to another creature makes emblem trigger THREE times (drain 3), not four!
  let nonLegMasa : CardDef := { theMasamune with supertypes := #[] }
  let g7 := addPermanent (addPermanent g6 hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let hg := namedPermanent g7 "Hill Giant"
  let (g7, _) := g7.allocObject nonLegMasa ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some hg.id)
  let g8 := killOne g7
  let twoMasamunesTriple := life g8 ⟨1⟩ == 11 && life g8 ⟨0⟩ == 29
  -- 5594: Entering directly back-face-up does NOT create an emblem!
  let (gDirect, sObj) := finMain3.allocObject sephirothFabledSOLDIER ⟨0⟩ (.outside ⟨0⟩) none
  let (gDirect, sId) := gDirect.putOntoBattlefield sObj.id ⟨0⟩ (nightBack := true)
  let gDirect := Idle.settle (gDirect.afterPermanentEnters (gDirect.object! sId)) 40
  let directNoEmblem := onBattlefield gDirect "Sephiroth, One-Winged Angel" &&
    !gDirect.objects.any (fun o => o.zone == .command && o.owner == ⟨0⟩)
  let _ := masa1
  sephTransformed && hasEmblem && drainedFour && masamuneDoubledEmblem && twoMasamunesTriple && directNoEmblem

/-! ## `The Wandering Minstrel` (`5531`, `5538`, `5657`, `5703`) -/

#guard (finRuling 5538).comment.contains "you choose the order in which that ability's effect and The Wandering Minstrel's effect apply"
#guard (finRuling 5657).comment.contains "checks at the moment it would trigger to see if you control five or more Towns"
#guard (finRuling 5703).comment.contains "The value of X is calculated only once"

#guard
  -- 5538: Playing an enters-tapped land (Ishgard, the Holy See) with The Wandering Minstrel gives
  -- CR 616.1 ordering choice allowing it to enter UNTAPPED; putting a basic Forest onto battlefield
  -- tapped via effect (no replacement on Forest) enters UNTAPPED automatically!
  let g0 := addToHand (addPermanent finMain3 theWanderingMinstrel ⟨0⟩ ⟨0⟩) ishgardTheHolySee ⟨0⟩
  let ish := handCardNamed g0 ⟨0⟩ "Ishgard, the Holy See"
  let gPlay := mustApply g0 ⟨0⟩ (.playLand ish.id)
  let gEnteredUntapped :=
    match gPlay.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      -- Applying entersTappedSelf first lets entersUntapped apply second -> enters untapped!
      match cs.find? (fun c => c.kind == .entersTappedSelf) with
      | some rid => Idle.settle (mustApply gPlay ⟨0⟩ (.chooseReplacement rid)) 20
      | none => gPlay
    | _ => gPlay
  let entersTappedCanBeUntapped := onBattlefield gEnteredUntapped "Ishgard, the Holy See" &&
    !(namedPermanent gEnteredUntapped "Ishgard, the Holy See").status.tapped
  -- Direct put onto battlefield tapped (no replacement on Forest) -> enters untapped!
  let (gPut0, forObj) := g0.allocObject forest ⟨0⟩ (.library ⟨0⟩) none
  let (gPut1, forId) := gPut0.putOntoBattlefield forObj.id ⟨0⟩ (tapped := true)
  let directTappedEntersUntapped := !(gPut1.object! forId).status.tapped
  -- 5657 & 5703: 4 Towns -> no combat trigger; 5 Towns -> creates 2/2 all-colors Elemental token,
  -- and activated ability gives other creatures +5/+5!
  let g4T := addPermanent (addPermanent (addPermanent (addPermanent g0 ishgardTheHolySee ⟨0⟩ ⟨0⟩) ishgardTheHolySee ⟨0⟩ ⟨0⟩) ishgardTheHolySee ⟨0⟩ ⟨0⟩) ishgardTheHolySee ⟨0⟩ ⟨0⟩
  let g4Comb := skipTo g4T .beginningOfCombat 40
  let fourNoTrigger := g4Comb.stack.isEmpty
  let g5T := addPermanent (addPermanent g4T ishgardTheHolySee ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g5Comb := Idle.settle (skipTo g5T .beginningOfCombat 40) 40
  let createdElem := onBattlefield g5Comb "Elemental" &&
    g5Comb.power (namedPermanent g5Comb "Elemental") == 2 &&
    (g5Comb.colors (namedPermanent g5Comb "Elemental")) ==
      { white := true, blue := true, black := true, red := true, green := true }
  let gPump0 := everyColor g5T ⟨0⟩ 6
  let wm := namedPermanent gPump0 "The Wandering Minstrel"
  let gPump1 := Idle.settle (mustApply (mustApply gPump0 ⟨0⟩ (.activate wm.id 0)) ⟨0⟩ .pay) 40
  let bearsPumped5 := gPump1.power (namedPermanent gPump1 "Grizzly Bears") == 7 &&
    gPump1.toughness (namedPermanent gPump1 "Grizzly Bears") == 7 &&
    gPump1.power (namedPermanent gPump1 "The Wandering Minstrel") == 1
  entersTappedCanBeUntapped && directTappedEntersUntapped && fourNoTrigger && createdElem && bearsPumped5

/-! ## `Gogo, Master of Mimicry` (`5515`, `5516`, `5665`, `5686`) -/

#guard (finRuling 5515).comment.contains "can copy any activated or triggered ability on the stack, not just one with targets"
#guard (finRuling 5686).comment.contains "The source of the copy from Gogo's ability is the same as the source of the original ability"

#guard
  -- 5515: Gogo ({X}{X}, {T}) copies an untargeted activated ability X times (X=2 -> 3 total draws),
  -- rejects X = 0, and marks its own ability `abilityCantBeCopied` so it cannot be copied!
  let drawRelic : CardDef := fromOracle ["Test Draw Relic", "{1}", "Artifact", "{1}: Draw a card."]
  let g0 := readyCreaturesFin3 (everyColor (addPermanent (addPermanent finMain3 gogoMasterOfMimicry ⟨0⟩ ⟨0⟩) drawRelic ⟨0⟩ ⟨0⟩) ⟨0⟩ 8)
  let relic := namedPermanent g0 "Test Draw Relic"
  let gogo := namedPermanent g0 "Gogo, Master of Mimicry"
  let handBefore := handSize g0 ⟨0⟩
  -- Activate relic's "{1}: Draw a card." (stays on stack while ⟨0⟩ retains priority)
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate relic.id 0)) ⟨0⟩ .pay
  let abStackId := g1.stack.back!.objectId
  -- X = 0 rejected!
  let xZeroRejected := isErrFin3
    ((g1.apply ⟨0⟩ (.activate gogo.id 0)).bind fun g => g.apply ⟨0⟩ (.chooseX 0))
  -- X = 2 targeting relic's ability on stack -> pays {4}, puts 2 copies on top -> 3 total cards drawn!
  let g2 := mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate gogo.id 0)) ⟨0⟩ (.chooseX 2))
    ⟨0⟩ (.target (.card abStackId))) ⟨0⟩ .pay
  -- Gogo's own ability on the stack is marked abilityCantBeCopied!
  let gogoStackObj := g2.object! g2.stack.back!.objectId
  let markedCantCopy := gogoStackObj.abilityCantBeCopied
  let gRes := Idle.settle g2 40
  let drewThree := handSize gRes ⟨0⟩ == handBefore + 3
  xZeroRejected && markedCantCopy && drewThree

/-! ## `The Darkness Crystal` (`5530`, `5537`, `5666`, `5705`, `5741`) -/

#guard (finRuling 5537).comment.contains "If a creature token an opponent controls dies, it goes to that player's graveyard as normal"
#guard (finRuling 5666).comment.contains "applies only to generic mana in the total cost of black spells"
#guard (finRuling 5741).comment.contains "abilities that trigger whenever a nontoken creature an opponent control dies won't trigger"

#guard
  -- 5666 & 5705: Black spells cost {1} less generic mana (Fang {2}{B} costs {1}{B}, MV remains 3).
  -- 5741: Opponent nontoken creature dying is exiled instead, ⟨0⟩ gains 2 life, dies trigger suppressed.
  -- 5537: Opponent creature TOKEN dying goes to graveyard normally (no 2 life gained).
  -- Activated {4}{B}{B}, {T} returns exiled creature tapped under ⟨0⟩'s control with two +1/+1 counters!
  let dyingWatcher : CardDef := fromOracle [
    "Test Dying Watcher", "{1}{G}", "Creature — Elf", "2/2",
    "When this creature dies, you gain 5 life."
  ]
  let killSpell : CardDef := fromOracle ["Test Doom", "{B}", "Instant", "Destroy target creature."]
  let g0 := addPermanent finMain3 theDarknessCrystal ⟨0⟩ ⟨0⟩
  -- Cost reduction check: Fang ({2}{B}) castable with just {1}{B}!
  let gCost := withBlackMana (addToHand g0 fangFearlessLCie ⟨0⟩) ⟨0⟩ 2
  let fangHand := handCardNamed gCost ⟨0⟩ "Fang, Fearless l'Cie"
  let gCostPaid := mustApply (mustApply gCost ⟨0⟩ (.cast fangHand.id)) ⟨0⟩ .pay
  let mvStill3 := gCostPaid.objectManaValue (gCostPaid.object! gCostPaid.stack.back!.objectId) == 3
  -- Opponent nontoken Dying Watcher destroyed -> exiled instead, ⟨0⟩ gains 2 life, ⟨1⟩ does NOT gain 5!
  let g1 := everyColor (addToHand (addPermanent g0 dyingWatcher ⟨1⟩ ⟨1⟩) killSpell ⟨0⟩) ⟨0⟩ 8
  let dw := namedPermanent g1 "Test Dying Watcher"
  let ks1 := handCardNamed g1 ⟨0⟩ "Test Doom"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast ks1.id)) ⟨0⟩ (.target (.permanent dw.id))) ⟨0⟩ .pay) 40
  let nontokenExiled := !inGraveyard g2 ⟨1⟩ "Test Dying Watcher" && inExile g2 "Test Dying Watcher" &&
    life g2 ⟨0⟩ == 22 && life g2 ⟨1⟩ == 20
  -- Opponent creature token destroyed -> goes to graveyard normally, ⟨0⟩ stays at 22 life (5537)!
  let (g3, tokObj) := g2.allocObject { grizzlyBears with isToken := true } ⟨1⟩ .battlefield (some ⟨1⟩)
  let g3 := addToHand g3 killSpell ⟨0⟩
  let ks2 := handCardNamed g3 ⟨0⟩ "Test Doom"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast ks2.id)) ⟨0⟩ (.target (.permanent tokObj.id))) ⟨0⟩ .pay) 40
  let tokenNotExiled := life g4 ⟨0⟩ == 22 && !inExile g4 "Grizzly Bears"
  -- Activate The Darkness Crystal ({4}{B}{B}, {T}) targeting exiled Test Dying Watcher!
  let dc := namedPermanent g4 "The Darkness Crystal"
  let exDw := (exiledCopies g4 "Test Dying Watcher")[0]!
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.target (.card exDw.id))) ⟨0⟩ .pay) 40
  let reanimated := onBattlefield g5 "Test Dying Watcher" &&
    (namedPermanent g5 "Test Dying Watcher").controller == some ⟨0⟩ &&
    (namedPermanent g5 "Test Dying Watcher").status.tapped &&
    (namedPermanent g5 "Test Dying Watcher").status.plusOnePlusOne == 2
  mvStill3 && nontokenExiled && tokenNotExiled && reanimated

/-! ## `Ultima, Origin of Oblivion` (`5662`, `5717`) -/

#guard (finRuling 5662).comment.contains "keeps any other card types (such as artifact) and supertypes (such as basic or legendary)"
#guard (finRuling 5717).comment.contains "Ultima's last ability is a triggered mana ability. It doesn't use the stack"

#guard
  -- 5662: Ultima attacks -> puts blight counter on target Basic Artifact Land — Island:
  -- loses Island land subtype and printed {U} ability, retains Basic & Artifact, gains {T}: Add {C}!
  -- 5717: Tapping a land for {C} triggers Ultima's stackless triggered mana ability -> {C}{C} total!
  let artIsland : CardDef := fromOracle ["Test Artifact Island", "Basic Artifact Land — Island", "{T}: Add {U}."]
  let g0 := readyCreaturesFin3 (addPermanent (addPermanent (addPermanent finMain3 ultimaOriginOfOblivion ⟨0⟩ ⟨0⟩) artIsland ⟨1⟩ ⟨1⟩) wastes ⟨0⟩ ⟨0⟩)
  let ult := namedPermanent g0 "Ultima, Origin of Oblivion"
  let ai := namedPermanent g0 "Test Artifact Island"
  -- Attack with Ultima and target Test Artifact Island with attack trigger
  let gAtk := skipToPending g0 .declareAttackers 40
  let gDec := mustApply gAtk ⟨0⟩ (.declareAttackers #[ult.id])
  let gTgt := mustApply gDec ⟨0⟩ (.target (.permanent ai.id))
  let gRes := Idle.settle gTgt 40
  let aiAfter := gRes.object! ai.id
  let blightApplied :=
    aiAfter.status.blight == 1 &&
    !gRes.hasSubtype aiAfter .island &&
    gRes.hasType aiAfter .artifact &&
    gRes.hasType aiAfter .land &&
    gRes.hasSupertype aiAfter .basic &&
    !(gRes.intrinsicLandMana aiAfter).contains (.colored .blue) &&
    (gRes.manaAbilityDefs aiAfter).any (fun m => m.output.producibleTypes.contains .colorless)
  -- 5717: Tap Wastes for {C} -> stack stays empty and ⟨0⟩ immediately gets {C}{C}!
  let gMain := skipTo gRes .postcombatMain 60
  let ws := namedPermanent gMain "Wastes"
  let gTap := mustApply gMain ⟨0⟩ (.tapForMana ws.id .colorless)
  let extraColorlessStackless := gTap.stack.isEmpty && (gTap.player ⟨0⟩).manaPool.get .colorless == 2
  blightApplied && extraColorlessStackless

end Mtg.Engine.FinRulingTests.Part3

-- Merged from FinOracleTests4.lean
/-
# Engine behavior for FINAL FANTASY (FIN) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for FIN transforming creatures,
triggered mechanics, and Saga creatures:
- **`Zenos yae Galvus // Shinryu, Transcendent Rival`** (`5593`, `5620`): linked
  opponent creature choice, `-2 / -2` to all other creatures (even if opponent
  controls no creatures), transforming into `Shinryu, Transcendent Rival` and
  choosing an opponent when the chosen creature leaves, and no opponent choice
  when entering back-face-up directly.
- **`Zack Fair`** (`5617`, `5765`, `5766`): enters with a `+1/+1` counter;
  sacrifice activation grants indestructible until end of turn, copies all
  kinds of counters Zack Fair had onto the target creature, and attaches an
  Equipment that was attached to Zack Fair.
- **`Zodiark, Umbral God`** (`5739`): ETB sacrifices half of each player's
  non-God creatures rounded down (sparing Gods) and grows via other creature
  sacrifices.
- **`Y'shtola Rhul`** (`5478`, `5479`, `5540`, `5583`): first end step blinks
  target creature and schedules an additional end step; second end step blinks
  again without scheduling a third, and marked damage stays until cleanup.
- **`Balthier and Fran`** (`5490`): Vehicle buff + reach/vigilance; attacking
  with a Vehicle crewed by `Balthier and Fran` this turn offers paying
  `{1}{R}{G}` for an extra combat phase directly after combat; a Vehicle crewed
  by another creature does not trigger.
- **`Firion, Wild Rose Warrior`** (`1144`, `5560`, `5688`): grants haste to
  equipped creatures; nontoken Equipment entering creates a token copy whose
  equip costs `{2}` less and sacrifices the token at the next upkeep.
- **`Terra, Magical Adept // Esper Terra`** (`5510`, `5638`, `5690`): ETB mill
  5 taking up to 1 enchantment; back face Ch I–III copies target nonlegendary
  Saga with `putUpTo` lore counters and end-step sacrifice; Ch IV uses the
  stack, adds `{W}{W}{U}{U}{B}{B}{R}{R}{G}{G}`, and flickers back to front face.
- **`Clive, Ifrit's Dominant // Ifrit, Warden of Inferno`** (`348`, `5499`):
  ETB optional discard of even an empty hand draws cards equal to devotion to
  red (including Clive's own `{R}{R}`), while declining draws nothing.
-/

namespace Mtg.Engine.FinRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def finMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyCreaturesFin4 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Zenos yae Galvus // Shinryu, Transcendent Rival` (`5593`, `5620`) -/

#guard (finRuling 5593).comment.contains "enters the battlefield with its back face up, it didn't transform, so you won't choose an opponent"
#guard (finRuling 5620).comment.contains "where you can't choose a creature an opponent controls for Zenos's first ability"

#guard
  -- Zenos enters with opponent controlling Hill Giant (3/3) and Grizzly Bears (2/2):
  -- choose Hill Giant -> Grizzly Bears gets -2/-2 and dies; Zenos & Hill Giant unaffected!
  -- When Hill Giant dies, Zenos transforms into Shinryu, Transcendent Rival and chooses opponent ⟨1⟩!
  let g0 := addPermanent (addPermanent finMain4 hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := stackTriggers (enterPermanent g0 zenosYaeGalvus ⟨0⟩)
  let g2 := passBoth g1
  let hg := namedPermanent g2 "Hill Giant"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[hg.id])) 40
  let etbOk := !onBattlefield g3 "Grizzly Bears" &&
    onBattlefield g3 "Hill Giant" && g3.power (namedPermanent g3 "Hill Giant") == 3 &&
    g3.power (namedPermanent g3 "Zenos yae Galvus") == 4
  -- Destroy Hill Giant -> triggers Zenos transform -> Shinryu chooses opponent ⟨1⟩!
  let killSpell : CardDef := fromOracle ["Test Kill", "{B}", "Instant", "Destroy target creature."]
  let g4 := withBlackMana (addToHand g3 killSpell ⟨0⟩) ⟨0⟩ 2
  let kCard := handCardNamed g4 ⟨0⟩ "Test Kill"
  let g5 := mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast kCard.id)) ⟨0⟩ (.target (.permanent hg.id))) ⟨0⟩ .pay
  let g6 := Idle.settle g5 40
  let shinryu := namedPermanent g6 "Shinryu, Transcendent Rival"
  let transformedOk := shinryu.status.transformed && shinryu.status.chosenPlayer == some ⟨1⟩ &&
    g6.power shinryu == 8 && g6.toughness shinryu == 8
  -- 5620: If opponent controls NO creatures, other creatures (⟨0⟩'s Grizzly Bears) still get -2/-2!
  let gNoOpp := addPermanent finMain4 grizzlyBears ⟨0⟩ ⟨0⟩
  let gNoOppRes := Idle.settle (enterPermanent gNoOpp zenosYaeGalvus ⟨0⟩) 40
  let noOppStillSwept := !onBattlefield gNoOppRes "Grizzly Bears" && onBattlefield gNoOppRes "Zenos yae Galvus"
  -- 5593: Entering directly back-face-up does NOT choose an opponent!
  let (gDir, zObj) := finMain4.allocObject zenosYaeGalvus ⟨0⟩ (.outside ⟨0⟩) none
  let (gDir, zId) := gDir.putOntoBattlefield zObj.id ⟨0⟩ (nightBack := true)
  let gDir := Idle.settle (gDir.afterPermanentEnters (gDir.object! zId)) 40
  let directNoOpp := (gDir.object! zId).name == "Shinryu, Transcendent Rival" &&
    (gDir.object! zId).status.chosenPlayer == none
  etbOk && transformedOk && noOppStillSwept && directNoOpp

/-! ## `Zack Fair` (`5617`, `5765`, `5766`) -/

#guard (finRuling 5765).comment.contains "put the same number of each kind of counter Zack Fair had when it was sacrificed"
#guard (finRuling 5766).comment.contains "puts all counters that were on Zack Fair onto the target creature, not just its +1/+1 counters"

#guard
  -- 5765 & 5766: Zack Fair enters with a +1/+1 counter; add a shield counter and attach an Equipment;
  -- activating "{1}, Sacrifice Zack Fair" targeting Grizzly Bears grants indestructible, puts BOTH
  -- the +1/+1 counter AND the shield counter on Grizzly Bears, and attaches the Equipment to it!
  let testEq : CardDef := fromOracle ["Test Buster", "{1}", "Artifact — Equipment", "Equipped creature gets +1/+0.", "Equip {1}"]
  let g0 := addPermanent finMain4 grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle (enterPermanent g0 zackFair ⟨0⟩) 40
  let zack := namedPermanent g1 "Zack Fair"
  let enteredWithCounter := zack.status.plusOnePlusOne == 1
  let g2 := g1.recordPutCounters zack.id .shield 1
  let (g2, eqObj) := g2.allocObject testEq ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some zack.id)
  let g2 := g2.addMana ⟨0⟩ .colorless 1
  let bear := namedPermanent g2 "Grizzly Bears"
  let g3p := passBoth (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate zack.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay)
  let g3 := Idle.settle
    (match g3p.pending with
     | .resolutionChoice ⟨0⟩ (.chooseObjects _) => mustApply g3p ⟨0⟩ (.choosePermanents #[eqObj.id])
     | .resolutionChoice ⟨0⟩ (.chooseBool _) =>
       let gAcc := mustApply g3p ⟨0⟩ .accept
       match gAcc.pending with
       | .resolutionChoice ⟨0⟩ (.chooseObjects _) => mustApply gAcc ⟨0⟩ (.choosePermanents #[eqObj.id])
       | _ => gAcc
     | _ => g3p) 40
  let bearAfter := namedPermanent g3 "Grizzly Bears"
  let eqAfter := g3.object! eqObj.id
  let copiedAllCounters := bearAfter.status.plusOnePlusOne == 1 && bearAfter.status.shield == 1
  let hasIndestr := g3.hasKeyword bearAfter (· == Keyword.indestructible)
  let eqMoved := eqAfter.attachedTo == some bear.id
  enteredWithCounter && !onBattlefield g3 "Zack Fair" && copiedAllCounters && hasIndestr && eqMoved

/-! ## `Zodiark, Umbral God` (`5739`) -/

#guard (finRuling 5739).comment.contains "choose half the non-God creatures you control (rounded down)"

#guard
  -- 5739: Zodiark enters while ⟨0⟩ controls 3 non-God creatures (floor(3/2)=1) and ⟨1⟩ controls
  -- 2 non-God creatures (floor(2/2)=1): each player sacrifices 1 non-God creature, Zodiark (God)
  -- is untouched and gets two +1/+1 counters from the two sacrificed creatures (7/7)!
  let g0 := addPermanent (addPermanent (addPermanent finMain4 grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 hillGiant ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := Idle.settle (enterPermanent g0 zodiarkUmbralGod ⟨0⟩) 60
  let p0Bears := (g1.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")
  let p1Giants := (g1.permanentsOf ⟨1⟩).filter (·.name == "Hill Giant")
  let zod := namedPermanent g1 "Zodiark, Umbral God"
  p0Bears.size == 2 && p1Giants.size == 1 && zod.status.plusOnePlusOne == 2 &&
    g1.power zod == 7 && g1.toughness zod == 7

/-! ## `Y'shtola Rhul` (`5478`, `5479`, `5540`, `5583`) -/

#guard (finRuling 5478).comment.contains "will trigger at the beginning of each of your additional end steps as well"
#guard (finRuling 5479).comment.contains "Damage marked on permanents won't be removed until you actually get to the cleanup step"
#guard (finRuling 5583).comment.contains "There won't be an additional end step"

#guard
  -- 5478 & 5479: Y'shtola Rhul + an end-step life-gain watcher + damaged Hill Giant (2 dmg):
  -- 1st end step: Y'shtola triggers & creates an additional end step, watcher gains 1 life (21);
  -- marked damage on Hill Giant is STILL 2 entering the 2nd end step!
  -- 2nd end step: watcher triggers AGAIN (22), Y'shtola triggers AGAIN without adding a 3rd end step!
  let endWatcher : CardDef := fromOracle [
    "Test End Watcher", "{W}", "Enchantment",
    "At the beginning of your end step, you gain 1 life."
  ]
  let g0 := withRedMana (addToHand (addPermanent (addPermanent (addPermanent finMain4 yshtolaRhul ⟨0⟩ ⟨0⟩) endWatcher ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) shock ⟨0⟩) ⟨0⟩ 2
  let hgId := (namedPermanent g0 "Hill Giant").id
  let shCard := handCardNamed g0 ⟨0⟩ "Shock"
  let g0 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shCard.id)) ⟨0⟩ (.target (.permanent hgId))) ⟨0⟩ .pay) 40
  let gEnd1 := skipTo g0 .end 40
  -- Resolve 1st end step triggers (Y'shtola + End Watcher)
  let gEnd1Res := Idle.settle gEnd1 40
  let afterFirstEnd := life gEnd1Res ⟨0⟩ == 21 && (gEnd1Res.object! hgId).status.damage == 2
  -- Advance out of 1st end step -> enters 2nd end step of the SAME turn (damage STILL marked!)
  let gEnd2 := passBoth gEnd1Res
  let inSecondEndSameTurn := gEnd2.step == .end && gEnd2.turnNumber == gEnd1Res.turnNumber &&
    (gEnd2.object! hgId).status.damage == 2
  let gEnd2Res := Idle.settle gEnd2 40
  let watcherTriggeredTwice := life gEnd2Res ⟨0⟩ == 22
  -- Advancing past 2nd end step enters cleanup & next turn (no 3rd end step!) and clears damage!
  let gNext := skipTo (passBoth gEnd2Res) .precombatMain 60
  let advancedTurnAndCleared := gNext.turnNumber == gEnd1Res.turnNumber + 1 &&
    (gNext.object! hgId).status.damage == 0
  afterFirstEnd && inSecondEndSameTurn && watcherTriggeredTwice && advancedTurnAndCleared

/-! ## `Balthier and Fran` (`5490`) -/

#guard (finRuling 5490).comment.contains "doesn't give you any additional main phases"

#guard
  -- 5490: Balthier and Fran give Vehicles +1/+1, reach, vigilance; crewing a Vehicle with Balthier
  -- and Fran and attacking in 1st combat offers paying {1}{R}{G} for an immediate extra combat phase!
  let testVeh : CardDef := fromOracle [
    "Test Airship", "{2}", "Artifact — Vehicle", "3/3", "Crew 1"
  ]
  let g0 := readyCreaturesFin4 (everyColor (addPermanent (addPermanent finMain4 balthierAndFran ⟨0⟩ ⟨0⟩) testVeh ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
  let bf := namedPermanent g0 "Balthier and Fran"
  let veh := namedPermanent g0 "Test Airship"
  let statBuff := g0.power veh == 4 && g0.toughness veh == 4 &&
    g0.hasKeyword veh (· == Keyword.vigilance) && g0.hasKeyword veh (· == Keyword.reach)
  -- Crew Test Airship using Balthier and Fran
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate veh.id 0)) ⟨0⟩ (.choosePermanents #[bf.id])
  let g1 := Idle.settle g1 40
  let gAtk := skipToPending g1 .declareAttackers 40
  let gDec := mustApply gAtk ⟨0⟩ (.declareAttackers #[veh.id])
  -- Trigger on stack -> pass both -> add {1}{R}{G} and accept paying to schedule extra combat!
  let gPayPrompt := everyColor (passBoth gDec) ⟨0⟩ 6
  let gPaid := Idle.settle (mustApply gPayPrompt ⟨0⟩ .accept) 40
  -- Finish 1st combat damage (4 dmg -> opponent at 16) -> next step is 2nd beginningOfCombat (no main phase!)
  let gEndComb1 := skipTo gPaid .endOfCombat 40
  let gAfterComb1 := passBoth gEndComb1
  let wentStraightToSecondCombat := gAfterComb1.step == .beginningOfCombat && life gAfterComb1 ⟨1⟩ == 16
  statBuff && wentStraightToSecondCombat

/-! ## `Firion, Wild Rose Warrior` (`5560`, `5688`) -/

#guard (finRuling 5560).comment.contains "token also has those abilities, and they'll trigger when it's created"
#guard (finRuling 5688).comment.contains "copies exactly what was printed on the original Equipment, with the listed exception"

#guard
  -- 5688: When a nontoken Equipment (Equip {3}) enters under ⟨0⟩'s control while controlling Firion,
  -- Firion creates a token copy with Equip costing {2} less ({1} instead of {3}), does NOT re-trigger
  -- on the token, equips the token for {1} (granting haste via Firion), and sacrifices the token at next upkeep!
  let heavySword : CardDef := fromOracle [
    "Test Heavy Sword", "{2}", "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Equip {3}"
  ]
  let g0 := everyColor (addPermanent (addPermanent finMain4 firionWildRoseWarrior ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let g1 := Idle.settle ((enterPermanent g0 heavySword ⟨0⟩).receivePriority ⟨0⟩) 40
  let swords := g1.permanentsOf ⟨0⟩ |>.filter (·.name == "Test Heavy Sword")
  let madeOneTokenCopy := swords.size == 2 && (swords.filter (·.printed.isToken)).size == 1
  let tokSword := (swords.find? (·.printed.isToken)).get!
  let bear := namedPermanent g1 "Grizzly Bears"
  -- Token's Equip {3} costs {2} less = {1}; equip with just {1} in pool!
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate tokSword.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let equippedAndHaste := (g2.object! tokSword.id).attachedTo == some bear.id &&
    g2.hasKeyword (g2.object! bear.id) (· == Keyword.haste)
  -- Next upkeep (opponent's upkeep) sacrifices the token copy while keeping the original nontoken Equipment!
  let gUpk := Idle.settle (skipTo g2 .upkeep 80) 40
  let tokenSacrificed := ((gUpk.permanentsOf ⟨0⟩).filter (·.name == "Test Heavy Sword")).size == 1 &&
    !((gUpk.permanentsOf ⟨0⟩).any (fun o => o.name == "Test Heavy Sword" && o.printed.isToken))
  madeOneTokenCopy && equippedAndHaste && tokenSacrificed

/-! ## `Terra, Magical Adept // Esper Terra` (`5510`, `5638`, `5690`) -/

#guard (finRuling 5510).comment.contains "Esper Terra's fourth chapter ability isn't a mana ability. It uses the stack"
#guard (finRuling 5690).comment.contains "The token copies exactly what was printed on the original enchantment"

#guard
  -- 5510 & 5690: Esper Terra Ch I copies target nonlegendary Saga (offering `putUpTo` up to 3 lore
  -- counters on the token copy and sacrificing it at next end step), and Ch IV uses the stack, adds
  -- {W}{W}{U}{U}{B}{B}{R}{R}{G}{G}, and returns Esper Terra front face up as Terra, Magical Adept!
  let testSaga : CardDef := fromOracle [
    "Test Song", "{1}{R}", "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — You gain 1 life.",
    "II — You gain 2 life.",
    "III — You gain 3 life."
  ]
  let g0 := addPermanent finMain4 testSaga ⟨0⟩ ⟨0⟩
  -- Enter Esper Terra transformed (gets 1st lore counter -> triggers Ch I targeting Test Song!)
  let (g0, tObj) := g0.allocObject terraMagicalAdept ⟨0⟩ (.outside ⟨0⟩) none
  let (g0, tId) := g0.putOntoBattlefield tObj.id ⟨0⟩ (nightBack := true)
  let g1 := stackTriggers (g0.afterPermanentEnters (g0.object! tId))
  let ts := namedPermanent g1 "Test Song"
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.target (.permanent ts.id)))
  -- Prompt to put up to 3 lore counters on the Saga token copy (choose 2!)
  let g3 :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 2)) 40
    | _ => Idle.settle g2 40
  let tokenSaga? := (g3.permanentsOf ⟨0⟩).find? (fun o => o.name == "Test Song" && o.printed.isToken)
  -- 1 ETB lore counter + 2 putUpTo = 3 lore counters (Ch I+II+III gain 1+2+3 = 6 life -> 26, then Saga SBA sacs it)
  let sagaCopyWorked := life g3 ⟨0⟩ == 26 && tokenSaga?.isNone
  -- Now advance Esper Terra to Chapter IV (lore counters 2, 3 -> skip targets or resolve, then 4):
  let et4 := namedPermanent g3 "Esper Terra"
  let g4 := g3.recordPutCounters et4.id .lore 2
  let gCh4Pre := g4.addOneLoreCounter (g4.object! et4.id)
  let gCh4 := gCh4Pre.receivePriority ⟨0⟩
  let ch4UsesStack := gCh4Pre.hasWaitingTriggers || !gCh4.stack.isEmpty
  let gCh4Res := Idle.settle gCh4 40
  let pool := (gCh4Res.player ⟨0⟩).manaPool
  let tenMana := Color.all.all fun c => pool.get (.colored c) == 2
  let returnedFrontFace := onBattlefield gCh4Res "Terra, Magical Adept" &&
    !onBattlefield gCh4Res "Esper Terra"
  sagaCopyWorked && ch4UsesStack && tenMana && returnedFrontFace

/-! ## `Clive, Ifrit's Dominant // Ifrit, Warden of Inferno` (`348`, `5499`) -/

#guard (finRuling 348).comment.contains "You may choose to discard your hand even if your hand contains zero cards"
#guard (finRuling 5499).comment.contains "If Clive is still on the battlefield at that time, it will be included in that count"

#guard
  -- 348 & 5499: Clive ETB ("you may discard your hand, then draw cards equal to your devotion to red"):
  -- 1. Declining skips drawing (hand stays empty).
  -- 2. Accepting with an EMPTY hand still draws 2 cards (Clive's own {R}{R} devotion)!
  let g0 := finMain4
  let gDecl0 := passBoth (stackTriggers (enterPermanent g0 cliveIfritsDominant ⟨0⟩))
  let gDecl1 := Idle.settle (mustApply gDecl0 ⟨0⟩ .decline) 40
  let declinedNoDraw := handSize gDecl1 ⟨0⟩ == 0
  let gAcc0 := passBoth (stackTriggers (enterPermanent g0 cliveIfritsDominant ⟨0⟩))
  let gAcc1 := Idle.settle (mustApply gAcc0 ⟨0⟩ .accept) 40
  let acceptedEmptyHandDrewDevotion := handSize gAcc1 ⟨0⟩ == 2
  declinedNoDraw && acceptedEmptyHandDrewDevotion

end Mtg.Engine.FinRulingTests.Part4
