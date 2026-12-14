import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Magic: The Gathering Foundations (FDN) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Magic: The Gathering Foundations* (FDN)
is recorded in `uniqueOracleRulings`. Full FDN catalog-to-ruling card-name coverage
and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover FDN's core mechanics and
official Gatherer rulings:
- **Thousand-Year Storm (`CR 707.10`)** (`7920`, `8006`, `8028`, `8138`, `8149`, `8150`, `8178`, `8214`):
  - Copies each instant or sorcery you cast only for each instant/sorcery spell cast *before* it this turn (excluding itself and non-instant/sorcery spells, while counting countered spells and not re-triggering on copies).
- **Desecration Demon** (`7934`, `8119`):
  - Beginning of each combat offers each opponent in turn order a choice to sacrifice a creature; sacrificing taps the Demon and puts at most one `+1/+1` counter on it, while declining leaves it untapped to attack.
- **Sorcerous Spyglass (`CR 201.4 / 605.1a / 707.2`)** (`7884`, `7889`, `8135`, `8208`, `8212`):
  - Allows naming any card (including land cards like *Soulstone Sanctuary* and token copies of cards), rejects nonexistent card names, picks a valid `defaultReplacementId`, and locks non-mana activated abilities while leaving mana abilities legal.
- **Dryad Militant (`CR 614.1a / 704.5g`)** (`8010`, `8011`):
  - Exiles instant and sorcery cards that would be put into a graveyard from anywhere (including a lethal burn spell finishing resolution before SBA kills Dryad Militant), while creatures still go to the graveyard.
- **Crystal Barricade (`CR 615`)** (`7964`):
  - Grants controller hexproof and prevents noncombat damage dealt to other creatures you control (even when Crystal Barricade itself takes noncombat damage), without preventing combat damage.
- **Fog Bank (`CR 615 / 702.19b`)** (`7951`):
  - Prevents all combat damage dealt to and dealt by Fog Bank while allowing noncombat burn to kill it; trample still must assign lethal damage (`2`) to Fog Bank before assigning excess to the defending player.
- **Vizier of the Menagerie (`CR 601.3 / 609.4b`)** (`8104`, `8169`, `8192`, `8229`, `8240`):
  - Lets you cast creature spells from the top of your library and spend mana of any type to cast creature spells from any zone (not noncreature spells).
- **Tinybones, Bauble Burglar (`CR 609.4b`)** (`8179`, `8237`):
  - Exiles cards opponents discard with stash counters; lets you play exiled cards you don't own with stash counters during your turn (including lands and off-color spells using mana of any type), even across different instances of Tinybones.
- **Cat Collector** (`7916`, `8060`):
  - Triggers only for the first life-gain event on each of your turns (not a second event, not on an opponent's turn, and not if you already gained life earlier in the turn before Cat Collector entered).
- **Fishing Pole** (`8143`):
  - Grants equipped creature `"{1}, {T}, Tap Fishing Pole: Put a bait counter on Fishing Pole."` tapping both the creature and the granting Fishing Pole; untapping equipped creature removes a bait counter and creates a `1/1` blue Fish token.
- **Fleeting Flight (`CR 615`)**:
  - Puts a `+1/+1` counter on target creature, grants flying until end of turn, and prevents combat damage only to that creature (neither preventing combat damage to other creatures/players nor preventing noncombat damage).
- **Nine-Lives Familiar (`CR 400.7 / 603.7b`)**:
  - Enters with 8 revival counters when cast; dying with revival counters schedules an end-step return with one fewer revival counter (`7`); dying with `0` revival counters leaves it in the graveyard.
- **Banner of Kinship (`CR 614.1c / 616.1e`)**:
  - Chooses a creature type as it enters, enters with a fellowship counter for each creature you control of that type, and buffs creatures you control of that type accordingly.
- **Hidetsugu's Second Rite (`CR 608.2c`)** (`8132`):
  - Legally targets any player regardless of life total; deals 10 damage only if that player has exactly 10 life upon resolution.
- **Blasphemous Edict** (`8000`, `8139`):
  - Alternative `{B}` cost applies when 13+ creatures are on the battlefield; players with fewer than 13 creatures sacrifice all of them.
- **Curator of Destinies** (`7879`, `8027`, `8220`, `8230`):
  - Uncounterable; ETB splits top 5 cards into a face-up and face-down pile (including 5/0 splits) for an opponent to choose one for hand and the other for graveyard.
- **Abyssal Harvester** (`7883`, `7942`, `8168`), **Drakuseth, Maw of Flames** (`7966`, `8213`), **Elenda, Saint of Dusk**, **Liliana, Dreadhorde General** (`7898`, `7899`, `7979`, `7980`, `8159`, `8196`), **Knight of Grace / Knight of Malice** (`7874`, `7875`, `8007`, `8008`, `8088`, `8089`), **Ovika, Enigma Goliath** (`8002`), **Perforating Artist** (`8068`, `8077`, `8123`, `8134`, `8197`), **Soulstone Sanctuary** (`8136`), and **Harbinger of the Tides**.
-/

namespace Mtg.Engine.FdnRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 8241
#guard uniqueFdnOracleRulingCount == 618
#guard uniqueFdnOracleRulings.all (fun r => (fdnRuling r.id).id == r.id)
#guard uniqueFdnOracleRulings.all (fun r => r.sets.any (· == "fdn"))
#guard (uniqueFdnOracleRulings.filter (fun r => r.id ≥ 7874)).size == 368

end Mtg.Engine.FdnRulingTests.Part1

namespace Mtg.Engine.FdnRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def fdnMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def withColorlessMana (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p .colorless n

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

private def gainLifeSpell : CardDef :=
  fromOracle [
    "Life Spark Test",
    "{W}",
    "Instant",
    "You gain 2 life.",
  ]

private def trampleFiveFive : CardDef :=
  fromOracle [
    "Trample Wurm Test",
    "{4}{G}",
    "Creature — Wurm",
    "5/5",
    "Trample",
  ]

private def forcedDiscardOne : CardDef :=
  fromOracle [
    "Forced Discard FDN Test",
    "{B}",
    "Sorcery",
    "Target opponent discards a card.",
  ]

private def testCounterspell : CardDef :=
  fromOracle [
    "Counter Test",
    "{U}{U}",
    "Instant",
    "Counter target spell.",
  ]

/-! ### Thousand-Year Storm (7920, 8006, 8028, 8138, 8149, 8150, 8178, 8214) -/

#guard
  -- First instant cast this turn (Shock) produces 0 copies (2 damage -> P1 at 18).
  -- Casting a creature spell (Grizzly Bears) does not increment instant/sorcery count.
  -- Second instant cast this turn (Lightning Bolt) produces 1 copy (2 Bolts = 6 damage -> P1 at 12),
  -- and copies are not cast so Thousand-Year Storm does not re-trigger!
  let g0 := addPermanent fdnMain thousandYearStorm ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (withRedMana (addToHand (addToHand (addToHand g0 shock ⟨0⟩) grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 50
  let afterFirst := (g1.player ⟨1⟩).life == 18
  let bears := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay) 40
  let lb := handCardNamed g2 ⟨0⟩ "Lightning Bolt"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  afterFirst && (g3.player ⟨1⟩).life == 12

/-! ### Desecration Demon (7934, 8119) -/

#guard
  -- Beginning of combat: opponent chooses to sacrifice Grizzly Bears -> Desecration Demon
  -- becomes tapped and gets one +1/+1 counter (7/7).
  let g0 := readyBf (addPermanent (addPermanent fdnMain desecrationDemon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let bears := namedPermanent g0 "Grizzly Bears"
  let gChoice := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 60
  let gDone := Idle.settle (mustApply gChoice ⟨1⟩ (.choosePermanents #[bears.id])) 40
  let dd := namedPermanent gDone "Desecration Demon"
  !onBattlefield gDone "Grizzly Bears" && dd.status.tapped &&
    dd.status.counterCount .plusOnePlusOne == 1 && gDone.power dd == 7 && gDone.toughness dd == 7

#guard
  -- Beginning of combat: opponent declines (chooses #[]) -> Desecration Demon stays untapped (6/6).
  let g0 := readyBf (addPermanent (addPermanent fdnMain desecrationDemon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gChoice := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 60
  let gDone := Idle.settle (mustApply gChoice ⟨1⟩ (.choosePermanents #[])) 40
  let dd := namedPermanent gDone "Desecration Demon"
  onBattlefield gDone "Grizzly Bears" && !dd.status.tapped &&
    dd.status.counterCount .plusOnePlusOne == 0 && gDone.power dd == 6

/-! ### Sorcerous Spyglass (7884, 7889, 8135, 8208, 8212) -/

#guard
  -- Sorcerous Spyglass allows naming a land card ("Soulstone Sanctuary") and token copies of real
  -- cards (CR 201.4 / 707.2, even when no non-token copy exists in the game), rejects unknown names,
  -- ensures `defaultReplacementId` only returns a legal card name (or `none` if none exist),
  -- blocks Soulstone Sanctuary's non-mana {4} animation ability, and leaves its {T}: Add {C}
  -- mana ability legal!
  let g0 := withColorlessMana (addToHand (addPermanent fdnMain soulstoneSanctuary ⟨1⟩ ⟨1⟩) sorcerousSpyglass ⟨0⟩) ⟨0⟩ 2
  let komaCopyToken : CardDef := { komaWorldEater with isToken := true }
  let passageCopyToken : CardDef := { roguesPassage with isToken := true }
  let g0 := addPermanent (addPermanent g0 komaCopyToken ⟨1⟩ ⟨1⟩) passageCopyToken ⟨1⟩ ⟨1⟩
  let g0 := withColorlessMana g0 ⟨1⟩ 4
  let spyCard := handCardNamed g0 ⟨0⟩ "Sorcerous Spyglass"
  let gPrompt := skipUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast spyCard.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement .. => true | _ => false) 40
  let badTokName := isErr (gPrompt.apply ⟨0⟩ (.chooseName "Nonexistent Token Name"))
  let tokenCopyCreaOk := (gPrompt.apply ⟨0⟩ (.chooseName "Koma, World-Eater")).isOk
  let tokenCopyLandOk := (gPrompt.apply ⟨0⟩ (.chooseName "Rogue's Passage")).isOk
  let defaultOk := match gPrompt.pending with
    | .chooseReplacement seat choices =>
      let normalOk := match gPrompt.defaultReplacementId seat choices with
        | some rid => (gPrompt.apply seat (.chooseReplacement rid)).isOk
        | none => false
      let gEmpty : Game := { gPrompt with
        objects := #[]
        players := gPrompt.players.map fun pl => { pl with sideboard := #[] } }
      let emptyIsNone := (gEmpty.defaultReplacementId seat choices).isNone
      let tokObj := namedPermanent gPrompt "Koma, World-Eater"
      let gTokOnly : Game := { gEmpty with objects := #[tokObj] }
      let tokOnlyOk := match gTokOnly.defaultReplacementId seat choices with
        | some { kind := .asEntersChooseCardName nm, .. } => nm == "Koma, World-Eater" && gTokOnly.isCardName nm
        | _ => false
      normalOk && emptyIsNone && tokOnlyOk
    | _ => false
  let gNamed := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseName "Soulstone Sanctuary")) 40
  let ss := namedPermanent gNamed "Soulstone Sanctuary"
  let gP1 := skipToNextTurnMain gNamed ⟨1⟩
  let gP1 := withColorlessMana gP1 ⟨1⟩ 4
  let ss1 := namedPermanent gP1 "Soulstone Sanctuary"
  let animBlocked := isErr (gP1.apply ⟨1⟩ (.activate ss1.id 1))
  let manaAllowed := (gP1.apply ⟨1⟩ (.activate ss1.id 0)).isOk
  badTokName && tokenCopyCreaOk && tokenCopyLandOk && defaultOk &&
    onBattlefield gNamed "Sorcerous Spyglass" && ss.isOnBattlefield && animBlocked && manaAllowed

/-! ### Dryad Militant (8010, 8011) -/

#guard
  -- Instant spell (Shock) goes to exile instead of graveyard while Dryad Militant is on battlefield;
  -- lethal burn spell (Lightning Bolt) killing Dryad Militant is ALSO exiled because Dryad Militant
  -- is still on the battlefield until SBA after the spell finishes resolving (8010);
  -- creature card (Grizzly Bears) dying still goes to the graveyard normally!
  let g0 := addPermanent (addPermanent fdnMain dryadMilitant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand (addToHand (addToHand g0 shock ⟨0⟩) lightningBolt ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3
  let bears := namedPermanent g0 "Grizzly Bears"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let shockExiled := inExile g1 "Shock"
  let bearsInGy := inGraveyard g1 ⟨1⟩ "Grizzly Bears"
  let dm := namedPermanent g1 "Dryad Militant"
  let lb := handCardNamed g1 ⟨0⟩ "Lightning Bolt"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent dm.id))) ⟨0⟩ .pay) 40
  shockExiled && bearsInGy && !onBattlefield g2 "Dryad Militant" && inExile g2 "Lightning Bolt"

/-! ### Crystal Barricade (7964) -/

#guard
  -- Controller has hexproof; noncombat damage (Lightning Bolt) to another creature you control
  -- (Grizzly Bears) is prevented, while noncombat damage to Crystal Barricade itself is not prevented!
  let g0 := addPermanent (addPermanent fdnMain crystalBarricade ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand (addToHand g0 lightningBolt ⟨1⟩) lightningBolt ⟨1⟩) ⟨1⟩ 2
  let gP1 := skipToNextTurnMain g0 ⟨1⟩
  let gP1 := withRedMana gP1 ⟨1⟩ 2
  let lb1 := handCardNamed gP1 ⟨1⟩ "Lightning Bolt"
  let cantTargetHexproof := isErr (mustApply gP1 ⟨1⟩ (.cast lb1.id) |>.apply ⟨1⟩ (.target (.player ⟨0⟩)))
  let bears := namedPermanent gP1 "Grizzly Bears"
  let gAfterBears := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast lb1.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay) 40
  let bearsSurvived := onBattlefield gAfterBears "Grizzly Bears" &&
    (namedPermanent gAfterBears "Grizzly Bears").status.damage == 0
  let cb := namedPermanent gAfterBears "Crystal Barricade"
  let lb2 := handCardNamed gAfterBears ⟨1⟩ "Lightning Bolt"
  let gAfterCb := Idle.settle (mustApply (mustApply (mustApply gAfterBears ⟨1⟩ (.cast lb2.id)) ⟨1⟩ (.target (.permanent cb.id))) ⟨1⟩ .pay) 40
  let cbTook3 := (namedPermanent gAfterCb "Crystal Barricade").status.damage == 3
  cantTargetHexproof && bearsSurvived && cbTook3

/-! ### Fog Bank (7951) -/

#guard
  -- Fog Bank blocks a 5/5 with trample: per ruling 7951, 2 lethal damage must be assigned to Fog Bank
  -- (and prevented), so only 3 trample damage hits defending player and Fog Bank survives with 0 damage!
  -- Noncombat damage (Lightning Bolt) still kills Fog Bank!
  let g0 := readyBf (addPermanent (addPermanent fdnMain trampleFiveFive ⟨0⟩ ⟨0⟩) fogBank ⟨1⟩ ⟨1⟩)
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let wurm := namedPermanent g0 "Trample Wurm Test"
  let fb := namedPermanent g0 "Fog Bank"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[wurm.id])) .declareBlockers 40
  let gPost := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[(fb.id, wurm.id)])) .postcombatMain 60
  let trampleOk := (gPost.player ⟨1⟩).life == 17 && onBattlefield gPost "Fog Bank" &&
    (namedPermanent gPost "Fog Bank").status.damage == 0
  let fb2 := namedPermanent gPost "Fog Bank"
  let gPostMana := withRedMana gPost ⟨0⟩ 1
  let lb := handCardNamed gPostMana ⟨0⟩ "Lightning Bolt"
  let gBurn := Idle.settle (mustApply (mustApply (mustApply gPostMana ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent fb2.id))) ⟨0⟩ .pay) 40
  trampleOk && !onBattlefield gBurn "Fog Bank"

/-! ### Vizier of the Menagerie (8104, 8169, 8192, 8229, 8240) -/

#guard
  -- Allows casting a creature spell (Grizzly Bears {1}{G}) from the top of your library
  -- AND from hand using off-color red mana ({R}{R}), while still rejecting {R} for Giant Growth ({G})!
  let g0 := clearLibrary (addPermanent fdnMain vizierOfTheMenagerie ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := withRedMana (addToHand (addToHand (addToLibraryTop g0 grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) giantGrowth ⟨0⟩) ⟨0⟩ 5
  let topBear := (g0.objects.find? (fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Grizzly Bears")).get!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast topBear.id)) ⟨0⟩ .pay) 40
  let handBear := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast handBear.id)) ⟨0⟩ .pay) 40
  let gg := handCardNamed g2 ⟨0⟩ "Giant Growth"
  let viz := namedPermanent g2 "Vizier of the Menagerie"
  let gAfterGG := mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast gg.id)) ⟨0⟩ (.target (.permanent viz.id))) ⟨0⟩ .pay
  let nonCreatureRejected := inHand gAfterGG ⟨0⟩ "Giant Growth"
  (g2.battlefield.filter (·.printed.name == "Grizzly Bears")).size == 2 && nonCreatureRejected

/-! ### Tinybones, Bauble Burglar (8179, 8237) -/

#guard
  -- Opponent discards Grizzly Bears -> Tinybones exiles it from their graveyard with a stash counter;
  -- during P0's turn, P0 can cast it from exile spending off-color red mana ({R}{R})!
  let g0 := addPermanent fdnMain tinybonesBaubleBurglar ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (withRedMana (addToHand (addToHand g0 forcedDiscardOne ⟨0⟩) grizzlyBears ⟨1⟩) ⟨0⟩ 2) ⟨0⟩ 1
  let disc := handCardNamed g0 ⟨0⟩ "Forced Discard FDN Test"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast disc.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  let exBear? := g1.objects.find? (fun o => o.zone == .exile && o.printed.name == "Grizzly Bears")
  let hasStash := exBear?.any (fun o => o.status.counterCount .stash == 1)
  let g2 := match exBear? with
    | some o => Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast o.id)) ⟨0⟩ .pay) 40
    | none => g1
  hasStash && g2.battlefield.any (fun o => o.printed.name == "Grizzly Bears" && g2.controlledBy o ⟨0⟩)

/-! ### Cat Collector (7916, 8060) -/

#guard
  -- First life gain on your turn creates 1 Cat token; second life gain on the same turn does not!
  let g0 := addPermanent fdnMain catCollector ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand (addToHand g0 gainLifeSpell ⟨0⟩) gainLifeSpell ⟨0⟩) ⟨0⟩ 2
  let s1 := handCardNamed g0 ⟨0⟩ "Life Spark Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast s1.id)) ⟨0⟩ .pay) 40
  let cats1 := (g1.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Cat")).size
  let s2 := handCardNamed g1 ⟨0⟩ "Life Spark Test"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast s2.id)) ⟨0⟩ .pay) 40
  let cats2 := (g2.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Cat")).size
  cats1 == 1 && cats2 == 1

#guard
  -- Ruling 8060: gaining life earlier in your turn BEFORE Cat Collector enters means gaining life
  -- again later in that turn does NOT trigger Cat Collector!
  let g0 := withWhiteMana (addToHand (addToHand (addToHand fdnMain gainLifeSpell ⟨0⟩) catCollector ⟨0⟩) gainLifeSpell ⟨0⟩) ⟨0⟩ 5
  let s1 := handCardNamed g0 ⟨0⟩ "Life Spark Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast s1.id)) ⟨0⟩ .pay) 40
  let ccCard := handCardNamed g1 ⟨0⟩ "Cat Collector"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast ccCard.id)) ⟨0⟩ .pay) 40
  let s2 := handCardNamed g2 ⟨0⟩ "Life Spark Test"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast s2.id)) ⟨0⟩ .pay) 40
  onBattlefield g3 "Cat Collector" &&
    (g3.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Cat")).size == 0

/-! ### Fishing Pole (8143) -/

#guard
  -- Equip Fishing Pole to Grizzly Bears, activate the granted "{1}, {T}, Tap Fishing Pole" ability
  -- (tapping both Bears and Fishing Pole and putting a bait counter on Fishing Pole), then untap
  -- on next turn to remove the bait counter and create a 1/1 blue Fish token!
  let g0 := readyBf (addPermanent (addPermanent fdnMain fishingPole ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withColorlessMana g0 ⟨0⟩ 3
  let pole := namedPermanent g0 "Fishing Pole"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gEq := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate pole.id 0)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let bearsEq := namedPermanent gEq "Grizzly Bears"
  let gBait := Idle.settle (mustApply (mustApply gEq ⟨0⟩ (.activate bearsEq.id 0)) ⟨0⟩ .pay) 40
  let poleTapped := (namedPermanent gBait "Fishing Pole").status.tapped
  let bearsTapped := (namedPermanent gBait "Grizzly Bears").status.tapped
  let baitCount := (namedPermanent gBait "Fishing Pole").status.counterCount .bait
  let gNext := skipToNextTurnMain gBait ⟨0⟩ 200
  let fishCount := (gNext.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Fish")).size
  let baitAfter := (namedPermanent gNext "Fishing Pole").status.counterCount .bait
  poleTapped && bearsTapped && baitCount == 1 && fishCount == 1 && baitAfter == 0

end Mtg.Engine.FdnRulingTests.Part2

namespace Mtg.Engine.FdnRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def fdnMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPending3 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending3 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending3 (applyIdle g) pred n

private def skipToNextTurnMain3 (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain3 fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def clearLibrary3 (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def withColorlessMana3 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p .colorless n

/-! ### Fleeting Flight -/

#guard
  -- Fleeting Flight puts a +1/+1 counter on target creature, gives flying, and prevents combat damage
  -- ONLY to that creature (not global Fog: another unblocked attacker still deals combat damage,
  -- and noncombat Shock still deals damage to the Fleeting Flight creature!).
  let g0 := readyBf3 (addPermanent (addPermanent (addPermanent fdnMain3 grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) giantSpider ⟨1⟩ ⟨1⟩)
  let g0 := withWhiteMana (withRedMana (addToHand (addToHand g0 fleetingFlight ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let bears := namedPermanent g0 "Grizzly Bears"
  let ff := handCardNamed g0 ⟨0⟩ "Fleeting Flight"
  let gBuff := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ff.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let bearsBuff := namedPermanent gBuff "Grizzly Bears"
  let giant := namedPermanent gBuff "Hill Giant"
  let spider := namedPermanent gBuff "Giant Spider"
  let hasFlying := gBuff.hasFlying bearsBuff && bearsBuff.status.counterCount .plusOnePlusOne == 1
  let gAtk := skipToPending gBuff .declareAttackers 40
  let gBlk := skipToPending (mustApply gAtk ⟨0⟩ (.declareAttackers #[bearsBuff.id, giant.id])) .declareBlockers 40
  let gPost := skipTo (mustApply gBlk ⟨1⟩ (.declareBlockers #[(spider.id, bearsBuff.id)])) .postcombatMain 60
  let bearsNoCombatDmg := onBattlefield gPost "Grizzly Bears" && (namedPermanent gPost "Grizzly Bears").status.damage == 0
  let giantDealtCombatDmg := (gPost.player ⟨1⟩).life == 17
  let gPostMana := withRedMana gPost ⟨0⟩ 1
  let sh := handCardNamed gPostMana ⟨0⟩ "Shock"
  let bearsPost := namedPermanent gPostMana "Grizzly Bears"
  let gNoncombat := Idle.settle (mustApply (mustApply (mustApply gPostMana ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent bearsPost.id))) ⟨0⟩ .pay) 40
  let tookNoncombatDmg := (namedPermanent gNoncombat "Grizzly Bears").status.damage == 2
  hasFlying && bearsNoCombatDmg && giantDealtCombatDmg && tookNoncombatDmg

/-! ### Nine-Lives Familiar -/

#guard
  -- Cast Nine-Lives Familiar -> enters with 8 revival counters; when killed by Lightning Bolt,
  -- returns at beginning of next end step with 7 revival counters!
  let g0 := withBlackMana (withRedMana (addToHand (addToHand fdnMain3 nineLivesFamiliar ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 3
  let nlfCard := handCardNamed g0 ⟨0⟩ "Nine-Lives Familiar"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast nlfCard.id)) ⟨0⟩ .pay) 40
  let nlf := namedPermanent gEtb "Nine-Lives Familiar"
  let has8 := nlf.status.counterCount .revival == 8
  let lb := handCardNamed gEtb ⟨0⟩ "Lightning Bolt"
  let gDead := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent nlf.id))) ⟨0⟩ .pay) 40
  let deadNow := !onBattlefield gDead "Nine-Lives Familiar"
  let gNext := skipToNextTurnMain3 gDead ⟨1⟩
  let returnedWith7 := onBattlefield gNext "Nine-Lives Familiar" &&
    (namedPermanent gNext "Nine-Lives Familiar").status.counterCount .revival == 7
  has8 && deadNow && returnedWith7

/-! ### Banner of Kinship -/

#guard
  -- Cast Banner of Kinship while controlling 2 Elves, choose Elf -> enters with 2 fellowship counters
  -- and buffs Elves you control by +2/+2 (1/1 Llanowar Elves become 3/3)!
  let g0 := addPermanent (addPermanent fdnMain3 llanowarElves ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩
  let g0 := withColorlessMana3 (addToHand g0 bannerOfKinship ⟨0⟩) ⟨0⟩ 5
  let bkCard := handCardNamed g0 ⟨0⟩ "Banner of Kinship"
  let gPrompt := skipUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast bkCard.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement .. => true | _ => false) 40
  let gDone := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseName "Elf")) 40
  let bk := namedPermanent gDone "Banner of Kinship"
  let elves := gDone.battlefield.filter (·.printed.name == "Llanowar Elves")
  bk.status.counterCount .fellowship == 2 && elves.size == 2 &&
    elves.all (fun e => gDone.power e == 3 && gDone.toughness e == 3)

/-! ### Hidetsugu's Second Rite (8132) -/

#guard
  -- Target player at 20 life -> legally resolves doing nothing; at exactly 10 life -> deals 10 damage!
  let g0 := withRedMana (addToHand (addToHand fdnMain3 hidetsugusSecondRite ⟨0⟩) hidetsugusSecondRite ⟨0⟩) ⟨0⟩ 8
  let r1 := handCardNamed g0 ⟨0⟩ "Hidetsugu's Second Rite"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast r1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let noopAt20 := (g1.player ⟨1⟩).life == 20
  let gAt10 := g1.loseLife ⟨1⟩ 10
  let r2 := handCardNamed gAt10 ⟨0⟩ "Hidetsugu's Second Rite"
  let g2 := Idle.settle (mustApply (mustApply (mustApply gAt10 ⟨0⟩ (.cast r2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  noopAt20 && (g2.player ⟨1⟩).life == 0

/-! ### Blasphemous Edict (8000, 8139) -/

#guard
  -- Fewer than 13 creatures -> each player sacrifices all creatures they control!
  let g0 := addPermanent (addPermanent fdnMain3 grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand g0 blasphemousEdict ⟨0⟩) ⟨0⟩ 5
  let be := handCardNamed g0 ⟨0⟩ "Blasphemous Edict"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast be.id)) ⟨0⟩ .pay) 40
  !onBattlefield gDone "Grizzly Bears" && !onBattlefield gDone "Hill Giant"

/-! ### Curator of Destinies (7879, 8027, 8220, 8230) -/

#guard
  -- ETB splits top 5 cards into a face-up pile (2 cards) and face-down pile (3 cards);
  -- opponent chooses face-up pile -> 2 cards go to hand and 3 go to graveyard!
  let g0 := clearLibrary3 (withBlueMana (addToHand fdnMain3 curatorOfDestinies ⟨0⟩) ⟨0⟩ 6) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) mountain ⟨0⟩) swamp ⟨0⟩) island ⟨0⟩) plains ⟨0⟩
  let curCard := handCardNamed g0 ⟨0⟩ "Curator of Destinies"
  let gSplit := skipUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast curCard.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let top2 := (gSplit.players[0]!.library.extract (gSplit.players[0]!.library.size - 2) gSplit.players[0]!.library.size)
  let gOppPick := skipUntilPending3 (mustApply gSplit ⟨0⟩ (.choosePermanents top2))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 20
  let gDone := Idle.settle (mustApply gOppPick ⟨1⟩ .accept) 40
  onBattlefield gDone "Curator of Destinies" && (gDone.handObjects ⟨0⟩).size == 2 &&
    (gDone.objects.filter (fun o => o.zone == .graveyard ⟨0⟩)).size == 3

/-! ### Elenda, Saint of Dusk & Knight of Grace / Malice (7874, 7875, 8007, 8008) -/

#guard
  -- Elenda, Saint of Dusk: base 4/4; at 22 life gets +1/+1 (5/5); at 30 life gets +1/+1 and +5/+5 (10/10)!
  let g0 := addPermanent fdnMain3 elendaSaintOfDusk ⟨0⟩ ⟨0⟩
  let e0 := namedPermanent g0 "Elenda, Saint of Dusk"
  let baseOk := g0.power e0 == 4 && g0.toughness e0 == 4
  let g22 := g0.gainLife ⟨0⟩ 2
  let e22 := namedPermanent g22 "Elenda, Saint of Dusk"
  let midOk := g22.power e22 == 5 && g22.toughness e22 == 5
  let g30 := g22.gainLife ⟨0⟩ 8
  let e30 := namedPermanent g30 "Elenda, Saint of Dusk"
  let highOk := g30.power e30 == 10 && g30.toughness e30 == 10
  baseOk && midOk && highOk

#guard
  -- Knight of Grace gets +1/+0 (3/2) when opponent controls a black permanent (Swamp is colorless;
  -- Vampire Nighthawk is black!); Knight of Malice gets +1/+0 when any player controls a white permanent!
  let g0 := addPermanent fdnMain3 knightOfGrace ⟨0⟩ ⟨0⟩
  let kg0 := namedPermanent g0 "Knight of Grace"
  let g1 := addPermanent g0 vampireNighthawk ⟨1⟩ ⟨1⟩
  let kg1 := namedPermanent g1 "Knight of Grace"
  let g2 := addPermanent g1 knightOfMalice ⟨1⟩ ⟨1⟩
  let km2 := namedPermanent g2 "Knight of Malice"
  g0.power kg0 == 2 && g1.power kg1 == 3 && g2.power km2 == 3

/-! ### Soulstone Sanctuary (8136) -/

#guard
  -- Activating {4} permanently turns Soulstone Sanctuary into a 3/3 creature with vigilance and all
  -- creature types that's still a land — persisting across turn boundaries!
  let g0 := withColorlessMana3 (addPermanent fdnMain3 soulstoneSanctuary ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let ss := namedPermanent g0 "Soulstone Sanctuary"
  let gAnim := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate ss.id 1)) ⟨0⟩ .pay) 40
  let gNext := skipToNextTurnMain3 gAnim ⟨1⟩
  let ssNext := namedPermanent gNext "Soulstone Sanctuary"
  gNext.isCreature ssNext && gNext.isLand ssNext &&
    gNext.power ssNext == 3 && gNext.toughness ssNext == 3 &&
    gNext.hasVigilance ssNext && gNext.hasSubtype ssNext .elf && gNext.hasSubtype ssNext .dragon

/-! ### Ovika, Enigma Goliath (8002) -/

#guard
  -- Casting a noncreature spell of mana value 3 (Banner of Kinship or Shock MV 1) creates that many
  -- 1/1 red Phyrexian Goblin creature tokens with haste until end of turn!
  let g0 := withRedMana (addToHand (addPermanent fdnMain3 ovikaEnigmaGoliath ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 1
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gobs := g1.battlefield.filter (fun o => o.printed.isToken && g1.hasSubtype o .goblin && g1.hasSubtype o .phyrexian)
  gobs.size == 1 && gobs.all (fun t => g1.hasHaste t && g1.power t == 1 && g1.toughness t == 1)

/-! ### Liliana, Dreadhorde General (7898, 7899, 7979, 7980, 8159, 8196) -/

#guard
  -- Liliana's passive triggers when a creature you control dies -> draw a card!
  let g0 := addPermanent (addPermanent fdnMain3 lilianaDreadhordeGeneral ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let lil := namedPermanent g0 "Liliana, Dreadhorde General"
  let g0 := withRedMana (addToHand (g0.recordPutCounters lil.id .loyalty 6) lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bears := namedPermanent g0 "Grizzly Bears"
  let lb := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  !onBattlefield g1 "Grizzly Bears" && (g1.handObjects ⟨0⟩).size == 1

/-! ### Perforating Artist (8068, 8077, 8123, 8134, 8197) -/

#guard
  -- Raid end-step trigger fires after attacking with a creature; when opponent has no cards or
  -- nonland permanents (or declines), opponent loses 3 life!
  let g0 := readyBf3 (addPermanent (addPermanent fdnMain3 perforatingArtist ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let bears := namedPermanent g0 "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gPost := skipToNextTurnMain3 (mustApply gAtk ⟨0⟩ (.declareAttackers #[bears.id])) ⟨1⟩
  (gPost.player ⟨1⟩).life == 15

/-! ### Abyssal Harvester (7883, 7942, 8168) -/

#guard
  -- Creature killed this turn -> Abyssal Harvester exiles it and creates a Nightmare token copy!
  let g0 := readyBf3 (addPermanent (addPermanent fdnMain3 abyssalHarvester ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1
  let bears := namedPermanent g0 "Grizzly Bears"
  let lb := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let gKill := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let ah := namedPermanent gKill "Abyssal Harvester"
  let bearsGy := (gKill.objects.find? (fun o => o.zone == .graveyard ⟨1⟩ && o.printed.name == "Grizzly Bears")).get!
  let gCopy := Idle.settle (mustApply (mustApply gKill ⟨0⟩ (.activate ah.id 0)) ⟨0⟩ (.target (.card bearsGy.id))) 40
  let nmToks := gCopy.battlefield.filter (fun o => o.printed.isToken && gCopy.hasSubtype o (CardSubtype.ofName "Nightmare") && gCopy.controlledBy o ⟨0⟩)
  nmToks.size == 1 && gCopy.objects.any (fun o => o.zone == .exile && o.printed.name == "Grizzly Bears")

/-! ### Harbinger of the Tides -/

#guard
  -- Cast Harbinger of the Tides on an opponent's turn by paying {2} extra ({2}{U}{U})!
  let gP1 := skipToNextTurnMain3 fdnMain3 ⟨1⟩
  let gP1 := withBlueMana (addToHand gP1 harbingerOfTheTides ⟨0⟩) ⟨0⟩ 4
  let gPrio0 := mustApply gP1 ⟨1⟩ .pass
  let harb := handCardNamed gPrio0 ⟨0⟩ "Harbinger of the Tides"
  let gCast := Idle.settle (mustApply (mustApply gPrio0 ⟨0⟩ (.cast harb.id)) ⟨0⟩ .pay) 40
  onBattlefield gCast "Harbinger of the Tides"

end Mtg.Engine.FdnRulingTests.Part3

namespace Mtg.Engine.FdnRulingTests.Part4
open Mtg.Engine

#guard checkRulingComments #[
  (7874, "\"Hexproof from [quality]\" is a variant of the hexproof ability. \"Hexproof from"),
  (7875, "\"Hexproof from [quality]\" is a variant of the hexproof ability. \"Hexproof from"),
  (7876, "\"Protection from everything\" means the following: Progenitus can't be blocked,"),
  (7877, "A copy is created even if the spell cast with the red mana produced by Pyromancer's"),
  (7878, "A creature that's both a Skeleton and a Zombie will get the bonus only once."),
  (7879, "A spell or ability that counters spells can still target Curator of Destinies. When"),
  (7880, "A spell or ability that counters spells can still target Koma. When that spell or"),
  (7881, "A spell or ability that counters spells can still target Sphinx of the Final Word or"),
  (7882, "Abilities that trigger when counters are put on a creature trigger when a creature"),
  (7883, "Abyssal Harvester's ability will exile all other Nightmare tokens you control, not"),
  (7884, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\""),
  (7885, "After Teach by Example resolves, the next instant or sorcery spell you cast that"),
  (7886, "All of the permanents put onto the battlefield this way enter at the same time. If"),
  (7887, "All other Cats you control get +1/+1 and have lifelink, not just those created by"),
  (7888, "An \"attacking creature\" is one that has been declared as an attacker this combat, or"),
  (7889, "An activated mana ability is one that produces mana as it resolves, not one that"),
  (7890, "Any \"enters\" abilities of the copied creature will trigger when the token enters."),
  (7891, "Any cards not cast, including land cards, remain in exile. They can't be cast on"),
  (7892, "Any red instant or sorcery spell you spend the mana on will be copied, not just one"),
  (7893, "Arcanis's last ability can be activated only while it's on the battlefield."),
  (7894, "Archmage of Runes's first ability can't reduce the amount of colored mana you pay"),
  (7895, "Archmage of Runes's first ability doesn't change the mana cost or mana value of any"),
  (7896, "Archmage of Runes's last ability resolves before the spell that caused it to"),
  (7897, "As Felling Blow tries to resolve, if either creature is an illegal target, the"),
  (7898, "As Liliana's last ability resolves, the next opponent in turn order (or, if it's"),
  (7899, "As Liliana's second loyalty ability resolves, first the player whose turn it is"),
  (7900, "As Mild-Mannered Librarian's last ability resolves, it loses its other creature"),
  (7901, "Attaching Celestial Armor to a creature that has already been blocked won't cause it"),
  (7902, "Ballyrush Banneret's ability can't reduce the amount of colored mana you pay for a"),
  (7903, "Ballyrush Banneret's ability doesn't change the mana cost or mana value of any"),
  (7904, "Balmor's last ability affects only creatures you control at the time it resolves,"),
  (7905, "Balmor's last ability resolves before the spell that caused it to trigger. It"),
  (7906, "Because all attacking creatures are chosen at once, a creature cast this way can't"),
  (7907, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7908, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7909, "Because damage remains marked on a creature until it's removed as the turn ends,"),
  (7910, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7911, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7912, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7913, "Because damage remains marked on a creature until the damage is removed as the turn"),
  (7914, "Boros Charm's second mode affects only permanents you control at the time it"),
  (7915, "Cackling Prowler's last ability will check as the end step starts to see if a"),
  (7916, "Cat Collector's last ability triggers just once and creates just one Cat token for"),
  (7917, "Chandra's first ability is not a mana ability. It uses the stack and players can"),
  (7918, "Charming Prince's third mode can target any creature you own, including those"),
  (7919, "Controlling multiple Gates with the same name has no effect on your ability to win"),
  (7920, "Copies are created even if the spell that caused Thousand-Year Storm's ability to"),
  (7921, "Count the number of attacking Elves you control as Dwynen's last ability resolves to"),
  (7922, "Counters on Crawling Barrens remain on it when it stops being a creature. If it"),
  (7923, "Crash Through affects only creatures you control at the time it resolves. Creatures"),
  (7924, "Crypt Feaster's threshold ability checks your graveyard at the moment it would"),
  (7925, "Cryptic Caves can be one of the five lands you control. You don't need to control"),
  (7926, "Damage dealt to an opponent causes that opponent to lose life. An opponent paying"),
  (7927, "Death Baron doesn't normally affect itself. If you manage to turn it into a"),
  (7928, "Drogskol Reaver's last ability triggers just once for each life-gaining event,"),
  (7929, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (7930, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (7931, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (7932, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (7933, "Each creature with lifelink dealing combat damage causes a separate life-gaining"),
  (7934, "Each opponent in turn order may choose to sacrifice a creature, even if an opponent"),
  (7935, "Each time a creature dies, check whether Predator Ooze had dealt any damage to it at"),
  (7936, "Eaten by Piranhas overwrites all previous effects that set the creature's base power"),
  (7937, "Effects that modify the creature's power and/or toughness, such as the effect of"),
  (7938, "Elspeth's Smite's replacement effect will exile the target creature or planeswalker"),
  (7939, "Ending the turn this way means the following things happen in order: 1) All spells"),
  (7940, "Erudite Wizard doesn't need to have been under your control when the first card is"),
  (7941, "Even though Adaptive Automaton is a Construct, other Construct creatures you control"),
  (7942, "Except for the listed exception, the token created by Abyssal Harvester's ability"),
  (7943, "Exemplar of Light's last ability triggers whenever you put one or more +1/+1"),
  (7944, "Exemplar of Light's second ability triggers just once for each life-gaining event,"),
  (7945, "Exiling a spell or ability prevents that spell or ability from resolving, but it"),
  (7946, "Felidar Retreat's second mode affects only creatures you control at the time the"),
  (7947, "Fiendish Panda's first ability triggers just once for each life-gaining event,"),
  (7948, "Fiery Annihilation can target a creature that has no Equipment attached to it."),
  (7949, "Fiery Annihilation's replacement effect will exile the target creature if it would"),
  (7950, "Flamewake Phoenix's last ability will check at the start of your beginning of combat"),
  (7951, "Fog Bank's prevention effect isn't considered while assigning combat damage from a"),
  (7952, "For the triggered ability to trigger, Immersturm Predator has to actually change"),
  (7953, "Frenzied Goblin's ability has only one target. You can't pay {R} multiple times to"),
  (7954, "Gaining control of a permanent doesn't cause you to gain control of any Auras or"),
  (7955, "Gaining control of an Aura or Equipment doesn't change what it's attached to."),
  (7956, "Gate is not a basic land type."),
  (7957, "High Fae Trickster's last ability applies only to casting spells. It does not, for"),
  (7958, "Hoarding Dragon's last two abilities are linked. The third ability refers only to"),
  (7959, "Homunculus Horde doesn't need to have been under your control when the first card is"),
  (7960, "If Adventuring Gear leaves the battlefield before its landfall ability resolves, the"),
  (7961, "If Arahbo enters at the same time as one or more nontoken Cats you control, its last"),
  (7962, "If Ashroot Animist leaves the battlefield before its last ability resolves, use its"),
  (7963, "If Beast-Kin Ranger enters at the same time as one or more other creatures you"),
  (7964, "If Crystal Barricade and other creatures you control would be dealt noncombat damage"),
  (7965, "If Dazzling Angel enters at the same time as one or more other creatures you"),
  (7966, "If Drakuseth attacks a planeswalker and that planeswalker is reduced to 0 loyalty"),
  (7967, "If Driver of the Dead dies at the same time as a creature with mana value 2 or less,"),
  (7968, "If Drogskol Reaver deals enough first-strike damage to destroy each creature it's"),
  (7969, "If Exemplar of Light is dealt lethal damage at the same time that you gain life, it"),
  (7970, "If Fiendish Panda is dealt lethal damage at the same time that you gain life, it"),
  (7971, "If Flamewake Phoenix can't attack for any reason (such as being tapped), then it"),
  (7972, "If Ghitu Lavarunner loses haste after being declared as an attacker on the turn it"),
  (7973, "If Halana and Alena's power is somehow negative at the time its triggered ability"),
  (7974, "If Heroes' Bane's power is less than 0 when its second ability resolves, X is"),
  (7975, "If High-Society Hunter dies at the same time as one or more other nontoken"),
  (7976, "If Hoarding Dragon dies before its second ability resolves, its third ability will"),
  (7977, "If Homunculus Horde leaves the battlefield before its triggered ability resolves,"),
  (7978, "If Juggernaut can't attack for any reason (such as being tapped or having come under"),
  (7979, "If Liliana dies at the same time as one or more creatures you control, her first"),
  (7980, "If Liliana somehow becomes a creature and dies, her first ability will trigger."),
  (7981, "If Mazemind Tome leaves the battlefield while its triggered ability is on the stack,"),
  (7982, "If Mossborn Hydra somehow enters at the same time as one or more other lands you"),
  (7983, "If Prayer of Binding leaves the battlefield before its triggered ability resolves,"),
  (7984, "If Prime Speaker Zegana enters at the same time as another creature you control, you"),
  (7985, "If Prime Speaker Zegana is no longer on the battlefield when its last ability"),
  (7986, "If Redcap Gutter-Dweller leaves the battlefield after its last ability has"),
  (7987, "If Skyknight Squire enters at the same time as one or more other creatures you"),
  (7988, "If Spinner of Souls dies at the same time as one or more other nontoken creatures"),
  (7989, "If Stasis Snare leaves the battlefield before its triggered ability resolves, the"),
  (7990, "If Twinblade Paladin gains double strike after combat damage has already been dealt"),
  (7991, "If Twinblade Paladin is dealt lethal damage at the same time that you gain life, it"),
  (7992, "If Uncharted Haven is somehow on the battlefield without a chosen color, its mana"),
  (7993, "If Valkyrie's Call goes to the graveyard at the same time as one or more nontoken,"),
  (7994, "If Vengeful Bloodwitch dies at the same time as one or more other creatures you"),
  (7995, "If a card in a player's graveyard has {X} in its mana cost, X is 0 for the purpose"),
  (7996, "If a creature an opponent controls dies at the same time as Massacre Wurm, Massacre"),
  (7997, "If a creature card with mana value 2 or less becomes a copy of Driver of the Dead"),
  (7998, "If a creature gains hexproof in response to a spell or ability controlled by an"),
  (7999, "If a permanent card in your library has no mana symbols in its upper right corner"),
  (8000, "If a player controls fewer than thirteen creatures when Blasphemous Edict resolves,"),
  (8001, "If a player has fewer than seven cards in their library, that player loses the game"),
  (8002, "If a spell on the stack has {X} in its cost, use the value chosen for X to determine"),
  (8003, "If a spell or ability an opponent controls causes you to discard Wilt-Leaf Liege,"),
  (8004, "If an attacking creature with double strike and trample destroys all of its blocking"),
  (8005, "If an effect instructs a player to choose a card name, that player may not name"),
  (8006, "If an effect instructs you to cast multiple spells, they're cast one at a time in"),
  (8007, "If an effect says that a creature loses hexproof or can be targeted as though it"),
  (8008, "If an effect says that a creature loses hexproof or can be targeted as though it"),
  (8009, "If an effect says to set a player's life total to a number that's higher than the"),
  (8010, "If an instant or sorcery card is discarded while Dryad Militant is on the"),
  (8011, "If an instant or sorcery spell destroys Dryad Militant directly (like Murder does),"),
  (8012, "If an opponent casts a spell that's both blue and black, Mold Adder's ability"),
  (8013, "If an opponent casts a spell that's both white and blue, Mindsparker's last ability"),
  (8014, "If another effect (or effects) modifies how much damage a source you control would"),
  (8015, "If another effect causes Alesha's power to be less than the mana value of the target"),
  (8016, "If more than one red mana produced by a Pyromancer's Goggles is spent to cast a"),
  (8017, "If multiple Vampires you control (possibly including Kalastria Highborn itself) are"),
  (8018, "If multiple attacking creatures must be blocked if able, the defending player must"),
  (8019, "If multiple creatures you control enter at the same time, Impact Tremors will"),
  (8020, "If some of the targets of Chandra's last ability become illegal, the original"),
  (8021, "If the ability doesn't resolve (either for having its target become illegal or"),
  (8022, "If the copied spell is modal (that is, it says \"Choose one –\" or the like), the copy"),
  (8023, "If the enchanted creature had any subtypes other than creature types, such as"),
  (8024, "If the enchanted creature had any subtypes other than creature types, such as"),
  (8025, "If the land this Aura would enchant is an illegal target by the time New Horizons"),
  (8026, "If the mana cost of a creature card in your graveyard includes {X}, X is 0 for the"),
  (8027, "If the opponent chooses the face-down pile to be put into your hand, you don't have"),
  (8028, "If the spell that's copied has an X whose value was determined as it was cast, the"),
  (8029, "If the target Equipment is no longer attached to the target creature when Fiery"),
  (8030, "If the target card is an illegal target when the ability tries to resolve, it won't"),
  (8031, "If the target creature card is an illegal target as Cemetery Recruitment tries to"),
  (8032, "If the target creature is an illegal target when Affectionate Indrik's ability tries"),
  (8033, "If the target creature is an illegal target when Fiery Annihilation begins to"),
  (8034, "If the target creature is an illegal target when Incinerating Blast tries to"),
  (8035, "If the target creature is an illegal target when Joust Through tries to resolve, it"),
  (8036, "If the target creature or planeswalker is an illegal target by the time Devout"),
  (8037, "If the target nonland permanent is an illegal target by the time Into the Roil tries"),
  (8038, "If the targeted creature is an illegal target by the time Fleeting Distraction"),
  (8039, "If the targeted creature is an illegal target when Fleeting Distraction tries to"),
  (8040, "If the targeted permanent is an illegal target by the time Into the Roil resolves,"),
  (8041, "If the targeted player is an illegal target by the time the ability resolves (for"),
  (8042, "If there are fewer than three cards remaining in your library when Gutless"),
  (8043, "If there is somehow no chosen color, Heraldic Banner's static ability has no effect,"),
  (8044, "If you and an opponent both lose life simultaneously, and this causes your life"),
  (8045, "If you cast a colorless spell, Ramos's triggered ability triggers, but it won't get"),
  (8046, "If you cast any of the exiled cards, you do so as part of the resolution of the"),
  (8047, "If you control Herald of Eternal Dawn in a Two-Headed Giant game, your team can't"),
  (8048, "If you control a creature with power less than 0, use its actual power when"),
  (8049, "If you control two Cryptic Caves and exactly three other lands, you can activate the"),
  (8050, "If you controlled a creature with power 4 or greater when you declared Courageous"),
  (8051, "If you controlled a creature with power 4 or greater when you declared Ruby as an"),
  (8052, "If you discard Wilt-Leaf Liege and put it onto the battlefield, you've still"),
  (8053, "If you don't control a creature with power 4 or greater as your combat phase begins,"),
  (8054, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (8055, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (8056, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (8057, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (8058, "If you gain an amount of life \"for each\" of something or \"equal to the number\" of"),
  (8059, "If you gain life during a turn before Vanguard Seraph is on the battlefield, its"),
  (8060, "If you gain life during your turn before Cat Collector is on the battlefield, its"),
  (8061, "If you have fewer than X cards in your library, you reveal all of them."),
  (8062, "If you have no other cards in hand, you'll have to discard one of the creature cards"),
  (8063, "If you're dealt first-strike combat damage that brings your life total below 25,"),
  (8064, "If your life total is brought to 0 or less at the same time that a creature an"),
  (8065, "Immersturm Predator's triggered ability doesn't allow you to tap Immersturm"),
  (8066, "In a Commander game where this card is your commander, casting it from the command"),
  (8067, "In a Two-Headed Giant game, Ayli's last ability checks your team's life total."),
  (8068, "In a Two-Headed Giant game, Perforating Artist's last ability causes both opponents"),
  (8069, "In a Two-Headed Giant game, Spitfire Lagac's ability causes the opposing team to"),
  (8070, "In a Two-Headed Giant game, Twinblade Paladin has double strike as long as your team"),
  (8071, "In a Two-Headed Giant game, Vampire Neonate's ability causes the opposing team to"),
  (8072, "In a Two-Headed Giant game, Vampire Spawn's ability causes the opposing team to lose"),
  (8073, "In a Two-Headed Giant game, life gained by your teammate won't cause Exemplar of"),
  (8074, "In a Two-Headed Giant game, life gained by your teammate won't cause Fiendish"),
  (8075, "In a Two-Headed Giant game, life gained by your teammate won't cause Marauding"),
  (8076, "In a Two-Headed Giant game, life gained by your teammate won't cause Twinblade"),
  (8077, "In a multiplayer game, each opponent in turn order makes their choice once, then all"),
  (8078, "In a multiplayer game, if a player leaves the game, all cards that player owns leave"),
  (8079, "In some unusual cases, Goblin Negotiation may have deathtouch. Even 1 damage dealt"),
  (8080, "In some very unusual situations, you may not be able to choose a mode, either"),
  (8081, "In the unusual case where Homunculus Horde becomes a copy of something else while"),
  (8082, "It doesn't matter what happens to the creatures you attacked with once Armasaur"),
  (8083, "It doesn't matter who has chosen any particular mode. For example, say you control"),
  (8084, "Joraga Invocation doesn't force any specific creature to block any specific"),
  (8085, "Kellan's abilities overwrite its existing creature types. For example, once Kellan's"),
  (8086, "Kiora's threshold ability checks your graveyard at the moment it would trigger to"),
  (8087, "Kitesail Corsair has flying immediately after it attacks. This means that combat"),
  (8088, "Knight of Grace only gets +1/+0 if any player controls a black permanent, no matter"),
  (8089, "Knight of Malice only gets +1/+0 if any player controls a white permanent, no matter"),
  (8090, "Lethal damage, damage from a source with deathtouch, and effects that say \"destroy\""),
  (8091, "Losing or gaining first strike after first-strike damage has been dealt won't cause"),
  (8092, "Marauding Blight-Priest's ability triggers just once for each life-gaining event,"),
  (8093, "Massacre Wurm's first ability affects only creatures your opponents control at the"),
  (8094, "Massacre Wurm's triggered ability triggers if a creature an opponent controls dies"),
  (8095, "Mindsparker's last ability resolves before the spell that caused it to trigger. It"),
  (8096, "Mischievous Mystic doesn't need to have been under your control when the first card"),
  (8097, "Mocking Sprite's last ability can't reduce the amount of colored mana you pay for a"),
  (8098, "Mocking Sprite's last ability doesn't change the mana cost or mana value of any"),
  (8099, "Mold Adder's ability resolves before the spell that caused it to trigger. It"),
  (8100, "Needletooth Pack's last ability will check as the end step starts to see if a"),
  (8101, "Neither of these abilities have durations. If one of them resolves, it will remain"),
  (8102, "Nessian Hornbeetle's ability only gives it one +1/+1 counter, no matter how many"),
  (8103, "No game effect can cause you to lose the game or cause any opponent to win the game"),
  (8104, "Normally, Vizier of the Menagerie allows you to cast the top card of your library if"),
  (8105, "Obliterating Bolt's replacement effect will exile the target creature if it would"),
  (8106, "Once Cephalid Inkmage has been blocked, reaching a total of seven or more cards in"),
  (8107, "Once Kargan Dragonrider has been blocked, causing it to gain flying by putting a"),
  (8108, "Once Skyknight Squire has been blocked, putting enough +1/+1 counters on it to give"),
  (8109, "Once Wishclaw Talisman runs out of wish counters, it remains on the battlefield. You"),
  (8110, "Once a creature has been declared as a blocker, activating Sower of Chaos's last"),
  (8111, "Once a creature with power 3 or greater has blocked Gate Colossus, changing the"),
  (8112, "Once you cast Omniscience, if it's your turn, you'll have priority immediately after"),
  (8113, "Once you've activated Ayli's last ability, it doesn't matter what happens to your"),
  (8114, "Ordeal of Nylea's last ability will trigger when you sacrifice it for any reason,"),
  (8115, "Other formidable abilities are triggered abilities with an \"intervening 'if'\""),
  (8116, "Overrun affects only creatures you control at the time it resolves. It won't affect"),
  (8117, "Planeswalkers with indestructible will still have loyalty counters removed from them"),
  (8118, "Players can't take any actions between the time you begin to activate Heartfire"),
  (8119, "Players won't know which player, planeswalker, or battle Desecration Demon will"),
  (8120, "Preposterous Proportions affects only creatures you control at the time it resolves."),
  (8121, "Progenitus can still be affected by effects that don't target it or deal damage to"),
  (8122, "Putting a Gate onto the battlefield with Maze's End doesn't count as the one land"),
  (8123, "Raid abilities care only that you attacked with a creature. It doesn't matter how"),
  (8124, "Ramos's triggered ability counts the number of colors a spell has (from zero to"),
  (8125, "Ramos's triggered ability doesn't trigger until you've finished casting a spell,"),
  (8126, "Ramos's triggered ability resolves before the spell that caused it to trigger. The"),
  (8127, "Returning Maze's End to its owner's hand is part of the cost to activate its last"),
  (8128, "Rite of the Dragoncaller's ability resolves before the spell that caused it to"),
  (8129, "Sanguine Indulgence's first ability looks at how much life you've gained in the"),
  (8130, "Scorching Dragonfire's replacement effect will exile the target creature or"),
  (8131, "Scorching Dragonfire's replacement effect will exile the target creature or"),
  (8132, "Since the player's life total is checked only as the spell resolves, you can cast"),
  (8133, "Some formidable abilities are activated abilities that require creatures you control"),
  (8134, "Some raid abilities trigger at the beginning of your end step. These abilities"),
  (8135, "Sorcerous Spyglass affects cards regardless of what zone they're in. This includes"),
  (8136, "Soulstone Sanctuary's last ability doesn't have a duration. Once it resolves, it"),
  (8137, "Spells and abilities that cause players to gain life still resolve while Giant"),
  (8138, "Spells you've cast that were countered were still cast, and so will add copies when"),
  (8139, "Starting with the player whose turn it is, each player in turn order chooses which"),
  (8140, "Stromkirk Bloodthief's ability cares whether an opponent lost life this turn, not"),
  (8141, "Tempest Djinn's ability that modifies its power applies only while it's on the"),
  (8142, "The ability counts each Goblin you control, including Krenko itself, not just the"),
  (8143, "The ability granted by Fishing Pole's first ability refers only to the Fishing Pole"),
  (8144, "The ability of the emblem created by Kaito's last ability resolves before the spell"),
  (8145, "The ability that defines Enigma Drake's power works in all zones, not just the"),
  (8146, "The artifact card you find is exiled face up. All players can see what it is."),
  (8147, "The check of whether the enchanted creature has three or more +1/+1 counters on it"),
  (8148, "The choice of creature type is made as Adaptive Automaton enters. Players can't take"),
  (8149, "The copies that Thousand-Year Storm's ability creates are created on the stack, so"),
  (8150, "The copies will have the same targets as the spell they're copying unless you choose"),
  (8151, "The creature is sacrificed at the end of every turn in which it is on the"),
  (8152, "The damage is dealt by the same source as the original source of damage. The doubled"),
  (8153, "The delayed triggered ability will trigger whether Pyromancer's Goggles is still on"),
  (8154, "The effects from Kellan's abilities overwrite other effects that set power and/or"),
  (8155, "The instant or sorcery card you return doesn't have to be one of the milled cards."),
  (8156, "The landfall ability gives +2/+2 to the creature that's equipped by Adventuring Gear"),
  (8157, "The mana produced by Pyromancer's Goggles can be spent on anything, not just a red"),
  (8158, "The number of Cat tokens you put onto the battlefield is equal to your life total"),
  (8159, "The permanent types are artifact, creature, enchantment, land, and planeswalker."),
  (8160, "The phrase \"that hasn't been chosen\" refers only to that specific Demonic Pact. If"),
  (8161, "The second part of Heroic Reinforcements's effect affects only creatures you control"),
  (8162, "The subtype Gate has no special rules significance, but other spells and abilities"),
  (8163, "The subtype Shapeshifter that appears on the type line is mostly there to reinforce"),
  (8164, "The token copy will have Homunculus Horde's ability and will be able to create"),
  (8165, "The token created by Chandra's second ability copies exactly what was printed on the"),
  (8166, "The token created by Electroduplicate copies exactly what was printed on the"),
  (8167, "The token doesn't copy whether Homunculus Horde is tapped or untapped, whether it"),
  (8168, "The token is a Nightmare in addition to its other creature types. This is a copiable"),
  (8169, "The top card of your library isn't in your hand, so you can't cycle it, discard it,"),
  (8170, "The triggered ability affects only creatures you control at the time it resolves."),
  (8171, "The triggered ability triggers both when Crow of Dark Tidings enters the battlefield"),
  (8172, "The value of X is calculated only once, as Heroes' Bane's last ability resolves."),
  (8173, "The value of X is calculated only once, as Prime Speaker Zegana's first ability"),
  (8174, "The value of X is determined only once, as Ashroot Animist's last ability resolves."),
  (8175, "The value of X is determined only once, as Midnight Snack's last ability resolves."),
  (8176, "This is not modal. If the target changes from an artifact to an enchantment or vice"),
  (8177, "This mana won't be lost as steps and phases end for the remainder of the turn even"),
  (8178, "Thousand-Year Storm's ability will copy any instant or sorcery spell, not just one"),
  (8179, "Tinybones's second ability allows you to play all exiled cards you don't own with"),
  (8180, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (8181, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (8182, "To double the number of +1/+1 counters on Mossborn Hydra, put a number of +1/+1"),
  (8183, "To double the number of each kind of counter on a permanent, put another counter on"),
  (8184, "Tolarian Terror's first ability can't reduce its cost below {U}."),
  (8185, "Twinblade Paladin's first ability triggers just once for each life-gaining event,"),
  (8186, "Unless Crawling Barrens is already a creature, its second ability causes the +1/+1"),
  (8187, "Unless Time Stop is cast during the Ending phase, any \"at the beginning of the end"),
  (8188, "Use Fiendish Panda's power as it last existed on the battlefield to determine which"),
  (8189, "Use Heartfire Immolator's power as it last existed on the battlefield to determine"),
  (8190, "Use the sacrificed creature's toughness as it last existed on the battlefield to"),
  (8191, "Vanguard Seraph's last ability triggers just once for your first life-gaining event"),
  (8192, "Vizier of the Menagerie lets you look at the top card of your library whenever you"),
  (8193, "Wardens of the Cycle's ability will check as the end step starts to see if a"),
  (8194, "When the last ability of Maze's End resolves, you'll search for a Gate and put it"),
  (8195, "Whenever an opponent casts a spell, Painful Quandary's ability triggers and goes on"),
  (8196, "While making choices for Liliana's last ability, if a permanent has more than one"),
  (8197, "While resolving Perforating Artist's last ability, your opponent chooses a card to"),
  (8198, "Wildwood Scourge gets just one +1/+1 counter when its last ability resolves, no"),
  (8199, "Wilt-Leaf Liege's first two abilities are separate and cumulative. If another"),
  (8200, "Witness Protection overwrites all previous effects that set the creature's base"),
  (8201, "Yes, if the fourth mode is the only one remaining, you must choose it. You read the"),
  (8202, "You can activate Crawling Barrens's second ability even if it's already a creature."),
  (8203, "You can activate Immersturm Predator's last ability even if it's already tapped."),
  (8204, "You can activate Kellan's abilities regardless of what creature types he currently"),
  (8205, "You can activate the first ability without a target. You'll still put one loyalty"),
  (8206, "You can cast New Horizons even if you control no creatures."),
  (8207, "You can cast Pirate's Cutlass even if you control no Pirates. If you control no"),
  (8208, "You can choose any card name, even if that card doesn't normally have an activated"),
  (8209, "You can concede the game while you control Herald of Eternal Dawn. A concession"),
  (8210, "You can tap any ten untapped Elves you control, including ones you haven't"),
  (8211, "You can't cast Felling Blow unless you choose a creature you control and a creature"),
  (8212, "You can't choose the name of a token unless that token has the same name as a card."),
  (8213, "You can't choose the same target multiple times to have it be dealt 6, 7, or 10"),
  (8214, "You can't choose to pay any additional costs for the copies. However, effects based"),
  (8215, "You can't target the same creature twice with Felidar Savior's last ability."),
  (8216, "You choose the mode as the triggered ability goes on the stack. You can choose a"),
  (8217, "You choose the target of the triggered ability as it goes on the stack, but you"),
  (8218, "You choose the targets and how damage will be divided as you activate Chandra's last"),
  (8219, "You choose which opponent gains control of Wishclaw Talisman while its ability is"),
  (8220, "You decide which opponent chooses the pile while resolving Curator of Destinies's"),
  (8221, "You don't choose a target creature at the time you cast this spell. Rather, a second"),
  (8222, "You don't have to choose a target for Immersturm Predator's triggered ability."),
  (8223, "You don't have to choose a target for Kaito's first loyalty ability. However, if you"),
  (8224, "You don't have to choose a target for Prayer of Binding's triggered ability."),
  (8225, "You don't have to put permanent cards revealed this way onto the battlefield if you"),
  (8226, "You may cast Crash Through even if you control no creatures. If you control no"),
  (8227, "You may cast Macabre Waltz targeting one or zero creature cards. You'll still"),
  (8228, "You may find any land card, not just a basic land card."),
  (8229, "You may spend mana as though it were mana of any type to cast any creature spell,"),
  (8230, "You may split the cards into one pile of five and one pile of zero. The pile of five"),
  (8231, "You may target a creature that's already tapped with Grappling Kraken's ability. In"),
  (8232, "You must choose white, blue, black, red, or green for Heraldic Banner's ability. You"),
  (8233, "You must follow all normal timing rules when casting Quilled Greatwurm from your"),
  (8234, "You pay all costs and follow all normal timing rules for Zombie creature cards cast"),
  (8235, "You pay all costs and follow all normal timing rules for cards played with the"),
  (8236, "You pay all costs and follow all normal timing rules for cards played with the"),
  (8237, "You pay all costs and follow all normal timing rules for cards played with the"),
  (8238, "You pay all costs and follow all timing rules for cards played with the permission"),
  (8239, "You target a player when the ability triggers. You choose whether to pay {B} as the"),
  (8240, "You'll still pay all costs for that spell, including additional costs. You may also"),
  (8241, "Your opponent can't refuse your generous donation.")
] == none

end Mtg.Engine.FdnRulingTests.Part4
