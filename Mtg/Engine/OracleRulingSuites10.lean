import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.ThroughTheOmenpaths
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Catalog.OmenpathsBonusSheet
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.RealityFractureFixtures

/-! ## Consolidated from `Om1OracleTests.lean` -/

section
/-! ## Consolidated from `Om1OracleTests.lean` -/

-- Merged from Om1OracleTests.lean
/-!
# Through the Omenpaths (OM1) Oracle rulings table invariants

Every official Gatherer judge ruling for *Through the Omenpaths* (OM1) is
recorded in `uniqueOracleRulings`. Full OM1 catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks for every new OM1 ruling (`5052`–`5094`) live in
`Mtg.Engine.Om1OracleTests2` and `Mtg.Engine.Om1OracleTests3`, and OM1 card and
mechanic checks live in `Mtg.Engine.Tests.ThroughTheOmenpaths`.
-/

namespace Mtg.Engine.Om1RulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueOm1OracleRulingCount == 119
#guard uniqueOm1OracleRulings.all (fun r => (om1Ruling r.id).id == r.id)
#guard uniqueOm1OracleRulings.all (fun r => r.sets.any (· == "om1"))
#guard (uniqueOm1OracleRulings.filter (fun r => r.id ≥ 5052)).size == 43

end Mtg.Engine.Om1RulingTests.Part1

-- Merged from Om1OracleTests2.lean
/-
# Engine behavior for Through the Omenpaths (OM1) judge rulings (part 2)

Live `Game` checks for 21 of the 43 new official Gatherer OM1 Oracle rulings:
- **`Enweb`** (`5056`, `5079`, `5094`): alternative-cost exclusivity (cannot
  combine with flashback/another alternative cost) and mandatory additional
  costs/taxes on top of enweb (`5056`), tapping an untapped mana creature during
  casting and returning that same creature to pay enweb (`5079`), and normal
  timing rules for creatures vs. instants with enweb (`5094`).
- **`The Terminus of Return`** (`5052`, `5055`, `5087`): `"harnessed"`
  designation activating its `Origin` upkeep ability (`5052`), unharnessed
  battlefield and non-battlefield absence of the `Origin` ability (`5087`), and
  non-copiability of the `"harnessed"` designation (`5055`).
- **`Goben, Gene-Splice Savant` // `Fleem, Goben's Creation` & `Exclusive Nightclub`**
  (`5057`, `5058`, `5091`): Fleem's cost reduction does not grant graveyard
  casting (`5057`) and reduces only generic mana (`5058`); costless Mayhem on
  `Exclusive Nightclub` (CR 702.187c) respects land plays (`5091`).
- **`Bayo, Irritable Instructor`** (`5054`, `5073`, `5090`): unspent red mana
  persists across steps/phases/turns while other colors empty (`5090`);
  leaves-battlefield trigger stacks without a target and fires a targeted
  reflexive trigger on paying `{X}` (`5054`); remaining red mana empties at end
  of step after Bayo leaves with no penalty (`5073`).
- **`Neach, Pinnacle Pariah`** (`5063`, `5082`): maximum hand size timestamp
  ordering against no-maximum-hand-size (`5063`), and end-step draw interaction
  with draw replacement effects (`5082`).
- **`Egrix the Bile Bulwark`** (`5053`) & **`Olx, Mouth to Many Eyes`** (`5072`):
  attack-trigger top-library look/play ending at cleanup (`5053`) and continuous
  top-library look/cast (`5072`).
- **`Arachnomania`** (`5066`, `5067`, `5074`): legend-rule exemption when
  controlling a legendary Spider plus one (`5066`) or two (`5067`) legendary
  non-Spiders with the same name, and once-per-turn copy suppression including
  already-stacked instances (`5074`).
- **`Kraza, the Swarm as One`** (`5088`) & **`Lavabrink Repels the Magmaloth`**
  (`5068`): counter effects can still target spells/abilities without countering
  them (`5088`), and Chapter I affects creatures entering after resolution (`5068`).
-/

namespace Mtg.Engine.Om1RulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def om1Main2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrOm12 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingOm12 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingOm12 (mustApply g g.priority .pass) n

private def readyCreaturesOm12 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def discardCardOm12 (g : Game) (p : PlayerId) (id : ObjectId) : Game :=
  (g.move id (.graveyard p) none (verb := some .discard) (actor := some p)).1

private def advanceToOwnMainOm12 (g : Game) (p : PlayerId) (turns : Nat) : Game :=
  let rec go : Nat → Nat → Game → Game
    | 0, _, cur => cur
    | _, 0, cur => cur
    | fuel + 1, rem, cur =>
      let cur1 := skipTo (passBoth cur) .precombatMain 200
      if cur1.activePlayer == p then go fuel (rem - 1) cur1
      else go fuel rem cur1
  go (turns * 4 + 4) turns g

/-! ## 5056, 5079, 5094 — `Enweb` (CR 702.188a Arena equivalent) -/

#guard
  -- 5079: Llanowar Elves starts UNTAPPED and player 0 has only {2} (no {G}).
  -- Casting Zan, Tunnelweb Explorer (Enweb {2}{G}) offers enweb; player 0 taps
  -- Llanowar Elves for {G} during mana abilities (CR 601.2g) and then returns
  -- that newly tapped Llanowar Elves to hand to pay the enweb cost (CR 601.2h)!
  let g0 := addPermanent (withMana om1Main2 ⟨0⟩ .red 2) llanowarElves ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToHand g0 zanTunnelwebExplorer ⟨0⟩) forest ⟨0⟩
  let elf := namedPermanent g0 "Llanowar Elves"
  let zan := handCardNamed g0 ⟨0⟩ "Zan, Tunnelweb Explorer"
  let g1 := mustApply g0 ⟨0⟩ (.cast zan.id)
  let prompted := g1.pending == .chooseAlternativeCast ⟨0⟩ .webSlinging
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ (.tapForMana elf.id (.colored .green))
  let g4 := mustApply g3 ⟨0⟩ .pay
  let g5 := mustApply g4 ⟨0⟩ (.choosePermanents #[elf.id])
  let elfBounced := !onBattlefield g5 "Llanowar Elves" && inHand g5 ⟨0⟩ "Llanowar Elves"
  let g6 := Idle.settle g5 40
  prompted && elfBounced && onBattlefield g6 "Zan, Tunnelweb Explorer"

#guard
  -- 5056 & 5094:
  -- 1) 5094: Creature with enweb (Darval, Whose Web Protects) obeys sorcery timing
  --    (cannot be cast while Shock is on stack), while instant with enweb
  --    (Detect Intrusion) CAN be cast on the stack to counter Shock!
  -- 2) 5056a: Additional cost increase ({2} tax) must still be paid on top of enweb {W}
  --    (reverses with only {W}, succeeds with {2}{W}).
  -- 3) 5056b: Alternative-cost exclusivity — casting a spell for flashback (another
  --    alternative cost) does NOT offer enweb even with Surris, Silk-Tech Vanguard out!
  let taxPerm : CardDef := fromOracle [
    "Taxing Sphere", "{2}", "Artifact",
    "Creature spells your opponents cast cost {2} more to cast."
  ]
  let flashLegend : CardDef := fromOracle [
    "Heroic Decree", "{4}{W}", "Legendary Sorcery",
    "Flashback {2}{W}",
    "You gain 2 life."
  ]
  let g0 := addPermanent (everyColor om1Main2 ⟨0⟩ 4) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == bearId then { o with status := { o.status with tapped := true } } else o }
  let g0 := addToHand (addToHand (addToHand g0 shock ⟨0⟩) darvalWhoseWebProtects ⟨0⟩) detectIntrusion ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let darv := handCardNamed g0 ⟨0⟩ "Darval, Whose Web Protects"
  let det := handCardNamed g0 ⟨0⟩ "Detect Intrusion"
  let gStack := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let creatureBlockedOnStack := isErrOm12 (gStack.apply ⟨0⟩ (.cast darv.id))
  -- Detect Intrusion (instant) CAN be cast via enweb on the stack targeting Shock!
  let shockStackId := gStack.stack.back!.objectId
  let gDet1 := mustApply (mustApply (mustApply (mustApply (mustApply gStack ⟨0⟩ (.cast det.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.card shockStackId))) ⟨0⟩ .pay)
    ⟨0⟩ (.choosePermanents #[bearId])
  let gDetDone := Idle.settle gDet1 40
  let instantEnwebCountered := (gDetDone.player ⟨1⟩).life == 20 && inHand gDetDone ⟨0⟩ "Grizzly Bears"
  -- 5056a: Tax {2} on top of Darval's enweb {W}
  let gTax0 := addPermanent (addPermanent om1Main2 taxPerm ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearTaxId := (namedPermanent gTax0 "Grizzly Bears").id
  let gTax0 := { gTax0 with objects := gTax0.objects.map fun o =>
    if o.id == bearTaxId then { o with status := { o.status with tapped := true } } else o }
  let gTax1 := withMana (addToHand gTax0 darvalWhoseWebProtects ⟨0⟩) ⟨0⟩ .white 1
  let dTax := handCardNamed gTax1 ⟨0⟩ "Darval, Whose Web Protects"
  let gTaxFail := mustApply (mustApply (mustApply gTax1 ⟨0⟩ (.cast dTax.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let taxEnforced := inHand gTaxFail ⟨0⟩ "Darval, Whose Web Protects" && !onBattlefield gTaxFail "Darval, Whose Web Protects"
  let gTaxOk := Idle.settle (mustApply (mustApply (mustApply (mustApply (withMana gTax1 ⟨0⟩ .white 2)
    ⟨0⟩ (.cast dTax.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[bearTaxId])) 40
  let taxPaidOk := onBattlefield gTaxOk "Darval, Whose Web Protects"
  -- 5056b: Flashback from graveyard does not combine with Surris's granted enweb
  let gFb := addPermanent (addPermanent (everyColor om1Main2 ⟨0⟩ 5) surrisSilkTechVanguard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gFb := addToGraveyard gFb flashLegend ⟨0⟩
  let fbCard := namedGraveyardCard gFb ⟨0⟩ "Heroic Decree"
  let gFbCast := mustApply gFb ⟨0⟩ (.cast fbCard.id)
  let noEnwebWithFlashback := gFbCast.pending != .chooseAlternativeCast ⟨0⟩ .webSlinging
  creatureBlockedOnStack && instantEnwebCountered && taxEnforced && taxPaidOk && noEnwebWithFlashback

/-! ## 5052, 5055, 5087 — `The Terminus of Return` (`Origin` / harness, CR 701.64 & 702.186) -/

#guard
  -- 5052, 5055, 5087:
  -- 1) 5087: Unharnessed Terminus on battlefield has no upkeep trigger (and none in hand/graveyard).
  -- 2) 5052: Activating Harness sets the `.harnessed` designation and activates the Origin
  --    upkeep trigger, returning Grizzly Bears from graveyard to battlefield.
  -- 3) 5055: Copying harnessed Terminus produces an UNHARNESSED copy (does not trigger on upkeep),
  --    while the original stays harnessed even if it becomes a copy of another artifact!
  let g0 := addToGraveyard (addPermanent (addPermanent om1Main2 theTerminusOfReturn ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩
  let term0 := namedPermanent g0 "The Terminus of Return"
  let unharnessedNoAb := (g0.triggeredAbilities term0).isEmpty && !term0.status.harnessed
  -- Hand / graveyard also lack the origin ability (5087)
  let gZone := addToHand (addToGraveyard g0 theTerminusOfReturn ⟨0⟩) theTerminusOfReturn ⟨0⟩
  let handTerm := handCardNamed gZone ⟨0⟩ "The Terminus of Return"
  let gyTerm := namedGraveyardCard gZone ⟨0⟩ "The Terminus of Return"
  let offBfNoAb := handTerm.printed.triggeredAbilities.isEmpty && gyTerm.printed.triggeredAbilities.isEmpty
  -- Advance turn while unharnessed -> Hill Giant stays in graveyard
  let gUn := advanceToOwnMainOm12 g0 ⟨0⟩ 1
  let stayedInGy := !onBattlefield gUn "Hill Giant"
  -- Now harness The Terminus of Return ({6}{B}, {T}, Exile Grizzly Bears)!
  let gH0 := withMana gUn ⟨0⟩ .black 7
  let termH := namedPermanent gH0 "The Terminus of Return"
  let bearsId := (namedPermanent gH0 "Grizzly Bears").id
  let hIdx := abIdx gH0 termH "Harness"
  let gH1 := Idle.settle (mustApply (mustApply (mustApply gH0 ⟨0⟩ (.activate termH.id hIdx))
    ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[bearsId])) 40
  let termAfter := namedPermanent gH1 "The Terminus of Return"
  let isHarnessed := termAfter.status.harnessed && !(gH1.triggeredAbilities termAfter).isEmpty
  -- 5055: Copying harnessed Terminus produces an UNHARNESSED copy (no Origin trigger on P1's
  -- upkeep even with Craw Wurm in P1's graveyard), while harnessed Terminus temporarily becoming
  -- a copy of another artifact keeps its `.harnessed` designation and regains its Origin trigger
  -- once the copy effect ends!
  let plainRelic : CardDef := fromOracle ["Plain Relic", "{1}", "Artifact"]
  let gC0 := addToGraveyard (addPermanent gH1 plainRelic ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩
  let cloneId := (namedPermanent gC0 "Plain Relic").id
  let gC1 := gC0.createEffect (.copy cloneId theTerminusOfReturn)
  let cloneAfter := gC1.object! cloneId
  let copyNotHarnessed := !cloneAfter.status.harnessed && (gC1.triggeredAbilities cloneAfter).isEmpty
  -- 5055b: Harnessed Terminus temporarily becoming a copy of another artifact keeps `.harnessed`!
  let gC3 := gC1.createEffect (.layered (.objects #[termAfter.id]) (.copy plainRelic) .untilEndOfTurn)
  let staysHarnessed := (gC3.object! termAfter.id).status.harnessed &&
    (gC3.triggeredAbilities (gC3.object! termAfter.id)).isEmpty
  -- 5052 & 5055: Advance to P0's next main (passing P1's upkeep + P0's upkeep): P1's unharnessed
  -- copy does NOT return Craw Wurm, while P0's harnessed Terminus DOES return Hill Giant!
  let gNext := advanceToOwnMainOm12 gC3 ⟨0⟩ 1
  unharnessedNoAb && offBfNoAb && stayedInGy && isHarnessed &&
    copyNotHarnessed && staysHarnessed &&
    !onBattlefield gNext "Craw Wurm" && onBattlefield gNext "Hill Giant"

/-! ## 5057, 5058, 5091 — `Goben` // `Fleem` & `Exclusive Nightclub` -/

#guard
  -- 5091: Discard two Exclusive Nightclubs -> first can be played from graveyard via costless
  -- Mayhem (enters tapped, lose 2 life); second is rejected because no land plays remain!
  let g0 := addToHand (addToHand om1Main2 exclusiveNightclub ⟨0⟩) exclusiveNightclub ⟨0⟩
  let hIds := (g0.player ⟨0⟩).hand
  let g1 := discardCardOm12 (discardCardOm12 g0 ⟨0⟩ hIds[0]!) ⟨0⟩ hIds[1]!
  let gyClubs := (g1.player ⟨0⟩).graveyard.filter (fun id => (g1.object! id).name == "Exclusive Nightclub")
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.playLand gyClubs[0]!)) 40
  let secondBlocked := isErrOm12 (g2.apply ⟨0⟩ (.playLand gyClubs[1]!))
  let club := namedPermanent g2 "Exclusive Nightclub"
  club.status.tapped && (g2.player ⟨0⟩).life == 18 && secondBlocked

#guard
  -- 5057 & 5058: Fleem, Goben's Creation on battlefield:
  -- 1) 5057: Non-discarded card in graveyard cannot be cast.
  -- 2) 5058: Discarded {1}{B} creature cast via Mayhem reduces generic {1} to 0 but still
  --    requires {B} (reverses with 0 mana, succeeds with {B}).
  let blackBear : CardDef := fromOracle ["Night Stalker", "{1}{B}", "Creature — Zombie", "2/2"]
  let g0 := addPermanent (addToGraveyard om1Main2 blackBear ⟨0⟩) fleemGobensCreation ⟨0⟩ ⟨0⟩
  let undiscarded := namedGraveyardCard g0 ⟨0⟩ "Night Stalker"
  let cantCastUndiscarded := isErrOm12 ((withMana g0 ⟨0⟩ .black 2).apply ⟨0⟩ (.cast undiscarded.id))
  let g0h := addToHand g0 blackBear ⟨0⟩
  let g1 := discardCardOm12 g0h ⟨0⟩ (handCardNamed g0h ⟨0⟩ "Night Stalker").id
  let discId := (g1.player ⟨0⟩).graveyard.back!
  let g1Fail := mustApply (mustApply g1 ⟨0⟩ (.cast discId)) ⟨0⟩ .pay
  let failZeroMana := !onBattlefield g1Fail "Night Stalker" && (g1Fail.player ⟨0⟩).graveyard.contains discId
  let g2 := withMana g1 ⟨0⟩ .black 1
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast discId)) ⟨0⟩ .pay) 40
  cantCastUndiscarded && failZeroMana && onBattlefield g3 "Night Stalker"

/-! ## 5054, 5073, 5090 — `Bayo, Irritable Instructor` -/

#guard
  -- 5090: While Bayo is under your control, unspent red mana persists across steps/phases/turns
  -- while blue mana empties normally!
  let g0 := addPermanent om1Main2 bayoIrritableInstructor ⟨0⟩ ⟨0⟩
  let g0 := withMana (withMana g0 ⟨0⟩ .red 3) ⟨0⟩ .blue 2
  let g1 := advanceToOwnMainOm12 g0 ⟨0⟩ 1
  let pl1 := g1.player ⟨0⟩
  pl1.manaPool.red == 3 && pl1.manaPool.blue == 0

#guard
  -- 5054 & 5073: When Bayo leaves, trigger stacks without a target; resolving asks for {X} = 3,
  -- creating a reflexive trigger targeting player 1 (which players can respond to before resolution);
  -- remaining 1 red mana stays until end of step and then empties with no life loss!
  let g0 := withMana (addPermanent om1Main2 bayoIrritableInstructor ⟨0⟩ ⟨0⟩) ⟨0⟩ .red 4
  let bayo := namedPermanent g0 "Bayo, Irritable Instructor"
  let g1 := g0.destroyPermanent bayo
  let g2 := g1.receivePriority g1.activePlayer
  let noTargetYet := g2.pending == .none && g2.stack.size == 1
  let g3 := passUntilPendingOm12 g2 10
  let g4 := mustApply g3 ⟨0⟩ (.chooseX 3)
  let g5 := passUntilPendingOm12 g4 10
  -- Reflexive trigger now chooses target player 1 and sits on stack so players can respond!
  let g5t := mustApply g5 ⟨0⟩ (.target (.player ⟨1⟩))
  let canRespond := g5t.stack.size == 1 && (g5t.player ⟨1⟩).life == 20
  let g6 := Idle.settle g5t 40
  let dealt3 := (g6.player ⟨1⟩).life == 17 && (g6.player ⟨0⟩).manaPool.red == 1
  let g7 := skipTo g6 .beginningOfCombat 40
  noTargetYet && canRespond && dealt3 &&
    (g7.player ⟨0⟩).manaPool.red == 0 && (g7.player ⟨0⟩).life == 20

/-! ## 5063, 5082 — `Neach, Pinnacle Pariah` -/

#guard
  -- 5063: Timestamp ordering between Spellbook (no max hand size) and Neach (max hand size 8)
  let spellbook : CardDef := fromOracle ["Test Spellbook", "{0}", "Artifact", "You have no maximum hand size."]
  let gA := addPermanent (addPermanent om1Main2 spellbook ⟨0⟩ ⟨0⟩) neachPinnaclePariah ⟨0⟩ ⟨0⟩
  let gB := addPermanent (addPermanent om1Main2 neachPinnaclePariah ⟨0⟩ ⟨0⟩) spellbook ⟨0⟩ ⟨0⟩
  gA.effectiveMaxHandSize ⟨0⟩ == some 8 && gB.effectiveMaxHandSize ⟨0⟩ == none

#guard
  -- 5082: With 6 cards in hand and Thought Reflection ("If you would draw a card, draw two
  -- cards instead"), Neach's end-step draw of 2 becomes 4 cards drawn (ending at 10)!
  let thoughtRefl : CardDef := fromOracle [
    "Test Thought Reflection", "{4}{U}{U}{U}", "Enchantment",
    "If you would draw a card, draw two cards instead."
  ]
  let g0 := addPermanent (addPermanent om1Main2 neachPinnaclePariah ⟨0⟩ ⟨0⟩) thoughtRefl ⟨0⟩ ⟨0⟩
  let g0 := (List.replicate 6 plains).foldl (fun g c => addToHand g c ⟨0⟩) g0
  let g0 := (List.replicate 6 mountain).foldl (fun g c => addToLibraryTop g c ⟨0⟩) g0
  let g1 := Idle.settle (skipTo g0 .end 40) 40
  (g1.player ⟨0⟩).hand.size == 10

/-! ## 5053, 5072 — `Egrix the Bile Bulwark` & `Olx, Mouth to Many Eyes` -/

#guard
  -- 5053: Egrix attacks -> look-at-top and play-from-top (paying life for spells) active until
  -- cleanup, and gone on the next turn!
  let g0 := readyCreaturesOm12 (addPermanent om1Main2 egrixTheBileBulwark ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) mountain ⟨0⟩
  let egrix := namedPermanent g0 "Egrix the Bile Bulwark"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[egrix.id] (some ⟨1⟩) #[] #[] #[])
  let g3 := skipTo g2 .postcombatMain 60
  let canLook := g3.controlsLookAtTop ⟨0⟩
  let topMtn := (g3.player ⟨0⟩).library.back!
  let g4 := mustApply g3 ⟨0⟩ (.playLand topMtn)
  let topBears := (g4.player ⟨0⟩).library.back!
  let lifeBefore := (g4.player ⟨0⟩).life
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.cast topBears)) ⟨0⟩ .pay) 40
  let castForLife := onBattlefield g5 "Grizzly Bears" && (g5.player ⟨0⟩).life == lifeBefore - 2
  let g6 := advanceToOwnMainOm12 g5 ⟨0⟩ 1
  canLook && castForLife && !g6.controlsLookAtTop ⟨0⟩

#guard
  -- 5072: Olx continuously lets you look at the top card of your library (without using the
  -- stack) and cast a Spider spell from the top of your library!
  let g0 := withMana (addToLibraryTop (addPermanent om1Main2 olxMouthToManyEyes ⟨0⟩ ⟨0⟩)
    ademiOfTheSilkchutes ⟨0⟩) ⟨0⟩ .white 2
  let canLookNow := g0.controlsLookAtTop ⟨0⟩ && g0.stack.isEmpty
  let topId := (g0.player ⟨0⟩).library.back!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast topId)) ⟨0⟩ .pay) 40
  canLookNow && onBattlefield g1 "Ademi of the Silkchutes"

/-! ## 5066, 5067, 5074 — `Arachnomania` -/

#guard
  -- 5066 & 5067:
  -- 1) 5066: Control Arachnomania + a legendary Spider (Ademi of the Silkchutes) + a single
  --    legendary non-Spider with the SAME name (a second Ademi enchanted by Hide in Mundanity,
  --    becoming a Citizen and losing subtype Spider) -> legend rule puts NEITHER into graveyard!
  -- 2) 5067: Add a SECOND legendary non-Spider Ademi (now 1 Spider + 2 non-Spiders, all named
  --    "Ademi of the Silkchutes") -> legend rule applies ONLY to the two non-Spiders: one
  --    non-Spider stays, one non-Spider dies, and the Spider Ademi is untouched!
  let makeNonSpider (g : Game) (targetId : ObjectId) : Game :=
    let g1 := withMana (addToHand g hideInMundanity ⟨0⟩) ⟨0⟩ .blue 2
    let aura := handCardNamed g1 ⟨0⟩ "Hide in Mundanity"
    passUntilPendingOm12 (mustApply (proposeTargeted g1 ⟨0⟩ aura.id (.permanent targetId)) ⟨0⟩ .pay) 20
  let g0 := addPermanent (addPermanent (addPermanent om1Main2 arachnomania ⟨0⟩ ⟨0⟩)
    ademiOfTheSilkchutes ⟨0⟩ ⟨0⟩) ademiOfTheSilkchutes ⟨0⟩ ⟨0⟩
  let ademIds0 := ((g0.permanentsOf ⟨0⟩).filter (·.name == "Ademi of the Silkchutes")).map (·.id)
  let spiderId := ademIds0[0]!
  let nonSpider1 := ademIds0[1]!
  -- Turn second Ademi into a non-Spider Lizard -> 5066: both survive SBAs!
  let g1 := (makeNonSpider g0 nonSpider1).checkSBA
  let bothSurvive5066 :=
    g1.pending == .none &&
    ((g1.permanentsOf ⟨0⟩).filter (·.name == "Ademi of the Silkchutes")).size == 2 &&
    g1.hasSubtype (g1.object! spiderId) .spider &&
    !g1.hasSubtype (g1.object! nonSpider1) .spider
  -- Now add a third Ademi and turn it into a non-Spider Lizard too -> 2 non-Spiders + 1 Spider!
  let (g2, nonSpider2Obj) := g1.allocObject ademiOfTheSilkchutes ⟨0⟩ .battlefield (some ⟨0⟩)
  let g3 := (makeNonSpider g2 nonSpider2Obj.id).checkSBA
  -- Legend rule SBA triggers ONLY for the 2 non-Spider Ademis!
  let onlyNonSpidersInChoice :=
    match g3.pending with
    | .chooseLegend _ _ ids =>
      ids.size == 2 && !ids.contains spiderId &&
      ids.contains nonSpider1 && ids.contains nonSpider2Obj.id
    | _ => false
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.keepLegend nonSpider1)) 20
  let after5067 :=
    ((g4.permanentsOf ⟨0⟩).filter (·.name == "Ademi of the Silkchutes")).size == 2 &&
    (g4.object! spiderId).isOnBattlefield &&
    (g4.object! nonSpider1).isOnBattlefield &&
    (g4.findObject? nonSpider2Obj.id).isNone &&
    (g4.player ⟨0⟩).graveyard.any (fun id => (g4.object! id).name == "Ademi of the Silkchutes")
  bothSurvive5066 && onlyNonSpidersInChoice && after5067

#guard
  -- 5074: Cast a spell from exile with Arachnomania on board -> copy Arachnomania's trigger with
  -- Phenomena Recorder so TWO instances of Arachnomania's trigger are on the stack; accept the
  -- first (copying Shock once) -> the second already-stacked instance has NO effect, AND casting
  -- a second spell from exile this turn does NOT trigger Arachnomania again!
  let g0 := addPermanent om1Main2 arachnomania ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 phenomenaRecorder ⟨0⟩) ⟨0⟩ .white 1
  let recCard := handCardNamed g0 ⟨0⟩ "Phenomena Recorder"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast recCard.id)) ⟨0⟩ .pay) 40
  -- Put two Shocks in exile playable this turn (via Nia / Reality Fulcrum top-2 exile)
  let g1 := addToLibraryTop (addToLibraryTop g1 shock ⟨0⟩) shock ⟨0⟩
  let g1 := withMana (addToHand g1 realityFulcrum ⟨0⟩) ⟨0⟩ .red 4
  let rfCard := handCardNamed g1 ⟨0⟩ "Reality Fulcrum"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast rfCard.id)) ⟨0⟩ .pay) 40
  let exShocks := g2.objects.filter (fun o => o.zone == .exile && o.name == "Shock")
  let g2 := withMana g2 ⟨0⟩ .red 4
  -- Cast first Shock from exile -> Arachnomania triggers (stack has Shock + Arachnomania trigger)
  let g3 := mustApply (proposeTargeted g2 ⟨0⟩ exShocks[0]!.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let arachTrigId := g3.stack.back!.objectId
  -- Copy Arachnomania's trigger with Phenomena Recorder so TWO instances sit on the stack!
  let recPerm := namedPermanent g3 "Phenomena Recorder"
  let g4 := passUntilPendingOm12 (mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate recPerm.id 0))
    ⟨0⟩ (.target (.card arachTrigId))) ⟨0⟩ .pay) 20
  -- Accept the first Arachnomania trigger (creates 1 copy of Shock, declining retarget keeps P1);
  -- then settle the rest of the stack (2nd Arachnomania trigger has NO effect!).
  let g5 := passUntilPendingOm12 (mustApply g4 ⟨0⟩ .accept) 10
  let g6 := if g5.pending != .none then passUntilPendingOm12 (mustApply g5 ⟨0⟩ .decline) 20 else g5
  let g7 := if g6.pending != .none then Idle.settle (mustApply g6 ⟨0⟩ .accept) 40 else Idle.settle g6 40
  -- Total damage from 1st Shock + 1 copy = 4 (second stacked trigger had NO effect!) -> P1 at 16 life
  let afterFirst := (g7.player ⟨1⟩).life == 16
  -- Cast 2nd Shock from exile this same turn -> Arachnomania does NOT trigger again -> P1 at 14 life!
  let g8 := Idle.settle (mustApply (proposeTargeted g7 ⟨0⟩ exShocks[1]!.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  afterFirst && (g8.player ⟨1⟩).life == 14

/-! ## 5088 — `Kraza, the Swarm as One` -/

#guard
  -- 5088: With Kraza on board, Counterspell can still target Grizzly Bears on stack, and
  -- Test Stifle can still target Perfected Pastry's activated ability, yet NEITHER is countered!
  let stifleCard : CardDef := fromOracle [
    "Test Stifle", "{U}", "Instant", "Counter target activated or triggered ability."
  ]
  let g0 := addPermanent om1Main2 krazaTheSwarmAsOne ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 grizzlyBears ⟨0⟩) ⟨0⟩ .green 2
  let g0 := withMana (addToHand g0 counterspell ⟨1⟩) ⟨1⟩ .blue 2
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay
  let spellId := g1.stack.back!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let cs := handCardNamed g2 ⟨1⟩ "Counterspell"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast cs.id))
    ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  let g4 := addToLibraryTop (addPermanent g3 perfectedPastry ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g4 := withMana (withMana (addToHand g4 stifleCard ⟨1⟩) ⟨1⟩ .blue 1) ⟨0⟩ .white 2
  let pastry := namedPermanent g4 "Perfected Pastry"
  let gainIdx := abIdx g4 pastry "gain 3 life"
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.activate pastry.id gainIdx)) ⟨0⟩ .pay
  let abStackId := g5.stack.back!.objectId
  let g6 := mustApply g5 ⟨0⟩ .pass
  let stf := handCardNamed g6 ⟨1⟩ "Test Stifle"
  let g7 := Idle.settle (mustApply (mustApply (mustApply g6 ⟨1⟩ (.cast stf.id))
    ⟨1⟩ (.target (.card abStackId))) ⟨1⟩ .pay) 40
  onBattlefield g3 "Grizzly Bears" && (g7.player ⟨0⟩).life == 23

/-! ## 5068 — `Lavabrink Repels the Magmaloth` -/

#guard
  -- 5068: In a 3-player game, Player 0 resolves Lavabrink Repels the Magmaloth Chapter I.
  -- Hill Giant enters under Player 1's control AFTER Chapter I resolved -> on Player 1's turn,
  -- Hill Giant is STILL forced to attack Player 2 (declining or attacking Player 0 is rejected)!
  let gStart : Game := match Start.start testThreeConfig with | .ok g => g | .error _ => started
  let g0 := skipTo gStart .precombatMain 60
  let g0 := emptyHand (emptyHand (emptyHand g0 ⟨0⟩) ⟨1⟩) ⟨2⟩
  let g0 := withMana (addToHand g0 lavabrinkRepelsTheMagmaloth ⟨0⟩) ⟨0⟩ .red 5
  let saga := handCardNamed g0 ⟨0⟩ "Lavabrink Repels the Magmaloth"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast saga.id)) ⟨0⟩ .pay) 60
  -- Add Hill Giant AFTER Chapter I resolved (5068)
  let g1 := addPermanent g1 hillGiant ⟨1⟩ ⟨1⟩
  let g2 := skipToPending g1 .declareAttackers 80
  let g3 :=
    if g2.activePlayer == ⟨1⟩ then g2
    else skipToPending (mustApply g2 g2.activePlayer (.declareAttackers #[])) .declareAttackers 120
  let giant := namedPermanent g3 "Hill Giant"
  let rejectNone := isErrOm12 (g3.apply ⟨1⟩ (.declareAttackers #[]))
  let rejectP0 := isErrOm12 (g3.apply ⟨1⟩ (.declareAttackers #[giant.id] (some ⟨0⟩)))
  let okP2 := !isErrOm12 (g3.apply ⟨1⟩ (.declareAttackers #[giant.id] (some ⟨2⟩)))
  g3.activePlayer == ⟨1⟩ && rejectNone && rejectP0 && okP2

end Mtg.Engine.Om1RulingTests.Part2

-- Merged from Om1OracleTests3.lean
/-
# Engine behavior for Through the Omenpaths (OM1) judge rulings (part 3)

Live `Game` checks for the remaining 22 of the 43 new official Gatherer OM1
Oracle rulings:
- **`Phenomena Recorder` & `Qoneus, Horizon Splicer`** (`5059`, `5062`, `5075`):
  copying Qoneus's ETB trigger on the stack without granting an ability to
  Qoneus (`5075`) links all 4 exiled cards so they all return when Qoneus dies
  (`5062`), while a token Qoneus cannot move from graveyard so exiled cards stay
  exiled (`5059`).
- **`Nia, Skysail Storyteller` // `Nia, Fabled Skyclimber`** (`5070`, `5085`):
  transforming Nia keeps her exiled card playable (`5085`), and casting a
  non-card copy of an exiled card (via `Panoptic Mirror`) triggers `Nia, Fabled
  Skyclimber` (`5070`).
- **`Kavaero, Mind-Bitten`** (`5086`): enters as a copy of a graveyard creature
  card (named `Kavaero, Mind-Bitten`, 4/4 Spider Human Hero), runs the copied
  card's enters-with and ETB abilities, and exiles the copied card.
- **`The Watcher on the Road`** (`5061`): if `The Watcher on the Road` leaves
  before its ETB trigger resolves, created Illusion Villain tokens stay
  permanently.
- **`The Infernus`** (`5060`): leaving before its ETB resolves causes the LTB
  land-sacrifice trigger to resolve first, followed by the ETB Mountain search.
- **`Belion, the Parched`** (`5081`): end-step land animation ends as your turn
  begins (no opportunity to tap Belion for `{U}` once your turn starts).
- **`The Scouring Stormsoul`** (`5077`, `5078`): CDA P/T works in all zones
  (`5077`), and its blocking restriction applies only when blockers are declared
  (shrinking a 4-power blocker afterward does not un-block it, `5078`).
- **`Merata, Neuron Hacker`** (`5083`, `5092`): artifact spell is cast as the
  ability resolves (`5083`, cannot wait until later) and is optional (`5092`).
- **`Rizna, the Spider-Crowned`** (`5076`): triggers when two other Spiders
  attack without Rizna attacking.
- **`King of the Coldblood Curse`** (`5080`): Lizard transformation persists
  past end of turn.
- **`Nu and Sumi, Career Criminals`** (`5071`): counts prior discards from
  earlier this turn (even before Nu and Sumi entered) plus its own discard.
- **`Rhilex the Accursed`** (`5065`): triggers for other nontoken creatures
  dying simultaneously with Rhilex.
- **`Perfected Pastry`** (`5089`): first ability can be activated with no target
  and still draws a card.
- **`Fire-Brained Scheme`** (`5064`): second mode supports choosing either one
  or two targets at cast time.
- **`Lazlo, Enthusiastic Accuser`** (`5084`): suspecting a new creature leaves
  previously suspected creatures suspected.
- **`Aggressive Symbiosis`** (`5093`): casting from graveyard obeys normal Aura
  sorcery timing rules.
- **`Reality Fulcrum`** (`5069`): exile-restricted mana works for spells cast
  from exile via other cards (not only `Reality Fulcrum`).
-/

namespace Mtg.Engine.Om1RulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def om1Main3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrOm13 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingOm13 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingOm13 (mustApply g g.priority .pass) n

private def readyCreaturesOm13 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def pickReplOm13 (g : Game) (p : PlayerId) (pred : ReplacementId → Bool) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? pred with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def discardCardOm13 (g : Game) (p : PlayerId) (id : ObjectId) : Game :=
  (g.move id (.graveyard p) none (verb := some .discard) (actor := some p)).1

private def advanceToOwnMainOm13 (g : Game) (p : PlayerId) (turns : Nat) : Game :=
  let rec go : Nat → Nat → Game → Game
    | 0, _, cur => cur
    | _, 0, cur => cur
    | fuel + 1, rem, cur =>
      let cur1 := skipTo (passBoth cur) .precombatMain 200
      if cur1.activePlayer == p then go fuel (rem - 1) cur1
      else go fuel rem cur1
  go (turns * 4 + 4) turns g

/-! ## 5059, 5062, 5075 — `Phenomena Recorder` & `Qoneus, Horizon Splicer` -/

#guard
  -- 5062 & 5075: Phenomena Recorder copies Qoneus's ETB trigger on the stack (creating a second
  -- stack instance without adding an ability to Qoneus), retargeted to exile 4 cards total; when
  -- Qoneus dies, ALL 4 exiled cards return to their owners' hands!
  let permA : CardDef := fromOracle ["Test Relic A", "{1}", "Artifact"]
  let permB : CardDef := fromOracle ["Test Relic B", "{1}", "Artifact"]
  let gyA : CardDef := fromOracle ["Grave Relic A", "{1}", "Artifact"]
  let gyB : CardDef := fromOracle ["Grave Relic B", "{1}", "Artifact"]
  let g0 := addPermanent (addPermanent om1Main3 permA ⟨1⟩ ⟨1⟩) permB ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard (addToGraveyard g0 gyA ⟨1⟩) gyB ⟨1⟩
  let g0 := withMana (addToHand g0 phenomenaRecorder ⟨0⟩) ⟨0⟩ .white 1
  let recHand := handCardNamed g0 ⟨0⟩ "Phenomena Recorder"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast recHand.id)) ⟨0⟩ .pay) 40
  let has3Film := (namedPermanent g1 "Phenomena Recorder").status.counterCount .film == 3
  let g1 := everyColor (addToHand g1 qoneusHorizonSplicer ⟨0⟩) ⟨0⟩ 6
  let qCard := handCardNamed g1 ⟨0⟩ "Qoneus, Horizon Splicer"
  let g2 := passUntilPendingOm13 (mustApply (mustApply g1 ⟨0⟩ (.cast qCard.id)) ⟨0⟩ .pay) 10
  let pAId := (namedPermanent g2 "Test Relic A").id
  let pBId := (namedPermanent g2 "Test Relic B").id
  let gAId := (namedGraveyardCard g2 ⟨1⟩ "Grave Relic A").id
  let gBId := (namedGraveyardCard g2 ⟨1⟩ "Grave Relic B").id
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.permanent pAId))) ⟨0⟩ (.target (.card gAId))
  let origTrigId := g3.stack.back!.objectId
  let qAbilitiesBefore := (g3.triggeredAbilities (namedPermanent g3 "Qoneus, Horizon Splicer")).size
  let recPerm := namedPermanent g3 "Phenomena Recorder"
  let g4 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate recPerm.id 0))
    ⟨0⟩ (.target (.card origTrigId))) ⟨0⟩ .pay
  let g5 := passUntilPendingOm13 g4 10
  let g6 := mustApply g5 ⟨0⟩ (.choosePermanents #[pBId, gBId])
  -- 5075: Two instances on stack, and Qoneus did NOT gain any new ability!
  let twoOnStackNoGrant := g6.stack.size == 2 &&
    (g6.triggeredAbilities (namedPermanent g6 "Qoneus, Horizon Splicer")).size == qAbilitiesBefore
  let g7 := Idle.settle g6 60
  let all4Exiled := inExile g7 "Test Relic A" && inExile g7 "Test Relic B" &&
    inExile g7 "Grave Relic A" && inExile g7 "Grave Relic B"
  let g8 := Idle.settle (g7.destroyPermanent (namedPermanent g7 "Qoneus, Horizon Splicer")) 60
  let all4Returned := inHand g8 ⟨1⟩ "Test Relic A" && inHand g8 ⟨1⟩ "Test Relic B" &&
    inHand g8 ⟨1⟩ "Grave Relic A" && inHand g8 ⟨1⟩ "Grave Relic B"
  has3Film && twoOnStackNoGrant && all4Exiled && all4Returned

#guard
  -- 5059: Token Qoneus dies and ceases to exist -> cannot move to bottom of library -> exiled
  -- cards remain in exile!
  let tokenQ : CardDef := { qoneusHorizonSplicer with isToken := true }
  let g0 := addToGraveyard (addPermanent om1Main3 grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩
  let (g0, tok) := g0.allocObject tokenQ ⟨0⟩ .battlefield (some ⟨0⟩)
  let bearsId := (namedPermanent g0 "Grizzly Bears").id
  let giantId := (namedGraveyardCard g0 ⟨1⟩ "Hill Giant").id
  let g1 := (g0.putTriggeredAbilityOnStack ⟨0⟩ tok tok.printed.triggeredAbilities[0]! "Qoneus ETB").promptTriggerTargetsIfNeeded
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent bearsId))) ⟨0⟩ (.target (.card giantId))) 40
  let bothExiled := inExile g2 "Grizzly Bears" && inExile g2 "Hill Giant"
  let g3 := Idle.settle (g2.destroyPermanent (namedPermanent g2 "Qoneus, Horizon Splicer")) 60
  bothExiled && inExile g3 "Grizzly Bears" && inExile g3 "Hill Giant"

/-! ## 5070, 5085 — `Nia, Skysail Storyteller` // `Nia, Fabled Skyclimber` -/

#guard
  -- 5085: Nia enters and exiles top Mountain -> transforms into Nia, Fabled Skyclimber ->
  -- exiled Mountain stays playable, and playing it puts a +1/+1 counter on Nia!
  let g0 := addToLibraryTop om1Main3 mountain ⟨0⟩
  let g0 := everyColor (addToHand g0 niaSkysailStoryteller ⟨0⟩) ⟨0⟩ 6
  let niaCard := handCardNamed g0 ⟨0⟩ "Nia, Skysail Storyteller"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast niaCard.id)) ⟨0⟩ .pay) 40
  let niaPerm := namedPermanent g1 "Nia, Skysail Storyteller"
  let tfIdx := abIdx g1 niaPerm "Transform"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate niaPerm.id tfIdx)) ⟨0⟩ .pay) 40
  let exiledMtn := (g2.objects.find? fun o => o.zone == .exile && o.name == "Mountain").get!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.playLand exiledMtn.id)) 40
  onBattlefield g3 "Mountain" && (namedPermanent g3 "Nia, Fabled Skyclimber").status.plusOnePlusOne == 1

#guard
  -- 5070: Panoptic Mirror copies an imprinted Lightning Bolt in exile and casts the copy
  -- (not represented by a card!) -> Nia, Fabled Skyclimber triggers and gets a +1/+1 counter!
  let g0 := addPermanent (addPermanent (addToHand (withMana om1Main3 ⟨0⟩ .red 2) lightningBolt ⟨0⟩)
    panopticMirror ⟨0⟩ ⟨0⟩) niaFabledSkyclimber ⟨0⟩ ⟨0⟩
  let pm := namedPermanent g0 "Panoptic Mirror"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate pm.id 0))
    ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 20
  let gUp := passBoth (skipTo (skipTo (skipTo g2 .upkeep 60) .precombatMain 60) .upkeep 60)
  let gCopy := mustApply gUp ⟨0⟩ .accept
  let gCast := mustApply gCopy ⟨0⟩ .accept
  let gDone := Idle.settle (mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))) 40
  (gDone.player ⟨1⟩).life == 17 &&
    (namedPermanent gDone "Nia, Fabled Skyclimber").status.plusOnePlusOne == 1

/-! ## 5086 — `Kavaero, Mind-Bitten` -/

#guard
  -- 5086: Kavaero copies a graveyard creature with an enters-with counter ability AND an ETB
  -- trigger -> enters named Kavaero, Mind-Bitten, 4/4 Spider Human Hero + copied types, gets
  -- the copied +1/+1 counter (becoming 5/5), triggers ETB life gain, and exiles the card!
  let lifeBeast : CardDef := fromOracle [
    "Vitality Beast", "{2}{G}", "Creature — Beast", "2/2",
    "This creature enters with a +1/+1 counter on it.",
    "When this creature enters, you gain 3 life."
  ]
  let g0 := addToGraveyard om1Main3 lifeBeast ⟨1⟩
  let g0 := everyColor (addToHand g0 kavaeroMindBitten ⟨0⟩) ⟨0⟩ 4
  let kav := handCardNamed g0 ⟨0⟩ "Kavaero, Mind-Bitten"
  let g1 := passUntilPendingOm13 (mustApply (mustApply g0 ⟨0⟩ (.cast kav.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (pickReplOm13 g1 ⟨0⟩ (fun rid => rid.kind == .entersAsCopy)) 60
  let perm := namedPermanent g2 "Kavaero, Mind-Bitten"
  perm.status.plusOnePlusOne == 1 &&
    g2.power perm == 5 && g2.toughness perm == 5 &&
    g2.hasSubtype perm .spider && g2.hasSubtype perm .beast &&
    (g2.player ⟨0⟩).life == 23 &&
    inExile g2 "Vitality Beast"

/-! ## 5061 — `The Watcher on the Road` -/

#guard
  -- 5061: Normal leave exiles created tokens; leaving BEFORE ETB resolves creates tokens that
  -- stay on the battlefield permanently!
  let g0 := everyColor (addToHand om1Main3 theWatcherOnTheRoad ⟨0⟩) ⟨0⟩ 4
  let w0 := handCardNamed g0 ⟨0⟩ "The Watcher on the Road"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast w0.id)) ⟨0⟩ .pay) 40
  let hasTok := (g1.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g1.hasSubtype o .illusion)
  let g2 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "The Watcher on the Road")) 40
  let tokExiled := !(g2.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g2.hasSubtype o .illusion)
  -- 5061 early-leave case (with another nontoken Villain on board so 1 token is created):
  let gA := addPermanent (everyColor (addToHand om1Main3 theWatcherOnTheRoad ⟨0⟩) ⟨0⟩ 4)
    bayoIrritableInstructor ⟨0⟩ ⟨0⟩
  let wA := handCardNamed gA ⟨0⟩ "The Watcher on the Road"
  let gB := passBoth (mustApply (mustApply gA ⟨0⟩ (.cast wA.id)) ⟨0⟩ .pay)
  let gC := Idle.settle (gB.destroyPermanent (namedPermanent gB "The Watcher on the Road")) 60
  let stayedTok := (gC.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && gC.hasSubtype o .illusion)
  hasTok && tokExiled && stayedTok

/-! ## 5060 — `The Infernus` -/

#guard
  -- 5060: Player 0 controls 1 Plains and has 1 Mountain in library. Cast The Infernus (0/0 ->
  -- dies to 0-toughness SBA before ETB resolves, stacking LTB sacrifice-a-land ABOVE ETB search!):
  -- LTB resolves first sacrificing Plains, THEN ETB resolves putting Mountain onto battlefield!
  let g0 := addPermanent (addToLibraryTop om1Main3 mountain ⟨0⟩) plains ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 theInfernus ⟨0⟩) ⟨0⟩ .red 3
  let inf := handCardNamed g0 ⟨0⟩ "The Infernus"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast inf.id)) ⟨0⟩ .pay)
  -- Infernus died to 0-toughness SBA immediately after entering -> LTB trigger is on top of ETB!
  let g2 := Idle.settle g1 60
  !onBattlefield g2 "The Infernus" && !onBattlefield g2 "Plains" && onBattlefield g2 "Mountain"

/-! ## 5081 — `Belion, the Parched` -/

#guard
  -- 5081: At end step Belion becomes a noncreature land tapping for {U} on opponent's turn;
  -- as soon as your next turn begins (upkeep!), the land effect has already ended and Belion
  -- cannot be tapped for {U}!
  let g0 := addPermanent om1Main3 belionTheParched ⟨0⟩ ⟨0⟩
  let g1 := skipTo (skipTo g0 .end 60) .precombatMain 80
  let belOpp := namedPermanent g1 "Belion, the Parched"
  let isLandOpp := g1.isLand belOpp && !g1.isCreature belOpp
  let g1p := mustApply g1 ⟨1⟩ .pass
  let g2 := mustApply g1p ⟨0⟩ (.tapForMana belOpp.id (.colored .blue))
  let tappedOpp := (g2.player ⟨0⟩).manaPool.blue == 1
  -- Advance to start of player 0's next turn (upkeep)
  let gUp0 := skipTo (passBoth g1) .upkeep 200
  let gUp := if gUp0.activePlayer == ⟨0⟩ then gUp0 else skipTo (passBoth gUp0) .upkeep 200
  let belMine := namedPermanent gUp "Belion, the Parched"
  let cantTapAtUpkeep := isErrOm13 (gUp.apply ⟨0⟩ (.tapForMana belMine.id (.colored .blue)))
  isLandOpp && tappedOpp && gUp.isCreature belMine && !gUp.isLand belMine && cantTapAtUpkeep

/-! ## 5077, 5078 — `The Scouring Stormsoul` -/

#guard
  -- 5077: With 3 Forests on battlefield, The Scouring Stormsoul is 3/3 in hand, graveyard, and library!
  let g0 := addForests (addToLibraryTop (addToGraveyard (addToHand om1Main3
    theScouringStormsoul ⟨0⟩) theScouringStormsoul ⟨0⟩) theScouringStormsoul ⟨0⟩) ⟨0⟩ 3
  let hObj := handCardNamed g0 ⟨0⟩ "The Scouring Stormsoul"
  let gyObj := namedGraveyardCard g0 ⟨0⟩ "The Scouring Stormsoul"
  let libObj := g0.object! (g0.player ⟨0⟩).library.back!
  g0.power hObj == 3 && g0.toughness hObj == 3 &&
    g0.power gyObj == 3 && g0.toughness gyObj == 3 &&
    g0.power libObj == 3 && g0.toughness libObj == 3

#guard
  -- 5078: Blocked by 4/4 Rumbling Baloth (legal, power 4 > 2); then shrink Baloth with -3/-0
  -- after blockers are declared -> Baloth REMAINS blocking (player 1 takes 0 combat damage)!
  let shrinkSpell : CardDef := fromOracle [
    "Chilling Gust", "{U}", "Instant", "Target creature gets -3/-0 until end of turn."
  ]
  let g0 := readyCreaturesOm13 (addPermanent (addPermanent (addForests om1Main3 ⟨0⟩ 3)
    theScouringStormsoul ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩)
  let g0 := addToHand g0 shrinkSpell ⟨0⟩
  let ss := namedPermanent g0 "The Scouring Stormsoul"
  let baloth := namedPermanent g0 "Rumbling Baloth"
  let g1 := skipToPending (mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[ss.id] (some ⟨1⟩))) .declareBlockers 40
  let g2 := withMana (mustApply g1 ⟨1⟩ (.declareBlockers #[(baloth.id, ss.id)])) ⟨0⟩ .blue 1
  -- Shrink Rumbling Baloth to 1/4 after blockers are declared
  let gust := handCardNamed g2 ⟨0⟩ "Chilling Gust"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ gust.id (.permanent baloth.id)) ⟨0⟩ .pay) 40
  let shrunkOk := g3.power (namedPermanent g3 "Rumbling Baloth") == 1
  let g4 := skipTo g3 .postcombatMain 60
  shrunkOk && (g4.player ⟨1⟩).life == 20

/-! ## 5083, 5092 — `Merata, Neuron Hacker` -/

#guard
  -- 5083 & 5092: Give Merata 1 ingenuity counter (via draw), activate {T} with Perfected Pastry
  -- (MV 1) in hand:
  -- 1) 5092: Can decline casting during resolution -> Perfected Pastry stays in hand.
  -- 2) 5083: After declining, cannot cast Perfected Pastry for free later in the turn (0 mana ->
  --    reverses back to hand); accepting DURING resolution casts it for free onto battlefield!
  let g0 := addToLibraryTop (addPermanent om1Main3 merataNeuronHacker ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g1 := advanceToOwnMainOm13 g0 ⟨0⟩ 1
  let g1 := addToHand g1 perfectedPastry ⟨0⟩
  let mer := namedPermanent g1 "Merata, Neuron Hacker"
  let has1Ing := mer.status.counterCount .ingenuity == 1
  -- Branch A (5092 + 5083): decline during resolution, then verify cannot cast for free later
  let gA1 := passUntilPendingOm13 (mustApply g1 ⟨0⟩ (.activate mer.id 0)) 10
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ .decline) 20
  let declinedStayed := inHand gA2 ⟨0⟩ "Perfected Pastry" && !onBattlefield gA2 "Perfected Pastry"
  let pHand := handCardNamed gA2 ⟨0⟩ "Perfected Pastry"
  let gA3 := mustApply (mustApply gA2 ⟨0⟩ (.cast pHand.id)) ⟨0⟩ .pay
  let cantCastLaterFree := inHand gA3 ⟨0⟩ "Perfected Pastry" && !onBattlefield gA3 "Perfected Pastry"
  -- Branch B (5083): cast during resolution -> casts for free onto battlefield!
  let gB1 := passUntilPendingOm13 (mustApply g1 ⟨0⟩ (.activate mer.id 0)) 10
  let pHandB := handCardNamed gB1 ⟨0⟩ "Perfected Pastry"
  let gB2 := Idle.settle (mustApply gB1 ⟨0⟩ (.cast pHandB.id)) 40
  has1Ing && declinedStayed && cantCastLaterFree && onBattlefield gB2 "Perfected Pastry"

/-! ## 5076 — `Rizna, the Spider-Crowned` -/

#guard
  -- 5076: Attack with two OTHER Spiders (Darval + Kraza) while Rizna stays back -> Rizna triggers!
  let g0 := readyCreaturesOm13 (addPermanent (addPermanent (addPermanent om1Main3
    riznaTheSpiderCrowned ⟨0⟩ ⟨0⟩) darvalWhoseWebProtects ⟨0⟩ ⟨0⟩) krazaTheSwarmAsOne ⟨0⟩ ⟨0⟩)
  let s1 := namedPermanent g0 "Darval, Whose Web Protects"
  let s2 := namedPermanent g0 "Kraza, the Swarm as One"
  let g1 := skipTo (mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[s1.id, s2.id] (some ⟨1⟩))) .postcombatMain 60
  (namedPermanent g1 "Rizna, the Spider-Crowned").status.plusOnePlusOne == 1

/-! ## 5080 — `King of the Coldblood Curse` -/

#guard
  -- 5080: King of the Coldblood Curse turns Kraza into a 4/4 green Lizard with no abilities,
  -- persisting into the next turn!
  let g0 := addPermanent om1Main3 krazaTheSwarmAsOne ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 kingOfTheColdbloodCurse ⟨0⟩) ⟨0⟩ .green 4
  let king := handCardNamed g0 ⟨0⟩ "King of the Coldblood Curse"
  let krId := (namedPermanent g0 "Kraza, the Swarm as One").id
  let g1 := passUntilPendingOm13 (mustApply (mustApply g0 ⟨0⟩ (.cast king.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent krId))) 40
  let g3 := advanceToOwnMainOm13 g2 ⟨0⟩ 1
  let krAfter := namedPermanent g3 "Kraza, the Swarm as One"
  g3.power krAfter == 4 && g3.toughness krAfter == 4 &&
    g3.hasSubtype krAfter .lizard && (g3.staticAbilities krAfter).isEmpty

/-! ## 5071 — `Nu and Sumi, Career Criminals` -/

#guard
  -- 5071: Discard 1 card BEFORE Nu and Sumi enters, then put Nu and Sumi on board and attack
  -- (discarding a 2nd card to its trigger) -> draws 2 cards total (counting both discards)!
  let g0 := addToLibraryTop (addToLibraryTop (addToHand om1Main3 mountain ⟨0⟩) plains ⟨0⟩) forest ⟨0⟩
  let g1 := discardCardOm13 g0 ⟨0⟩ (handCardNamed g0 ⟨0⟩ "Mountain").id
  let g2 := readyCreaturesOm13 (addToHand (addPermanent g1 nuAndSumiCareerCriminals ⟨0⟩ ⟨0⟩) island ⟨0⟩)
  let ns := namedPermanent g2 "Nu and Sumi, Career Criminals"
  let g3 := mustApply (skipToPending g2 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[ns.id] (some ⟨1⟩))
  let g4 := Idle.settle g3 40
  -- Hand had 1 card (Island), discarded it to Nu and Sumi (now 2 discards this turn), then drew 2!
  (g4.player ⟨0⟩).hand.size == 2 && !inHand g4 ⟨0⟩ "Island"

/-! ## 5065 — `Rhilex the Accursed` -/

#guard
  -- 5065: Rhilex the Accursed and Grizzly Bears die simultaneously -> Rhilex triggers once
  -- (draw 1, lose 1 life)!
  let wrath : CardDef := fromOracle ["Test Wrath", "{2}{W}{W}", "Sorcery", "Destroy all creatures."]
  let g0 := addToLibraryTop (addPermanent (addPermanent om1Main3 rhilexTheAccursed ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g0 := withMana (addToHand g0 wrath ⟨0⟩) ⟨0⟩ .white 4
  let w := handCardNamed g0 ⟨0⟩ "Test Wrath"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast w.id)) ⟨0⟩ .pay) 60
  (g1.player ⟨0⟩).hand.size == 1 && (g1.player ⟨0⟩).life == 19

/-! ## 5089 — `Perfected Pastry` -/

#guard
  -- 5089: Activate Perfected Pastry's first ability with 0 targets -> resolves and draws 1 card!
  let g0 := addToLibraryTop (addPermanent om1Main3 perfectedPastry ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g0 := withMana g0 ⟨0⟩ .white 1
  let pp := namedPermanent g0 "Perfected Pastry"
  let ab0 := abIdx g0 pp "Put a +1/+1 counter"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate pp.id ab0))
    ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).hand.size == 1

/-! ## 5064 — `Fire-Brained Scheme` -/

#guard
  -- 5064: Choose second mode of Fire-Brained Scheme with TWO targets -> both get +1/+0 and first
  -- strike; or with ONE target -> only that target gets +1/+0 and first strike!
  let g0 := addPermanent (addPermanent om1Main3 grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 fireBrainedScheme ⟨0⟩) ⟨0⟩ .red 1
  let fbs := handCardNamed g0 ⟨0⟩ "Fire-Brained Scheme"
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast fbs.id)) ⟨0⟩ (.chooseMode 1)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.targets #[.permanent bearId, .permanent giantId]))
    ⟨0⟩ .pay) 40
  let b := namedPermanent g2 "Grizzly Bears"
  let hg := namedPermanent g2 "Hill Giant"
  let twoTargetsOk := g2.power b == 3 && g2.hasKeyword b (· == Keyword.firstStrike) &&
    g2.power hg == 4 && g2.hasKeyword hg (· == Keyword.firstStrike)
  let gOne := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.targets #[.permanent bearId])) ⟨0⟩ .pay) 40
  let b1 := namedPermanent gOne "Grizzly Bears"
  let hg1 := namedPermanent gOne "Hill Giant"
  let oneTargetOk := gOne.power b1 == 3 && gOne.hasKeyword b1 (· == Keyword.firstStrike) &&
    gOne.power hg1 == 3 && !gOne.hasKeyword hg1 (· == Keyword.firstStrike)
  twoTargetsOk && oneTargetOk

/-! ## 5084 — `Lazlo, Enthusiastic Accuser` -/

#guard
  -- 5084: Suspect Grizzly Bears with Lazlo, then suspect Hill Giant via a second Lazlo ETB ->
  -- BOTH Grizzly Bears and Hill Giant remain suspected simultaneously!
  let g0 := addPermanent (addPermanent om1Main3 grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 lazloEnthusiasticAccuser ⟨0⟩) ⟨0⟩ .red 3
  let laz := handCardNamed g0 ⟨0⟩ "Lazlo, Enthusiastic Accuser"
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let g1 := passUntilPendingOm13 (mustApply (mustApply g0 ⟨0⟩ (.cast laz.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bearId))) 40
  -- Fire Lazlo's ETB trigger a second time targeting Hill Giant
  let lazPerm := namedPermanent g2 "Lazlo, Enthusiastic Accuser"
  let g3 := (g2.putTriggeredAbilityOnStack ⟨0⟩ lazPerm lazPerm.printed.triggeredAbilities[0]! "Lazlo ETB 2").promptTriggerTargetsIfNeeded
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.permanent giantId))) 40
  (g4.object! bearId).status.suspected && (g4.object! giantId).status.suspected

/-! ## 5093 — `Aggressive Symbiosis` -/

#guard
  -- 5093: Casting Aggressive Symbiosis from graveyard obeys sorcery timing: rejected while a spell
  -- is on the stack, accepted during your main phase with empty stack (discarding a card as cost)!
  let g0 := addPermanent (addToGraveyard om1Main3 aggressiveSymbiosis ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withMana (withMana (addToHand (addToHand g0 shock ⟨0⟩) plains ⟨0⟩) ⟨0⟩ .black 2) ⟨0⟩ .red 1
  let symGy := namedGraveyardCard g0 ⟨0⟩ "Aggressive Symbiosis"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gStack := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let blockedOnStack := isErrOm13 (gStack.apply ⟨0⟩ (.cast symGy.id))
  -- Empty stack in main phase: cast Aggressive Symbiosis from graveyard targeting Grizzly Bears
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let plId := (handCardNamed g0 ⟨0⟩ "Plains").id
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast symGy.id))
    ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[plId])
  let g2 := Idle.settle g1 40
  let bearAfter := namedPermanent g2 "Grizzly Bears"
  blockedOnStack && onBattlefield g2 "Aggressive Symbiosis" &&
    g2.power bearAfter == 3 && g2.hasSubtype bearAfter .symbiote

/-! ## 5069 — `Reality Fulcrum` -/

#guard
  -- 5069: Exile-only mana from Reality Fulcrum cannot pay for Grizzly Bears from hand, and CAN
  -- pay for Grizzly Bears exiled by a different card (Nia, Skysail Storyteller)!
  let g0 := addPermanent (addToLibraryTop om1Main3 grizzlyBears ⟨0⟩) realityFulcrum ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 niaSkysailStoryteller ⟨0⟩) ⟨0⟩ .red 2
  let nia := handCardNamed g0 ⟨0⟩ "Nia, Skysail Storyteller"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast nia.id)) ⟨0⟩ .pay) 40
  let rf := namedPermanent g1 "Reality Fulcrum"
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility rf.id 0 #[.colored .green, .colored .green])
  let g2h := addToHand g2 grizzlyBears ⟨0⟩
  let handBears := handCardNamed g2h ⟨0⟩ "Grizzly Bears"
  let gHandFail := mustApply (mustApply g2h ⟨0⟩ (.cast handBears.id)) ⟨0⟩ .pay
  let handBlocked := inHand gHandFail ⟨0⟩ "Grizzly Bears"
  let exBears := (g2.objects.find? fun o => o.zone == .exile && o.name == "Grizzly Bears").get!
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast exBears.id)) ⟨0⟩ .pay) 40
  handBlocked && onBattlefield g3 "Grizzly Bears"


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (5056, "Enweb represents an alternative cost"),
  (5079, "tap a creature with a mana ability to pay part of the spell's enweb cost"),
  (5094, "You must follow all normal timing rules when casting a spell with enweb"),
  (5052, "\"Harnessed\" is a designation that the permanent has once an ability instructs you to harness it"),
  (5055, "Being harnessed isn't copiable"),
  (5087, "Until it is harnessed, The Terminus of Return doesn't have the ability listed after the word \"origin\""),
  (5057, "Fleem's cost-reduction ability doesn't itself allow you to cast any spells from your graveyard"),
  (5058, "Fleem's cost-reduction ability reduces only the generic mana component"),
  (5091, "You can play Exclusive Nightclub using its mayhem ability only if you have available land plays"),
  (5054, "Bayo's last ability triggers without requiring a target"),
  (5073, "Once Bayo leaves the battlefield, you have until the end of the current step"),
  (5090, "You can keep unspent red mana indefinitely while Bayo is under your control"),
  (5063, "If multiple effects modify your hand size, apply them in timestamp order"),
  (5082, "The number of cards you ultimately draw may be affected by replacement effects"),
  (5053, "Egrix lets you look at the top card of your library whenever you want"),
  (5072, "Olx lets you look at the top card of your library whenever you want"),
  (5066, "If, while you control Arachnomania, you also control a legendary Spider permanent and a single legendary non-Spider permanent"),
  (5067, "the legend rule applies to only the non-Spider permanents"),
  (5074, "Once you choose to copy a spell with Arachnomania's last ability, that ability won't trigger again"),
  (5088, "While Kraza is on the battlefield, spells and abilities can still be the target"),
  (5068, "Lavabrink Repels the Magmaloth's first chapter ability affects all creatures until your next turn"),
  (5059, "If Qoneus is a token, you can't move him from the graveyard when he dies"),
  (5062, "if Qoneus, Horizon Splicer's enters-the-battlefield ability is copied and four cards are exiled"),
  (5075, "Phenomena Recorder's ability targets an ability that is on the stack and creates another instance"),
  (5070, "Nia, Fabled Skyclimber's triggered ability will trigger even if the spell you cast isn't represented by a card"),
  (5085, "Transforming Nia, Skysail Storyteller doesn't cause her to leave the battlefield"),
  (5086, "Treat Kavaero as though he were the chosen card entering"),
  (5061, "If The Watcher on the Road leaves the battlefield before the tokens are created"),
  (5060, "If The Infernus leaves the battlefield before his enters triggered ability resolves"),
  (5081, "The effect of Belion's last ability ends as your turn begins"),
  (5077, "The Scouring Stormsoul's first ability works in all zones, not only the battlefield"),
  (5078, "The Scouring Stormsoul's second ability applies only at the time blockers are declared"),
  (5083, "The spell is cast as Merata's last ability resolves. You can't wait and cast it later"),
  (5092, "You don't have to cast a spell as that ability resolves"),
  (5076, "Rizna doesn't have to be one of the two or more Spiders you attack with"),
  (5080, "The effect from King of the Coldblood Curse's triggered ability doesn't end at the end of the turn"),
  (5071, "Nu and Sumi's last ability counts the number of cards you have discarded previously this turn"),
  (5065, "If your Rhilex the Accursed dies at the same time as one or more other nontoken creatures"),
  (5089, "You can activate Perfected Pastry's first ability with no target"),
  (5064, "If you choose the second mode, you choose whether Fire-Brained Scheme has one or two targets"),
  (5084, "Suspecting a new creature doesn't cause other creatures to stop being suspected"),
  (5093, "You must follow all normal timing rules when casting Aggressive Symbiosis using its last ability"),
  (5069, "Mana from Reality Fulcrum's last ability may be spent on any spells cast from exile")
] == none

end Mtg.Engine.Om1RulingTests.Part3

/-! ## Consolidated from `OmbOracleTests.lean` -/

-- Merged from OmbOracleTests.lean
/-!
# Omenpaths Bonus Sheet (OMB) Oracle rulings table invariants

Every official Gatherer judge ruling for *Omenpaths Bonus Sheet* (OMB) is
recorded in `uniqueOracleRulings`. All 118 unique Gatherer OMB rulings (across
31 unique ruled OMB cards; the remaining 9 OMB cards have no official Gatherer
rulings) are shared with *Source Material Cards* / *Marvel Universe* (MAR) and
earlier sets, adding no new ruling ids. Full OMB catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks for OMB Oracle rulings live in `Mtg.Engine.OmbOracleTests2`
(alongside shared MAR/earlier-set checks in `Mtg.Engine.MarOracleTests2` and
`Mtg.Engine.MarOracleTests3`), and OMB card smoke checks live in
`Mtg.Engine.Tests.OmenpathsBonusSheet`.
-/

namespace Mtg.Engine.OmbRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 15115
#guard uniqueOmbOracleRulingCount == 118
#guard uniqueOmbOracleRulings.all (fun r => (ombRuling r.id).id == r.id)
#guard uniqueOmbOracleRulings.all (fun r => r.sets.any (· == "omb"))
#guard uniqueOmbOracleRulings.all (fun r => r.sets.any (· == "mar"))
#guard (uniqueOmbOracleRulings.filter (fun r => r.sets.all (· == "omb"))).size == 0

end Mtg.Engine.OmbRulingTests.Part1

-- Merged from OmbOracleTests2.lean
/-
# Engine behavior for Omenpaths Bonus Sheet (OMB) judge rulings (part 2)

Live `Game` checks for official Gatherer OMB Oracle rulings across OMB cards
(complementing shared MAR checks in `Mtg.Engine.MarOracleTests2` and
`Mtg.Engine.MarOracleTests3`):
- **`Alibou, Ancient Witness`** (`2912`, `2913`, `2914`): leaving the
  battlefield removes granted haste (preventing a summoning-sick artifact
  creature from attacking, while leaving an already-attacking artifact creature
  in combat), resolving with 0 tapped artifacts deals 0 damage and skips scry,
  and an illegal target fizzles the trigger without scrying.
- **`Clever Impersonator`** (`2923`, `2924`, `2927`, `2931`, `2932`): choosing
  not to copy enters as a 0/0 and dies to SBA (`2931`), non-targeting copy of
  an opponent's hexproof permanent (`2932`), copied permanent's ETB trigger
  fires (`2923`), tapped status and counters are not copied (`2924`), and `{X}`
  in a copied permanent's mana cost is 0 (`2927`).
- **`Hex`** (`2981`): requires six distinct creature targets to cast; if one
  becomes illegal before resolution, the remaining five are still destroyed.
- **`Leyline Binding`** (`162`, `2984`, `2985`, `2986`, `2988`, `2989`,
  `2990`): Domain counts distinct basic land types (duplicates and nonbasic
  subtypes such as Desert don't count; mana value stays 6), leaving before ETB
  resolves exiles nothing, and exiling a permanent detaches Equipment, removes
  counters, returns nontokens immediately on leaving, and leaves exiled tokens
  gone.
- **`Mindbreak Trap`** (`3011`, `3012`, `3013`, `3014`, `3015`, `3016`):
  alternative `{0}` cost checks whether a single opponent cast three or more
  spells this turn (regardless of resolution), leaves mana value at 4 (`3011`),
  applies cost increasers to the chosen cost (`3012`), exiles uncounterable
  spells from the stack (`3014`), and still allows paying normal `{2}{U}{U}`
  when the condition is met (`3016`).
- **`Parallel Lives`** (`3055`, `3056`): doubled tokens inherit effect
  modifiers (such as tapped and attacking), and two copies quadruple tokens.
- **`Rest in Peace`** (`3074`, `3075`, `3076`): a spell that destroys Rest in
  Peace exiles Rest in Peace and then enters its owner's graveyard (`3074`),
  discard triggers still fire when discarded cards go to exile (`3075`), and
  dies triggers do not fire while Rest in Peace is on the battlefield (`3076`).
- **`Rite of Replication`** (`46`, `62`, `1286`, `3078`, `3079`, `3082`):
  paying kicker `{5}` creates five token copies with unchanged mana value 4,
  triggers copied creatures' ETB abilities, ignores counters and tapped status,
  and treats `{X}` in mana cost as 0.
- **`Silkguard`** (`2606`, `2607`, `2608`): opponent-controlled Auras don't
  modify a creature (`2606`), any counter modifies a creature (`2607`), and
  attached Equipment modifies a creature regardless of controller (`2608`).
- **`Relentless Assault`** (`3071`, `3073`): resolves during a main phase to
  untap combat creatures and grant an extra combat and main phase where attack
  triggers fire again, while resolving outside a main phase adds no extra
  phases.
- **`Wedding Ring`** (`3136`): second and third abilities trigger for an
  opponent controlling any artifact named Wedding Ring, not only the token copy
  created by its ETB trigger.
- **`Path to Exile`** (`971`, `972`), **`Beast Within`** (`1362`),
  **`Heroic Intervention`** (`1527`, `1528`), **`Thrill of Possibility`**
  (`1654`), **`Reprieve`** (`154`), **`Arasta of the Endless Web`** (`995`),
  and **`Feed the Swarm`** (`2385`, `2386`, `2387`): live gameplay checks.
-/

namespace Mtg.Engine.OmbRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ombMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def passUntilPendingOmb (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingOmb (mustApply g g.priority .pass) n

private def isErrOmb {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesOmb (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 2912–2914 — `Alibou, Ancient Witness` -/

#guard
  let artBot : CardDef := fromOracle ["Test Bot", "{2}", "Artifact Creature — Construct", "2/2"]
  let vigBot : CardDef := fromOracle ["Vig Bot", "{2}", "Artifact Creature — Construct", "2/2", "Vigilance"]
  -- 2912a: summoning-sick artifact creature loses haste if Alibou leaves before declare attackers
  let g0 := addPermanent ombMain alibouAncientWitness ⟨0⟩ ⟨0⟩
  let (g0, botObj) := g0.allocObject artBot ⟨0⟩ (.outside ⟨0⟩) none
  let (g0, botId) := g0.putOntoBattlefield botObj.id ⟨0⟩ (summoningSick := true)
  let hasHasteWithAlibou := g0.hasKeyword (g0.object! botId) (· == Keyword.haste)
  let g0 := withBlackMana (withRedMana (addToHand g0 terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let alib := namedPermanent g0 "Alibou, Ancient Witness"
  let term := handCardNamed g0 ⟨0⟩ "Terminate"
  let gNoAlib := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ term.id (.permanent alib.id)) ⟨0⟩ .pay) 40
  let gAtkNoAlib := skipToPending gNoAlib .declareAttackers 40
  let blockedAfterLeaving := !gNoAlib.hasKeyword (gNoAlib.object! botId) (· == Keyword.haste) &&
    isErrOmb (gAtkNoAlib.apply ⟨0⟩ (.declareAttackers #[botId]))
  -- 2912b & 2914: already-attacking artifact creature stays in combat if Alibou leaves;
  -- illegal target on Alibou's trigger fizzles without scrying!
  let gB0 := addPermanent (addPermanent (addPermanent ombMain alibouAncientWitness ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩) mountain ⟨0⟩ ⟨0⟩
  let (gB0, botB) := gB0.allocObject artBot ⟨0⟩ (.outside ⟨0⟩) none
  let (gB0, botBId) := gB0.putOntoBattlefield botB.id ⟨0⟩ (summoningSick := true)
  let gB0 := addToHand (addToHand gB0 terminate ⟨0⟩) terminate ⟨0⟩
  let gB1 := skipToPending gB0 .declareAttackers 40
  let gB2 := mustApply gB1 ⟨0⟩ (.declareAttackers #[botBId])
  let bearB := namedPermanent gB2 "Grizzly Bears"
  let gB3 := withBlackMana (withRedMana (mustApply gB2 ⟨0⟩ (.target (.permanent bearB.id))) ⟨0⟩ 4) ⟨0⟩ 4
  -- Destroy Alibou AND Bear in response: botB stays attacking (2912b), Alibou trigger fizzles with no scry (2914)
  let alibB := namedPermanent gB3 "Alibou, Ancient Witness"
  let term1 := handCardNamed gB3 ⟨0⟩ "Terminate"
  let gB4 := mustApply (proposeTargeted gB3 ⟨0⟩ term1.id (.permanent alibB.id)) ⟨0⟩ .pay
  let gB5 := passBoth gB4 -- resolves first Terminate (destroys Alibou)
  let stillAttacking := (gB5.object! botBId).status.attackingTarget.isSome
  let term2 := handCardNamed gB5 ⟨0⟩ "Terminate"
  let gB6 := mustApply (proposeTargeted gB5 ⟨0⟩ term2.id (.permanent bearB.id)) ⟨0⟩ .pay
  let gB7 := passUntilPendingOmb gB6 40
  let fizzledNoScry := gB7.pending == .none && gB7.stack.isEmpty && !onBattlefield gB7 "Grizzly Bears"
  -- 2913: attacking with a vigilance artifact creature and 0 tapped artifacts -> 0 damage and no scry
  let gV0 := readyCreaturesOmb (addPermanent (addPermanent ombMain alibouAncientWitness ⟨0⟩ ⟨0⟩)
    vigBot ⟨0⟩ ⟨0⟩)
  let vb := namedPermanent gV0 "Vig Bot"
  let gV1 := skipToPending gV0 .declareAttackers 40
  let gV2 := mustApply gV1 ⟨0⟩ (.declareAttackers #[vb.id])
  let gV3 := mustApply gV2 ⟨0⟩ (.target (.player ⟨1⟩))
  let gV4 := passUntilPendingOmb gV3 40
  let zeroTappedNoScry := gV4.pending == .none && (gV4.player ⟨1⟩).life == 20
  hasHasteWithAlibou && blockedAfterLeaving && stillAttacking && fizzledNoScry && zeroTappedNoScry

/-! ## 2923, 2924, 2927, 2931, 2932 — `Clever Impersonator` -/

#guard
  -- 2931: choose not to copy anything -> enters as 0/0 and dies immediately to SBA
  let g0 := addPermanent (withBlueMana (addToHand ombMain cleverImpersonator ⟨0⟩) ⟨0⟩ 4) grizzlyBears ⟨1⟩ ⟨1⟩
  let ci0 := handCardNamed g0 ⟨0⟩ "Clever Impersonator"
  let g1 := passUntilPendingOmb (mustApply (mustApply g0 ⟨0⟩ (.cast ci0.id)) ⟨0⟩ .pay) 40
  let g2 := match g1.pending with
    | .chooseReplacement p _ => Idle.settle (mustApply g1 p .decline) 40
    | _ => g1
  let noCopyDies := !onBattlefield g2 "Clever Impersonator" && inGraveyard g2 ⟨0⟩ "Clever Impersonator"
  -- 2923, 2924, 2927, 2932: copy opponent's tapped, +1/+1-countered, hexproof {X}{G} creature with ETB life gain
  let hexEtbX : CardDef := fromOracle [
    "Hex Hydra", "{X}{G}", "Creature — Hydra", "2/2",
    "Hexproof",
    "When this creature enters, you gain 3 life."
  ]
  let gC0 := addPermanent (withBlueMana (addToHand ombMain cleverImpersonator ⟨0⟩) ⟨0⟩ 4) hexEtbX ⟨1⟩ ⟨1⟩
  let hydra := namedPermanent gC0 "Hex Hydra"
  let gC0 := gC0.addCounters hydra .plusOnePlusOne 3
  let gC0 := { gC0 with objects := gC0.objects.map fun o =>
    if o.id == hydra.id then { o with status := { o.status with tapped := true } } else o }
  let ciC := handCardNamed gC0 ⟨0⟩ "Clever Impersonator"
  let gC1 := passUntilPendingOmb (mustApply (mustApply gC0 ⟨0⟩ (.cast ciC.id)) ⟨0⟩ .pay) 40
  let gC2 := match gC1.pending with
    | .chooseReplacement p _ => Idle.settle (mustApply gC1 p (.choosePermanents #[hydra.id])) 40
    | _ => gC1
  let myHydras := (gC2.permanentsOf ⟨0⟩).filter (·.name == "Hex Hydra")
  let copyOk := match myHydras[0]? with
    | some cp =>
      (gC2.player ⟨0⟩).life == 23 && -- 2923: ETB triggered
      !cp.status.tapped && cp.status.plusOnePlusOne == 0 && -- 2924: not tapped, no counters
      gC2.objectManaValue cp == 1 -- 2927: {X}{G} has X = 0 -> MV 1
    | none => false
  noCopyDies && copyOk

/-! ## 2981 — `Hex` (six distinct targets; partial illegal still resolves) -/

#guard
  -- Fewer than 6 creatures -> cannot cast Hex at all (CR 601.2c / Ruling 2981)
  let g5 := (List.range 5).foldl (fun acc _ => addPermanent acc grizzlyBears ⟨1⟩ ⟨1⟩)
    (withBlackMana (addToHand ombMain hex ⟨0⟩) ⟨0⟩ 6)
  let h5 := handCardNamed g5 ⟨0⟩ "Hex"
  let cantCastWith5 := isErrOmb (g5.apply ⟨0⟩ (.cast h5.id))
  -- 6 distinct creatures: duplicate target rejected; destroy 1 in response -> Hex still destroys the other 5!
  let g6 := (List.range 6).foldl (fun acc _ => addPermanent acc grizzlyBears ⟨1⟩ ⟨1⟩)
    (withBlackMana (withRedMana (addToHand (addToHand ombMain hex ⟨0⟩) terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 8)
  let h6 := handCardNamed g6 ⟨0⟩ "Hex"
  let bears6 := g6.permanentsOf ⟨1⟩
  let g6Cast0 := mustApply g6 ⟨0⟩ (.cast h6.id)
  let dupRejected := isErrOmb (g6Cast0.apply ⟨0⟩ (.targets ((bears6.extract 0 5).push bears6[0]! |>.map (fun o => .permanent o.id))))
  let g6Prop := mustApply g6Cast0 ⟨0⟩ (.targets (bears6.map (fun o => .permanent o.id)))
  let g6Cast := mustApply g6Prop ⟨0⟩ .pay
  let term := handCardNamed g6Cast ⟨0⟩ "Terminate"
  let g6Resp := mustApply (proposeTargeted g6Cast ⟨0⟩ term.id (.permanent bears6[0]!.id)) ⟨0⟩ .pay
  let g6Res := Idle.settle g6Resp 40
  cantCastWith5 && dupRejected && (g6Res.permanentsOf ⟨1⟩).isEmpty

/-! ## 162, 2984–2986, 2988–2990 — `Leyline Binding` -/

#guard
  let desertLand : CardDef := fromOracle ["Test Desert", "Land — Desert", "{T}: Add {C}."]
  let equipCard : CardDef := fromOracle ["Test Blade", "{1}", "Artifact — Equipment", "Equipped creature gets +1/+0.", "Equip {1}"]
  -- 2985, 2988, 2990: two Plains + Island + Desert = 2 distinct basic land types -> costs {3}{W}, MV stays 6
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (addToHand ombMain leylineBinding ⟨0⟩) plains ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) desertLand ⟨0⟩ ⟨0⟩
  let lb0 := handCardNamed g0 ⟨0⟩ "Leyline Binding"
  let domainCostOk := (g0.playManaCost lb0 leylineBinding).manaValue == 4 &&
    leylineBinding.manaCost.manaValue == 6
  -- 2986: Leyline Binding leaves before ETB trigger resolves -> target is NOT exiled
  let gL0 := addPermanent (withWhiteMana (withGreenMana
    (addToHand (addToHand ombMain leylineBinding ⟨0⟩) beastWithin ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let lbL := handCardNamed gL0 ⟨0⟩ "Leyline Binding"
  let gL1 := passUntilPendingOmb (mustApply (mustApply gL0 ⟨0⟩ (.cast lbL.id)) ⟨0⟩ .pay) 40
  let bearL := namedPermanent gL1 "Grizzly Bears"
  let gL2 := mustApply gL1 ⟨0⟩ (.target (.permanent bearL.id))
  let lbPerm := namedPermanent gL2 "Leyline Binding"
  let bw := handCardNamed gL2 ⟨0⟩ "Beast Within"
  let gL3 := Idle.settle (mustApply (proposeTargeted gL2 ⟨0⟩ bw.id (.permanent lbPerm.id)) ⟨0⟩ .pay) 40
  let leftBeforeEtbNotExiled := onBattlefield gL3 "Grizzly Bears" && (exiledCopies gL3 "Grizzly Bears").isEmpty
  -- 2984 & 2989: exiling equipped creature with +1/+1 counter detaches Equipment & clears counter;
  -- removing Leyline Binding returns creature immediately without counters
  let gE0 := addPermanent (addPermanent (withWhiteMana (withGreenMana
    (addToHand (addToHand ombMain leylineBinding ⟨0⟩) beastWithin ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩) equipCard ⟨1⟩ ⟨1⟩
  let bearE := namedPermanent gE0 "Grizzly Bears"
  let eqE := namedPermanent gE0 "Test Blade"
  let gE0 := gE0.addCounters bearE .plusOnePlusOne 2
  let gE0 := { gE0 with objects := gE0.objects.map fun o =>
    if o.id == eqE.id then { o with attachedTo := some bearE.id } else o }
  let lbE := handCardNamed gE0 ⟨0⟩ "Leyline Binding"
  let gE1 := passUntilPendingOmb (mustApply (mustApply gE0 ⟨0⟩ (.cast lbE.id)) ⟨0⟩ .pay) 40
  let gE2 := Idle.settle (mustApply gE1 ⟨0⟩ (.target (.permanent bearE.id))) 40
  let eqDetached := !onBattlefield gE2 "Grizzly Bears" &&
    onBattlefield gE2 "Test Blade" && (namedPermanent gE2 "Test Blade").attachedTo.isNone
  let lbPermE := namedPermanent gE2 "Leyline Binding"
  let bwE := handCardNamed gE2 ⟨0⟩ "Beast Within"
  let gE3 := Idle.settle (mustApply (proposeTargeted gE2 ⟨0⟩ bwE.id (.permanent lbPermE.id)) ⟨0⟩ .pay) 40
  let returnedClean := onBattlefield gE3 "Grizzly Bears" &&
    (namedPermanent gE3 "Grizzly Bears").status.plusOnePlusOne == 0
  -- 162: exiling a token makes it cease to exist and not return when Leyline Binding leaves
  let gobTok : CardDef := { creature "Goblin" ManaCost.empty #[.goblin] 1 1 with isToken := true }
  let gT0 := addPermanent (withWhiteMana (withGreenMana
    (addToHand (addToHand ombMain leylineBinding ⟨0⟩) beastWithin ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 6) gobTok ⟨1⟩ ⟨1⟩
  let tok := namedPermanent gT0 "Goblin"
  let lbT := handCardNamed gT0 ⟨0⟩ "Leyline Binding"
  let gT1 := passUntilPendingOmb (mustApply (mustApply gT0 ⟨0⟩ (.cast lbT.id)) ⟨0⟩ .pay) 40
  let gT2 := Idle.settle (mustApply gT1 ⟨0⟩ (.target (.permanent tok.id))) 40
  let lbPermT := namedPermanent gT2 "Leyline Binding"
  let bwT := handCardNamed gT2 ⟨0⟩ "Beast Within"
  let gT3 := Idle.settle (mustApply (proposeTargeted gT2 ⟨0⟩ bwT.id (.permanent lbPermT.id)) ⟨0⟩ .pay) 40
  let tokenGone := !onBattlefield gT3 "Goblin"
  domainCostOk && leftBeforeEtbNotExiled && eqDetached && returnedClean && tokenGone

/-! ## 3011–3016 — `Mindbreak Trap` -/

#guard
  let uncounterable : CardDef := fromOracle [
    "Sure Bolt", "{R}", "Instant",
    "This spell can't be countered.",
    "This spell deals 3 damage to any target."
  ]
  let taxPerm : CardDef := fromOracle [
    "Spell Tax", "{2}", "Artifact",
    "Noncreature spells your opponents cast cost {1} more to cast."
  ]
  -- 3013: opponent casts only 2 spells -> Trap alt cost not available
  let g2 := withRedMana (addToHand (addToHand (addToHand ombMain shock ⟨0⟩) shock ⟨0⟩) mindbreakTrap ⟨1⟩) ⟨0⟩ 2
  let s1 := handCardNamed g2 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ s1.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let s2 := handCardNamed g2 ⟨0⟩ "Shock"
  let g2 := mustApply (mustApply (proposeTargeted g2 ⟨0⟩ s2.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let mt2 := handCardNamed g2 ⟨1⟩ "Mindbreak Trap"
  let notOfferedAt2 := isErrOmb ((mustApply g2 ⟨1⟩ (.cast mt2.id)).apply ⟨1⟩ (.announceAlternativeCast true))
  -- 3011, 3014, 3015: opponent casts 3rd spell (uncounterable, still on stack!) -> Trap for {0} exiles it, MV = 4
  let g3 := withRedMana (addToHand (addToHand (addToHand (addToHand ombMain shock ⟨0⟩) shock ⟨0⟩) uncounterable ⟨0⟩)
    mindbreakTrap ⟨1⟩) ⟨0⟩ 3
  let a1 := handCardNamed g3 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g3 ⟨0⟩ a1.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let a2 := handCardNamed g3 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g3 ⟨0⟩ a2.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  let u3 := handCardNamed g3 ⟨0⟩ "Sure Bolt"
  let g3 := mustApply (proposeTargeted g3 ⟨0⟩ u3.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let u3StackId := g3.stack.back!.objectId
  let g3 := mustApply g3 ⟨0⟩ .pass
  let lifeBeforeTrap := (g3.player ⟨1⟩).life
  let mt3 := handCardNamed g3 ⟨1⟩ "Mindbreak Trap"
  let g3Cast := mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast mt3.id))
    ⟨1⟩ (.announceAlternativeCast true)) ⟨1⟩ (.targets #[.card u3StackId])
  let g3Cast := if g3Cast.proposedSpell.isSome then mustApply g3Cast ⟨1⟩ .pay else g3Cast
  let mtStackId := g3Cast.stack.back!.objectId
  let mvIs4OnStack := g3Cast.objectManaValue (g3Cast.object! mtStackId) == 4
  let g3Res := Idle.settle g3Cast 40
  let exiledUncounterable := (exiledCopies g3Res "Sure Bolt").size == 1 && (g3Res.player ⟨1⟩).life == lifeBeforeTrap
  -- 3012: with Spell Tax (+{1}), Trap alt cost {0} still requires {1} (0 mana reverses to hand per CR 734.1)
  let gTax := addPermanent g3 taxPerm ⟨0⟩ ⟨0⟩
  let mtTax := handCardNamed gTax ⟨1⟩ "Mindbreak Trap"
  let gTaxProp := mustApply (mustApply (mustApply gTax ⟨1⟩ (.cast mtTax.id))
    ⟨1⟩ (.announceAlternativeCast true)) ⟨1⟩ (.targets #[.card u3StackId])
  let gTaxZeroFail := mustApply gTaxProp ⟨1⟩ .pay
  let taxBlocksZero := gTaxProp.proposedSpell.isSome && inHand gTaxZeroFail ⟨1⟩ "Mindbreak Trap"
  let gTaxPaid := Idle.settle (mustApply (withBlueMana gTaxProp ⟨1⟩ 1) ⟨1⟩ .pay) 40
  let taxPaidWorks := (exiledCopies gTaxPaid "Sure Bolt").size == 1 && (gTaxPaid.player ⟨1⟩).manaPool.blue == 0
  -- 3016: condition met, still allowed to pay normal {2}{U}{U}
  let gNorm := withBlueMana g3 ⟨1⟩ 4
  let mtNorm := handCardNamed gNorm ⟨1⟩ "Mindbreak Trap"
  let gNormCast := mustApply (mustApply (mustApply gNorm ⟨1⟩ (.cast mtNorm.id))
    ⟨1⟩ (.announceAlternativeCast false)) ⟨1⟩ (.targets #[.card u3StackId])
  let gNormRes := Idle.settle (if gNormCast.proposedSpell.isSome then mustApply gNormCast ⟨1⟩ .pay else gNormCast) 40
  let normalCostStillWorks := (exiledCopies gNormRes "Sure Bolt").size == 1 &&
    (gNormRes.player ⟨1⟩).manaPool.blue == 0
  notOfferedAt2 && mvIs4OnStack && exiledUncounterable && taxBlocksZero && taxPaidWorks && normalCostStillWorks

/-! ## 3055–3056 — `Parallel Lives` -/

#guard
  -- 3055 & 3056: two Parallel Lives + Najeela attacking -> 4 Warrior tokens, ALL tapped and attacking!
  let g0 := readyCreaturesOmb (addPermanent (addPermanent (addPermanent ombMain
    najeelaTheBladeBlossom ⟨0⟩ ⟨0⟩) parallelLives ⟨0⟩ ⟨0⟩) parallelLives ⟨0⟩ ⟨0⟩)
  let naj := namedPermanent g0 "Najeela, the Blade-Blossom"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[naj.id])
  let g3 := passUntilPendingOmb g2 40
  let g4 := match g3.pending with
    | .resolutionChoice p _ => Idle.settle (mustApply g3 p .accept) 40
    | _ => g3
  let warriors := (g4.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g4.hasSubtype o .warrior)
  warriors.size == 4 && warriors.all (fun w => w.status.tapped && w.status.attackingTarget.isSome)

/-! ## 3074–3076 — `Rest in Peace` -/

#guard
  let diesWatcher : CardDef := fromOracle [
    "Dying Imp", "{B}", "Creature — Imp", "1/1",
    "When this creature dies, you gain 5 life."
  ]
  let discardWatcher : CardDef := fromOracle [
    "Discard Watcher", "{1}{B}", "Enchantment",
    "Whenever you discard a card, you gain 2 life."
  ]
  -- 3076: creature destroyed under Rest in Peace is exiled and does NOT fire dies trigger
  let g0 := addPermanent (addPermanent (withBlackMana (withRedMana
    (addToHand ombMain terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) restInPeace ⟨0⟩ ⟨0⟩) diesWatcher ⟨0⟩ ⟨0⟩
  let imp := namedPermanent g0 "Dying Imp"
  let term := handCardNamed g0 ⟨0⟩ "Terminate"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ term.id (.permanent imp.id)) ⟨0⟩ .pay) 40
  let noDiesTrigger := (g1.player ⟨0⟩).life == 20 && (exiledCopies g1 "Dying Imp").size == 1
  -- 3075: discarding a card under Rest in Peace exiles it AND fires discard trigger
  let gD0 := addPermanent (addPermanent (withRedMana
    (addToHand (addToHand ombMain thrillOfPossibility ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 2)
    restInPeace ⟨0⟩ ⟨0⟩) discardWatcher ⟨0⟩ ⟨0⟩
  let thrill := handCardNamed gD0 ⟨0⟩ "Thrill of Possibility"
  let mtn := handCardNamed gD0 ⟨0⟩ "Mountain"
  let gD1 := mustApply (mustApply gD0 ⟨0⟩ (.cast thrill.id)) ⟨0⟩ .pay
  let gD1 := Idle.settle (match gD1.pending with
    | .resolutionChoice p _ => mustApply gD1 p (.discard mtn.id)
    | _ => gD1) 40
  let discardWorked := (gD1.player ⟨0⟩).life == 22 && (exiledCopies gD1 "Mountain").size == 1
  -- 3074: Beast Within destroys Rest in Peace -> Rest in Peace is exiled, Beast Within goes to graveyard!
  let gB0 := addPermanent (withGreenMana (addToHand ombMain beastWithin ⟨0⟩) ⟨0⟩ 3) restInPeace ⟨0⟩ ⟨0⟩
  let rip := namedPermanent gB0 "Rest in Peace"
  let bw := handCardNamed gB0 ⟨0⟩ "Beast Within"
  let gB1 := Idle.settle (mustApply (proposeTargeted gB0 ⟨0⟩ bw.id (.permanent rip.id)) ⟨0⟩ .pay) 40
  let destroySpellToGy := (exiledCopies gB1 "Rest in Peace").size == 1 &&
    inGraveyard gB1 ⟨0⟩ "Beast Within"
  noDiesTrigger && discardWorked && destroySpellToGy

/-! ## 46, 62, 1286, 3078–3079, 3082 — `Rite of Replication` -/

#guard
  let etbXCreature : CardDef := fromOracle [
    "X Healer", "{X}{W}", "Creature — Cleric", "1/1",
    "When this creature enters, you gain 1 life."
  ]
  -- Kicked Rite of Replication on tapped +1/+1-countered X Healer -> 5 untapped 0-counter tokens,
  -- 5 ETB triggers (+5 life), MV of kicked Rite stays 4, copied tokens have MV = 1 (X = 0)!
  let g0 := addPermanent (withBlueMana (addToHand ombMain riteOfReplication ⟨0⟩) ⟨0⟩ 9) etbXCreature ⟨1⟩ ⟨1⟩
  let orig := namedPermanent g0 "X Healer"
  let g0 := g0.addCounters orig .plusOnePlusOne 3
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == orig.id then { o with status := { o.status with tapped := true } } else o }
  let rite := handCardNamed g0 ⟨0⟩ "Rite of Replication"
  let gCast := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rite.id))
    ⟨0⟩ (.announceKicker true)) ⟨0⟩ (.target (.permanent orig.id))) ⟨0⟩ .pay
  let riteStackId := gCast.stack.back!.objectId
  let kickedMvIs4 := gCast.objectManaValue (gCast.object! riteStackId) == 4
  let gRes := Idle.settle gCast 60
  let toks := (gRes.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && o.name == "X Healer")
  let kickedOk := kickedMvIs4 && toks.size == 5 && (gRes.player ⟨0⟩).life == 25 &&
    toks.all (fun t => !t.status.tapped && t.status.plusOnePlusOne == 0 && gRes.objectManaValue t == 1)
  -- Unkicked creates 1 token
  let gU := addPermanent (withBlueMana (addToHand ombMain riteOfReplication ⟨0⟩) ⟨0⟩ 4) grizzlyBears ⟨1⟩ ⟨1⟩
  let bU := namedPermanent gU "Grizzly Bears"
  let rU := handCardNamed gU ⟨0⟩ "Rite of Replication"
  let gURes := Idle.settle (mustApply (mustApply (mustApply (mustApply gU ⟨0⟩ (.cast rU.id))
    ⟨0⟩ (.announceKicker false)) ⟨0⟩ (.target (.permanent bU.id))) ⟨0⟩ .pay) 40
  let unkickedOk := ((gURes.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && o.name == "Grizzly Bears")).size == 1
  kickedOk && unkickedOk

/-! ## 2606–2608 — `Silkguard` (modified criteria) -/

#guard
  let oppAura : CardDef := fromOracle ["Opp Mark", "{W}", "Enchantment — Aura", "Enchant creature", "Enchanted creature gets +0/+1."]
  let oppEquip : CardDef := fromOracle ["Opp Blade", "{1}", "Artifact — Equipment", "Equipped creature gets +1/+0.", "Equip {1}"]
  let cAura : CardDef := fromOracle ["Bear Aura", "{1}{G}", "Creature — Bear", "2/2"]
  let cCtr : CardDef := fromOracle ["Bear Counter", "{1}{G}", "Creature — Bear", "2/2"]
  let cEq : CardDef := fromOracle ["Bear Equip", "{1}{G}", "Creature — Bear", "2/2"]
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (withGreenMana (addToHand ombMain silkguard ⟨0⟩) ⟨0⟩ 1)
    cAura ⟨0⟩ ⟨0⟩) cCtr ⟨0⟩ ⟨0⟩) cEq ⟨0⟩ ⟨0⟩) oppEquip ⟨1⟩ ⟨1⟩
  let bAura := namedPermanent g0 "Bear Aura"
  let bCtr := namedPermanent g0 "Bear Counter"
  let bEq := namedPermanent g0 "Bear Equip"
  let eqObj := namedPermanent g0 "Opp Blade"
  let g0 := addAttachedAura g0 oppAura bAura ⟨1⟩ ⟨1⟩
  let g0 := g0.addCounters bCtr .stun 1
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == eqObj.id then { o with attachedTo := some bEq.id } else o }
  -- Cast Silkguard with X = 0 (0 targets): only modified creatures gain hexproof!
  let sg := handCardNamed g0 ⟨0⟩ "Silkguard"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sg.id))
    ⟨0⟩ (.chooseX 0)) ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  !g1.hasKeyword (namedPermanent g1 "Bear Aura") (· == Keyword.hexproof) && -- 2606
    g1.hasKeyword (namedPermanent g1 "Bear Counter") (· == Keyword.hexproof) && -- 2607
    g1.hasKeyword (namedPermanent g1 "Bear Equip") (· == Keyword.hexproof) -- 2608

/-! ## 3071, 3073 — `Relentless Assault` -/

#guard
  let atkLife : CardDef := fromOracle [
    "Attack Healer", "{1}{R}", "Creature — Warrior", "2/2",
    "Whenever this creature attacks, you gain 1 life."
  ]
  -- 3071 & 3073a: Attack in combat 1 (+1 life), cast Relentless Assault in postcombat main ->
  -- untaps Attack Healer, enters extra combat 2 (+1 life again!) and extra main!
  let g0 := readyCreaturesOmb (addPermanent (addToHand ombMain relentlessAssault ⟨0⟩)
    atkLife ⟨0⟩ ⟨0⟩)
  let h0 := namedPermanent g0 "Attack Healer"
  let gC1 := skipToPending g0 .declareAttackers 40
  let gA1 := Idle.settle (mustApply gC1 ⟨0⟩ (.declareAttackers #[h0.id])) 40
  let lifeAfterC1 := (gA1.player ⟨0⟩).life
  let gM2 := withRedMana (skipTo gA1 .postcombatMain 40) ⟨0⟩ 4
  let ra := handCardNamed gM2 ⟨0⟩ "Relentless Assault"
  let gRA := Idle.settle (mustApply (mustApply gM2 ⟨0⟩ (.cast ra.id)) ⟨0⟩ .pay) 40
  let untappedAfterRa := !(namedPermanent gRA "Attack Healer").status.tapped
  let gC2 := skipToPending gRA .declareAttackers 40
  let sameTurnExtraCombat := gC2.turnNumber == gRA.turnNumber && gC2.activePlayer == ⟨0⟩
  let gA2 := Idle.settle (mustApply gC2 ⟨0⟩ (.declareAttackers #[h0.id])) 40
  -- 3073b: instant-speed copy resolved during combat does NOT add an extra combat phase
  let flashRa : CardDef := { relentlessAssault with keywords := #[Keyword.flash] }
  let gF0 := readyCreaturesOmb (addPermanent (addToHand ombMain flashRa ⟨0⟩)
    atkLife ⟨0⟩ ⟨0⟩)
  let gFComb := withRedMana (skipTo gF0 .beginningOfCombat 40) ⟨0⟩ 4
  let raF := handCardNamed gFComb ⟨0⟩ "Relentless Assault"
  let gFAfter := Idle.settle (mustApply (mustApply gFComb ⟨0⟩ (.cast raF.id)) ⟨0⟩ .pay) 40
  let noExtraOutsideMain := gFAfter.pendingAfterCurrentMainCombats.isEmpty &&
    gFAfter.scheduledPostMainCombats.isEmpty && gFAfter.pendingExtraMainAfterCombat == 0
  lifeAfterC1 == 21 && untappedAfterRa && sameTurnExtraCombat &&
    (gA2.player ⟨0⟩).life == 22 && noExtraOutsideMain

/-! ## 3136 — `Wedding Ring` (nontoken opponent Wedding Ring still triggers) -/

#guard
  -- Both players control nontoken Wedding Rings placed directly on the battlefield (not via ETB token):
  -- opponent's draw step draw on opponent's turn still triggers player 0's draw!
  let g0 := addPermanent (addPermanent (addToLibraryTop ombMain mountain ⟨0⟩)
    weddingRing ⟨0⟩ ⟨0⟩) weddingRing ⟨1⟩ ⟨1⟩
  let myHand0 := (g0.player ⟨0⟩).hand.size
  let gOpp := skipTo (passBoth g0) .precombatMain 120
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .precombatMain 120 else gOpp
  let gOpp := Idle.settle gOpp 40
  (gOpp.player ⟨0⟩).hand.size == myHand0 + 1

/-! ## 154, 971–972, 995, 1362, 1527–1528, 1654, 2385–2387 — Additional OMB rulings -/

#guard
  -- 154: Reprieve bounces an uncounterable spell back to hand and draws a card
  let unc : CardDef := fromOracle ["Can't Counter Bolt", "{R}", "Instant", "This spell can't be countered.", "This spell deals 3 damage to any target."]
  let g0 := withRedMana (withWhiteMana (addToLibraryTop (addToHand (addToHand ombMain unc ⟨0⟩) reprieve ⟨1⟩) mountain ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 1
  let u0 := handCardNamed g0 ⟨0⟩ "Can't Counter Bolt"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ u0.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let u0StackId := g1.stack.back!.objectId
  let g1 := mustApply g1 ⟨0⟩ .pass
  let rep := handCardNamed g1 ⟨1⟩ "Reprieve"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨1⟩ rep.id (.card u0StackId)) ⟨1⟩ .pay) 40
  let reprieveOk := inHand g2 ⟨0⟩ "Can't Counter Bolt" && (g2.player ⟨1⟩).life == 20 && (g2.player ⟨1⟩).hand.size == 1
  -- 995: Arasta of the Endless Web creates a Spider token even when opponent's instant is countered
  let gA0 := addPermanent (withRedMana (withBlueMana
    (addToHand (addToHand ombMain shock ⟨1⟩) counterspell ⟨0⟩) ⟨0⟩ 2) ⟨1⟩ 1) arastaOfTheEndlessWeb ⟨0⟩ ⟨0⟩
  let gA1 := mustApply gA0 ⟨0⟩ .pass
  let shA := handCardNamed gA1 ⟨1⟩ "Shock"
  let gA2 := mustApply (proposeTargeted gA1 ⟨1⟩ shA.id (.player ⟨0⟩)) ⟨1⟩ .pay
  let shAStackId := (gA2.stack.find? (fun s => (gA2.object! s.objectId).name == "Shock")).get!.objectId
  let gA2 := mustApply gA2 ⟨1⟩ .pass
  let csA := handCardNamed gA2 ⟨0⟩ "Counterspell"
  let gA3 := Idle.settle (mustApply (proposeTargeted gA2 ⟨0⟩ csA.id (.card shAStackId)) ⟨0⟩ .pay) 40
  let arastaOk := (gA3.player ⟨0⟩).life == 20 &&
    ((gA3.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gA3.hasSubtype o .spider)).size == 1
  -- 971 & 972: Path to Exile optional search (declining leaves library intact); illegal target fizzles
  let gP0 := addPermanent (withWhiteMana (addToLibraryTop (addToHand ombMain pathToExile ⟨0⟩) forest ⟨1⟩) ⟨0⟩ 1)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let bP := namedPermanent gP0 "Grizzly Bears"
  let pte := handCardNamed gP0 ⟨0⟩ "Path to Exile"
  let gP1 := passUntilPendingOmb (mustApply (proposeTargeted gP0 ⟨0⟩ pte.id (.permanent bP.id)) ⟨0⟩ .pay) 40
  let gP2 := match gP1.pending with
    | .resolutionChoice p _ => Idle.settle (mustApply gP1 p .decline) 40
    | _ => gP1
  let pathDeclineOk := (exiledCopies gP2 "Grizzly Bears").size == 1 && (gP2.permanentsOf ⟨1⟩).isEmpty
  let gPF0 := addPermanent (withWhiteMana (withRedMana
    (addToHand (addToHand ombMain pathToExile ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) grizzlyBears ⟨1⟩ ⟨1⟩
  let bPF := namedPermanent gPF0 "Grizzly Bears"
  let pteF := handCardNamed gPF0 ⟨0⟩ "Path to Exile"
  let gPF1 := mustApply (proposeTargeted gPF0 ⟨0⟩ pteF.id (.permanent bPF.id)) ⟨0⟩ .pay
  let boltF := handCardNamed gPF1 ⟨0⟩ "Lightning Bolt"
  let gPF2 := passUntilPendingOmb (mustApply (proposeTargeted gPF1 ⟨0⟩ boltF.id (.permanent bPF.id)) ⟨0⟩ .pay) 40
  let pathFizzleOk := gPF2.pending == .none && (exiledCopies gPF2 "Grizzly Bears").isEmpty
  -- 1362: Beast Within on an indestructible creature doesn't destroy it, STILL creates a 3/3 Beast;
  -- illegal target fizzles and creates NO Beast token
  let indCre : CardDef := fromOracle ["Iron Wall", "{2}", "Creature — Construct", "2/2", "Indestructible"]
  let gBW0 := addPermanent (withGreenMana (addToHand ombMain beastWithin ⟨0⟩) ⟨0⟩ 3) indCre ⟨1⟩ ⟨1⟩
  let iw := namedPermanent gBW0 "Iron Wall"
  let bw0 := handCardNamed gBW0 ⟨0⟩ "Beast Within"
  let gBW1 := Idle.settle (mustApply (proposeTargeted gBW0 ⟨0⟩ bw0.id (.permanent iw.id)) ⟨0⟩ .pay) 40
  let gBWF0 := addPermanent (withGreenMana
    (addToHand (addToHand ombMain beastWithin ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3) grizzlyBears ⟨1⟩ ⟨1⟩
  let bBWF := namedPermanent gBWF0 "Grizzly Bears"
  let bwF := handCardNamed gBWF0 ⟨0⟩ "Beast Within"
  let gBWF1 := withRedMana (mustApply (proposeTargeted gBWF0 ⟨0⟩ bwF.id (.permanent bBWF.id)) ⟨0⟩ .pay) ⟨0⟩ 1
  let boltBW := handCardNamed gBWF1 ⟨0⟩ "Lightning Bolt"
  let gBWF2 := Idle.settle (mustApply (proposeTargeted gBWF1 ⟨0⟩ boltBW.id (.permanent bBWF.id)) ⟨0⟩ .pay) 40
  let beastWithinIndOk := onBattlefield gBW1 "Iron Wall" &&
    ((gBW1.permanentsOf ⟨1⟩).filter (fun o => o.printed.isToken && o.name == "Beast")).size == 1 &&
    (gBWF2.permanentsOf ⟨1⟩).isEmpty
  -- 1527 & 1528: Heroic Intervention only affects permanents on battlefield at resolution,
  -- and an indestructible planeswalker still loses loyalty counters to damage
  let testPw : CardDef := fromOracle ["Test Walker", "{3}", "Legendary Planeswalker — Jace", "Loyalty: 4", "+1: You gain 1 life."]
  let gH0 := addPermanent (addPermanent (withGreenMana
    (addToHand (addToHand (addToHand ombMain heroicIntervention ⟨0⟩) grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 4)
    testPw ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let gH0 := gH0.addCounters (namedPermanent gH0 "Test Walker") .loyalty 4
  let hi := handCardNamed gH0 ⟨0⟩ "Heroic Intervention"
  let gH1 := Idle.settle (mustApply (mustApply gH0 ⟨0⟩ (.cast hi.id)) ⟨0⟩ .pay) 40
  let bearLate := handCardNamed gH1 ⟨0⟩ "Grizzly Bears"
  let gH2 := Idle.settle (mustApply (mustApply gH1 ⟨0⟩ (.cast bearLate.id)) ⟨0⟩ .pay) 40
  let snapshotOk := gH2.hasKeyword (namedPermanent gH2 "Hill Giant") (· == Keyword.indestructible) &&
    !gH2.hasKeyword (namedPermanent gH2 "Grizzly Bears") (· == Keyword.indestructible)
  let gH3 := withRedMana gH2 ⟨0⟩ 1
  let pwObj := namedPermanent gH3 "Test Walker"
  let boltPw := handCardNamed gH3 ⟨0⟩ "Lightning Bolt"
  let gH4 := Idle.settle (mustApply (proposeTargeted gH3 ⟨0⟩ boltPw.id (.permanent pwObj.id)) ⟨0⟩ .pay) 40
  let pwLostLoyalty := (namedPermanent gH4 "Test Walker").status.counterCount .loyalty == 1
  -- 1654: Thrill of Possibility cannot be cast with 0 other cards in hand; with 2 other cards, discards exactly 1
  let gTh0 := withRedMana (addToHand ombMain thrillOfPossibility ⟨0⟩) ⟨0⟩ 2
  let th0 := handCardNamed gTh0 ⟨0⟩ "Thrill of Possibility"
  let gTh2 := (List.range 3).foldl (fun acc _ => addToLibraryTop acc mountain ⟨0⟩)
    (withRedMana (addToHand (addToHand (addToHand ombMain thrillOfPossibility ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩) ⟨0⟩ 2)
  let th2 := handCardNamed gTh2 ⟨0⟩ "Thrill of Possibility"
  let f2 := handCardNamed gTh2 ⟨0⟩ "Forest"
  let gTh2p := mustApply (mustApply gTh2 ⟨0⟩ (.cast th2.id)) ⟨0⟩ .pay
  let gTh2Res := Idle.settle (match gTh2p.pending with
    | .resolutionChoice p _ => mustApply gTh2p p (.discard f2.id)
    | _ => gTh2p) 40
  let thrillNeedsDiscard := isErrOmb (gTh0.apply ⟨0⟩ (.cast th0.id)) &&
    inGraveyard gTh2Res ⟨0⟩ "Forest" && inHand gTh2Res ⟨0⟩ "Plains" && (gTh2Res.player ⟨0⟩).hand.size == 3
  -- 2385, 2386, 2387: Feed the Swarm on indestructible {X}{W}{W} creature -> survives, loses 2 life (X = 0);
  -- on destroyed Hill Giant (MV 4) -> loses 4 life from battlefield LKI MV; illegal target -> 0 life lost
  let indX : CardDef := fromOracle ["X Guardian", "{X}{W}{W}", "Creature — Angel", "2/2", "Indestructible"]
  let gFS0 := addPermanent (withBlackMana (addToHand ombMain feedTheSwarm ⟨0⟩) ⟨0⟩ 2) indX ⟨1⟩ ⟨1⟩
  let xg := namedPermanent gFS0 "X Guardian"
  let fs0 := handCardNamed gFS0 ⟨0⟩ "Feed the Swarm"
  let gFS1 := Idle.settle (mustApply (proposeTargeted gFS0 ⟨0⟩ fs0.id (.permanent xg.id)) ⟨0⟩ .pay) 40
  let gFSG0 := addPermanent (withBlackMana (addToHand ombMain feedTheSwarm ⟨0⟩) ⟨0⟩ 2) hillGiant ⟨1⟩ ⟨1⟩
  let hgFS := namedPermanent gFSG0 "Hill Giant"
  let fsG := handCardNamed gFSG0 ⟨0⟩ "Feed the Swarm"
  let gFSG1 := Idle.settle (mustApply (proposeTargeted gFSG0 ⟨0⟩ fsG.id (.permanent hgFS.id)) ⟨0⟩ .pay) 40
  let feedIndXOk := onBattlefield gFS1 "X Guardian" && (gFS1.player ⟨0⟩).life == 18 &&
    !onBattlefield gFSG1 "Hill Giant" && (gFSG1.player ⟨0⟩).life == 16
  let gFSF0 := addPermanent (withBlackMana (withRedMana
    (addToHand (addToHand ombMain feedTheSwarm ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2) grizzlyBears ⟨1⟩ ⟨1⟩
  let bFS := namedPermanent gFSF0 "Grizzly Bears"
  let fsF := handCardNamed gFSF0 ⟨0⟩ "Feed the Swarm"
  let gFSF1 := mustApply (proposeTargeted gFSF0 ⟨0⟩ fsF.id (.permanent bFS.id)) ⟨0⟩ .pay
  let boltFS := handCardNamed gFSF1 ⟨0⟩ "Lightning Bolt"
  let gFSF2 := Idle.settle (mustApply (proposeTargeted gFSF1 ⟨0⟩ boltFS.id (.permanent bFS.id)) ⟨0⟩ .pay) 40
  let feedFizzleOk := (gFSF2.player ⟨0⟩).life == 20
  reprieveOk && arastaOk && pathDeclineOk && pathFizzleOk && beastWithinIndOk &&
    snapshotOk && pwLostLoyalty && thrillNeedsDiscard && feedIndXOk && feedFizzleOk


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (2912, "If Alibou leaves the battlefield, artifact creatures you control lose haste"),
  (2913, "If you control no tapped artifacts when the triggered ability resolves"),
  (2914, "If that target isn't legal as the triggered ability tries to resolve, it doesn't resolve and you don't scry"),
  (2923, "Any enters-the-battlefield abilities of the chosen permanent will trigger"),
  (2924, "copies exactly what is printed on the chosen permanent"),
  (2927, "If the chosen permanent has {X} in its mana cost, X is considered to be 0"),
  (2931, "You can choose not to copy anything"),
  (2932, "This doesn't target that nonland permanent"),
  (2981, "You must target six different creatures"),
  (162, "If a token is exiled, it ceases to exist"),
  (2984, "Equipment attached to an exiled creature will become unattached"),
  (2985, "Domain abilities count the number of basic land types"),
  (2986, "If Leyline Binding leaves the battlefield before its enters-the-battlefield ability resolves"),
  (2988, "doesn't change its mana value, which is always 6"),
  (2989, "returns the exiled card to the battlefield immediately after Leyline Binding leaves"),
  (2990, "Land types other than basic land types (such as Desert) don't contribute"),
  (3011, "doesn't change its mana cost or mana value"),
  (3012, "Effects that increase or reduce the cost to cast a Trap will apply"),
  (3013, "a single opponent must cast three or more spells"),
  (3014, "This works on spells that can't be countered"),
  (3015, "not whether those spells have resolved"),
  (3016, "You may ignore a Trap's alternative cost condition"),
  (3055, "Everything that is specified by the effect creating the original token"),
  (3056, "If you control two Parallel Lives, then the number of tokens created is four times"),
  (3074, "Rest in Peace will be exiled and then the spell will be put into its owner's graveyard"),
  (3075, "abilities that function when a card is discarded"),
  (3076, "abilities that trigger whenever a creature dies won't trigger"),
  (46, "If a spell's kicker cost was paid, the spell is \"kicked.\""),
  (62, "The spell's mana value remains unchanged"),
  (1286, "If the copied creature has {X} in its mana cost, X is 0"),
  (3078, "\"Kicker [cost]\" means"),
  (3079, "Any enters-the-battlefield abilities of the copied creature will trigger"),
  (3082, "The tokens copy exactly what was printed on the original creature"),
  (2606, "An Aura controlled by an opponent does not cause a creature you control to be modified"),
  (2607, "A creature with a counter on it is considered modified no matter what kind of counter"),
  (2608, "A creature that is equipped is considered modified no matter who controls the Equipment"),
  (3071, "Abilities that trigger when a creature attacks, blocks, or is blocked will trigger during each combat"),
  (3073, "creates an additional combat and main phase only if it resolves during a main phase"),
  (3136, "not just the token copy created by its first ability"),
  (154, "This works against a spell that can't be countered"),
  (971, "isn't required to search their library"),
  (972, "won't resolve and none of its effects will happen"),
  (995, "resolves before the spell that caused it to trigger"),
  (1362, "If the target is legal but not destroyed"),
  (1527, "set of permanents affected by Heroic Intervention is determined as the spell resolves"),
  (1528, "A planeswalker with indestructible still loses loyalty counters"),
  (1654, "You must discard exactly one card to cast Thrill of Possibility"),
  (2385, "If the target is legal but not destroyed"),
  (2386, "mana value as it last existed on the battlefield"),
  (2387, "If a permanent on the battlefield has {X} in its mana cost, X is 0")
] == none

end Mtg.Engine.OmbRulingTests.Part2
end

/-! ## Consolidated from `FinOracleTests.lean` -/

section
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

#guard uniqueOracleRulingCount == 15115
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
  let playedOk := ishPerm.status.tapped && gPlayed.hasSubtype ishPerm .town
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
    match ev.change with | .rules (.player (.coinFlipped p _ _)) => p == ⟨0⟩ | _ => false).size
  let recordedFive := flipEventCount == 5
  -- Pre-flipped earlier this turn: record a coin flip before activating Ral −7 -> total 6 flips
  let gPre := g0.record (GameEvent.coinFlipped g0.turnNumber ⟨0⟩ true (.gameRule .spellCast))
  let gPre1 := Idle.settle (mustApply (mustApply gPre ⟨0⟩ (.activate ral0.id 3)) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let preFlipOk := (gPre1.player ⟨1⟩).skippedTurns ≤ 5 &&
    (gPre1.events.filter fun ev =>
      match ev.change with | .rules (.player (.coinFlipped p _ _)) => p == ⟨0⟩ | _ => false).size == 6
  -- Verify Edgar's ETB also draws for each artifact you control
  let testArt : CardDef := fromOracle ["Test Artifact", "{1}", "Artifact"]
  let gEtb0 := addPermanent (addPermanent finMain3 testArt ⟨0⟩ ⟨0⟩) testArt ⟨0⟩ ⟨0⟩
  let handBefore := handSize gEtb0 ⟨0⟩
  let gEtb1 := Idle.settle (enterPermanent gEtb0 edgarKingOfFigaro ⟨0⟩) 40
  let etbDrewTwo := handSize gEtb1 ⟨0⟩ == handBefore + 2
  firstFlipAllFiveHeads && recordedFive && preFlipOk && etbDrewTwo

/-! ## `The Masamune` + `Sephiroth, Fabled SOLDIER // Sephiroth, One-Winged Angel` (`5527`, `5536`, `5594`, `5608`, `5676`) -/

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


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (2959, "select that mode only if there's a legal target available"),
  (5542, "If a spell with tiered is copied"),
  (5544, "still choose exactly one mode and pay the associated additional cost"),
  (5681, "The mana value of a spell with tiered is determined only by its mana cost"),
  (5748, "You choose the mode as you cast the spell with tiered"),
  (5759, "You must choose exactly one of the listed modes"),
  (5475, "may name the combined back face"),
  (5558, "Fang's ability will trigger only once"),
  (5627, "colorless unless it has a color indicator"),
  (5630, "exile the two cards and meld them"),
  (5631, "Tokens, cards that aren't meld cards, or meld cards that don't form a meld pair can't be melded"),
  (5679, "The mana value of a melded permanent is the sum of the mana values of its front faces"),
  (5730, "own and control Vanille and a creature named Fang, Fearless l'Cie"),
  (5734, "Ragnarok, Divine Deliverance"),
  (5735, "one new untapped object with no relation to either of the objects"),
  (5736, "has only the characteristics of its front face"),
  (5737, "has only the characteristics of its combined back face"),
  (2046, "non-Adventure characteristics in every zone except the stack"),
  (2049, "exiles it instead of putting it into its owner's graveyard as it resolves"),
  (2050, "ends up in exile for any other reason"),
  (2051, "In the case of any of the five lands in this release"),
  (5658, "The Wizard token's ability resolves before the spell that caused it to trigger"),
  (5713, "Town is a land type with no special meaning"),
  (5476, "A sorcery can't be put onto the battlefield and a permanent can't transform into a sorcery"),
  (5488, "As a Saga enters, its controller puts a lore counter on it"),
  (5502, "a Saga that somehow loses all of its chapter abilities will not be sacrificed"),
  (5638, "Saga creatures have two sections to their text boxes"),
  (5650, "Summon: Esper Maduin's second chapter ability isn't a mana ability. It uses the stack"),
  (5633, "If an object has no controller (such as a card in a graveyard), its owner is considered its controller"),
  (5507, "Effects that remove all damage from a permanent (such as regeneration) will still remove damage from Ancient Adamantoise"),
  (5600, "If you control more than one Ancient Adamantoise, you choose which redirection effect to apply"),
  (5621, "phased out with damage marked on it, Ancient Adamantoise's second ability won't apply"),
  (5547, "If an effect tells you to flip multiple coins at once and you haven't flipped one or more coins already during that turn"),
  (5609, "Ignore the actual results of the coin or coins flipped"),
  (5647, "Edgar's last ability can cause you to win coin flips"),
  (5527, "If Sephiroth, Fabled SOLDIER and one or more other creatures die at the same time"),
  (5536, "including the equipped creature itself dying"),
  (5594, "enters the battlefield with its back face up, it didn't transform, so you won't get an emblem"),
  (5608, "trigger three times, not four"),
  (5676, "equipped creature's own \"when this creature dies\" triggered abilities"),
  (5538, "you choose the order in which that ability's effect and The Wandering Minstrel's effect apply"),
  (5657, "checks at the moment it would trigger to see if you control five or more Towns"),
  (5703, "The value of X is calculated only once"),
  (5515, "can copy any activated or triggered ability on the stack, not just one with targets"),
  (5686, "The source of the copy from Gogo's ability is the same as the source of the original ability"),
  (5537, "If a creature token an opponent controls dies, it goes to that player's graveyard as normal"),
  (5666, "applies only to generic mana in the total cost of black spells"),
  (5741, "abilities that trigger whenever a nontoken creature an opponent control dies won't trigger"),
  (5662, "keeps any other card types (such as artifact) and supertypes (such as basic or legendary)"),
  (5717, "Ultima's last ability is a triggered mana ability. It doesn't use the stack"),
  (5593, "enters the battlefield with its back face up, it didn't transform, so you won't choose an opponent"),
  (5620, "where you can't choose a creature an opponent controls for Zenos's first ability"),
  (5765, "put the same number of each kind of counter Zack Fair had when it was sacrificed"),
  (5766, "puts all counters that were on Zack Fair onto the target creature, not just its +1/+1 counters"),
  (5739, "choose half the non-God creatures you control (rounded down)"),
  (5478, "will trigger at the beginning of each of your additional end steps as well"),
  (5479, "Damage marked on permanents won't be removed until you actually get to the cleanup step"),
  (5583, "There won't be an additional end step"),
  (5490, "doesn't give you any additional main phases"),
  (5560, "token also has those abilities, and they'll trigger when it's created"),
  (5688, "copies exactly what was printed on the original Equipment, with the listed exception"),
  (5510, "Esper Terra's fourth chapter ability isn't a mana ability. It uses the stack"),
  (5690, "The token copies exactly what was printed on the original enchantment"),
  (348, "You may choose to discard your hand even if your hand contains zero cards"),
  (5499, "If Clive is still on the battlefield at that time, it will be included in that count")
] == none

end Mtg.Engine.FinRulingTests.Part4
end

/-! ## Consolidated from `FraOracleTests.lean` -/

section
-- Merged from FraOracleTests.lean
/-!
# Engine behavior for Reality Fracture (FRA) judge rulings

These tests check Gatherer / Scryfall `wotc` comments on FRA cards —
rulings issued by judges — not the rules text printed on the cards. Each
check is tagged with the ruling id from `uniqueOracleRulings`.

This module covers planeswalker loyalty, Empower Jace, and prepare.
`Mtg.Engine.FraOracleTests2` covers card-specific rulings, and
`Mtg.Engine.FraOracleTests3` inventories every FRA ruling.
-/

namespace Mtg.Engine.FraRulingTests.Part1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

#guard uniqueFraOracleRulingCount == 178
#guard uniqueFraOracleRulings.all (fun r => (fraRuling r.id).id == r.id)

/-!
## Planeswalker loyalty (CR 306.5b / 606 / 704.5i / 120.3c)
-/

/-- A planeswalker enters with its printed loyalty, and damage dealt to it
removes loyalty counters. -/
def sculptorEntered : Game := enterPermanent afterDraw jaceRealitySculptor ⟨0⟩

#guard (namedPermanent sculptorEntered "Jace, Reality Sculptor").status.loyaltyCounters == 5
#guard
  let j := namedPermanent sculptorEntered "Jace, Reality Sculptor"
  let g := sculptorEntered.dealDamageToPermanent j 3 (source := some (sculptorEntered.snapshot j))
  (namedPermanent g "Jace, Reality Sculptor").status.loyaltyCounters == 2

/-- A planeswalker with no loyalty counters is put into its owner's
graveyard as a state-based action. -/
def jaceAtZero : Game := afterDraw.empowerJace ⟨0⟩ 0

#guard (jaceAtZero.jacePlaneswalkerTokens ⟨0⟩).size == 1
#guard (jaceAtZero.checkSBA.jacePlaneswalkerTokens ⟨0⟩).isEmpty

/-- Ruling 778: with Sanctum Lurker, a planeswalker with 0 loyalty stays. It
still can't pay a loyalty cost that removes counters. -/
def jaceAtZeroWithLurker : Game :=
  (addPermanent jaceAtZero sanctumLurker ⟨0⟩ ⟨0⟩).checkSBA

#guard (jaceAtZeroWithLurker.jacePlaneswalkerTokens ⟨0⟩).size == 1
#guard rejects jaceAtZeroWithLurker ⟨0⟩ (.activate (jaceTokenOf jaceAtZeroWithLurker).id 0)
  "loyalty counters to remove"

/-- Ruling 732: the Jace token has 0 printed loyalty, “[−1]: Surveil 1,” and
“[−3]: Draw a card.” Empower Jace 5 then puts five counters on it. -/
def jaceFive : Game := afterDraw.empowerJace ⟨0⟩ 5

#guard Game.jacePlaneswalkerToken.loyalty == some 0
#guard Game.jacePlaneswalkerToken.isToken && Game.jacePlaneswalkerToken.isPlaneswalker
#guard Game.jacePlaneswalkerToken.colors == ColorSet.singleton .blue
#guard Game.jacePlaneswalkerToken.activatedAbilities.map (·.cost.loyalty) ==
  #[some (.minus 1), some (.minus 3)]
#guard Game.jacePlaneswalkerToken.activatedAbilities.map (·.effect.body) ==
  #[Instruction.surveilFixed 1, Instruction.drawFixed 1]
#guard (jaceTokenOf jaceFive).status.loyaltyCounters == 5

/-- Activating [−1] removes a loyalty counter as its cost (CR 606.4). The
library's top card is known so the surveil is visible. -/
def jaceMinusOne : Game :=
  let g := addToLibraryTop jaceFive grizzlyBears ⟨0⟩
  mustApply g ⟨0⟩ (.activate (jaceTokenOf g).id 0)

#guard (jaceTokenOf jaceMinusOne).status.loyaltyCounters == 4
#guard jaceMinusOne.loyaltyActivatedThisTurn (jaceTokenOf jaceMinusOne).id
#guard jaceMinusOne.stack.size == 1

/-- Surveil 1 looks at the top card; a card not kept on top goes to the
graveyard (CR 701.25). -/
def jaceSurveilling : Game := passBoth jaceMinusOne

#guard jaceSurveilling.pending == .surveil ⟨0⟩ 1

def jaceSurveilledToGraveyard : Game :=
  let top := jaceSurveilling.scryLookedIds ⟨0⟩ 1
  mustApply jaceSurveilling ⟨0⟩ (.surveil #[] top)

#guard (jaceSurveilledToGraveyard.player ⟨0⟩).graveyard.any (fun id =>
  (jaceSurveilledToGraveyard.object! id).name == "Grizzly Bears")
#guard jaceSurveilledToGraveyard.pending == .none
/- Surveil is its own decision: finishing it as a scry is refused. -/
#guard rejects jaceSurveilling ⟨0⟩
  (.scry #[] (jaceSurveilling.scryLookedIds ⟨0⟩ 1)) "use surveil"

/- Ruling 779: only one loyalty ability of each planeswalker per turn
(CR 606.3). -/
#guard rejects jaceSurveilledToGraveyard ⟨0⟩
  (.activate (jaceTokenOf jaceSurveilledToGraveyard).id 0) "already been activated"

/- The once-per-turn limit resets as the next turn begins. -/
#guard
  let g := skipTo (passBoth (skipTo jaceSurveilledToGraveyard .end 80)) .upkeep 80
  !g.loyaltyActivatedThisTurn (jaceTokenOf g).id

/-- Loyalty abilities are activated only as a sorcery (CR 606.3). -/
def jaceAtCombat : Game := skipTo jaceFive .beginningOfCombat 80

#guard rejects jaceAtCombat ⟨0⟩ (.activate (jaceTokenOf jaceAtCombat).id 0) "only as a sorcery"

/-- Ruling 766: Jace's Machinations lets you activate loyalty abilities of
your Jace planeswalkers at instant speed this turn, but each is still limited
to one per turn. Empower Jace 8 creates the token. -/
def machinationsResolved : Game :=
  let g := withBlueMana (addToHand afterDraw jacesMachinations ⟨0⟩) ⟨0⟩ 3
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Jace's Machinations").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard machinationsResolved.jaceLoyaltyAtInstantSpeed ⟨0⟩
#guard (jaceTokenOf machinationsResolved).status.loyaltyCounters == 8

def machinationsAtCombat : Game := skipTo machinationsResolved .beginningOfCombat 80

def machinationsActivated : Game :=
  mustApply machinationsAtCombat ⟨0⟩ (.activate (jaceTokenOf machinationsAtCombat).id 1)

#guard (jaceTokenOf machinationsActivated).status.loyaltyCounters == 5
#guard rejects machinationsActivated ⟨0⟩
  (.activate (jaceTokenOf machinationsActivated).id 0) "already been activated"

/- The instant-speed permission ends with the turn. -/
#guard
  let g := passBoth (skipTo machinationsActivated .end 80)
  !g.jaceLoyaltyAtInstantSpeed ⟨0⟩

/- Rulings 856 / 862: a loyalty ability that adds mana is still not a mana
ability (CR 605.1a), so it uses the stack and follows loyalty timing. -/
#guard
  let ab : ActivatedAbility :=
    { cost := CostSpec.ofItems #[.loyalty (.plus 1)]
      effect := Effect.addMana #[.colored .red] }
  !Game.isManaActivation ab

/-!
## Empower Jace (rulings 731–734)
-/

/-- Ruling 731: while you control a Jace planeswalker token, empower Jace
puts counters on it instead of creating another. -/
def empoweredTwice : Game := (afterDraw.empowerJace ⟨0⟩ 2).empowerJace ⟨0⟩ 3

#guard (empoweredTwice.jacePlaneswalkerTokens ⟨0⟩).size == 1
#guard (jaceTokenOf empoweredTwice).status.loyaltyCounters == 5

/-- Ruling 731: with several Jace tokens, you choose which one gets the
counters. -/
def twoJaceTokens : Game :=
  let (g, _) := afterDraw.createToken ⟨0⟩ Game.jacePlaneswalkerToken
  let (g, _) := g.createToken ⟨0⟩ Game.jacePlaneswalkerToken
  g

def empowerChosenJace : Game :=
  let first := (twoJaceTokens.jacePlaneswalkerTokens ⟨0⟩)[0]!
  twoJaceTokens.empowerJace ⟨0⟩ 2 (chosen := some first.id)

#guard (empowerChosenJace.jacePlaneswalkerTokens ⟨0⟩).size == 2
#guard (empowerChosenJace.jacePlaneswalkerTokens ⟨0⟩).map (·.status.loyaltyCounters) == #[2, 0]

/-- Ruling 733: a nontoken Jace planeswalker doesn't receive the counters;
Empower Jace creates a token instead. -/
def empowerWithSculptor : Game := sculptorEntered.empowerJace ⟨0⟩ 2

#guard (namedPermanent empowerWithSculptor "Jace, Reality Sculptor").status.loyaltyCounters == 5
#guard (jaceTokenOf empowerWithSculptor).name == "Jace"
#guard (jaceTokenOf empowerWithSculptor).status.loyaltyCounters == 2

/-- Ruling 733: a token copy of a Jace planeswalker is a Jace planeswalker
token, so it gets the counters and no new token is created. -/
def empowerTokenCopy : Game :=
  let (g, _) := afterDraw.createToken ⟨0⟩ jaceRealitySculptor
  g.empowerJace ⟨0⟩ 3

#guard (empowerTokenCopy.jacePlaneswalkerTokens ⟨0⟩).size == 1
#guard (jaceTokenOf empowerTokenCopy).name == "Jace, Reality Sculptor"
#guard (jaceTokenOf empowerTokenCopy).status.loyaltyCounters == 8

/-- Ruling 734: Academic Ascent targets a creature. If that target is
illegal as it resolves, the spell doesn't resolve and Jace isn't empowered. -/
def ascentCast : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := withWhiteMana (addToHand g academicAscent ⟨0⟩) ⟨0⟩ 2
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Academic Ascent").id
    (.permanent (namedPermanent g "Grizzly Bears").id)
  mustApply g ⟨0⟩ .pay

def ascentResolved : Game := passBoth ascentCast

#guard (jaceTokenOf ascentResolved).status.loyaltyCounters == 2
#guard ascentResolved.power (namedPermanent ascentResolved "Grizzly Bears") == 4
#guard ascentResolved.hasFlying (namedPermanent ascentResolved "Grizzly Bears")

def ascentFizzled : Game :=
  let bears := namedPermanent ascentCast "Grizzly Bears"
  let (g, _) := ascentCast.move bears.id (.graveyard ⟨0⟩) none
  passBoth g

#guard (ascentFizzled.jacePlaneswalkerTokens ⟨0⟩).isEmpty
#guard ascentFizzled.log.any (fun s => mentions s "doesn't resolve")

/- Empower Jace also appears as an enters trigger (Mindseeker Oculus) and
an activated ability (Theorist's Sanctum). -/
#guard mindseekerOculus.triggeredAbilities.map toString ==
  #["When this permanent enters, empower Jace 4."]
#guard theoristsSanctum.activatedAbilities.map (·.effect.body) == #[Instruction.empowerJace 2]

def oculusEntered : Game := (enterPermanent afterDraw mindseekerOculus ⟨0⟩).receivePriority ⟨0⟩

#guard
  let g := passBoth oculusEntered
  (jaceTokenOf g).status.loyaltyCounters == 4

/-!
## Prepare (rulings 735–749)
-/

/-- Ruling 735: a preparation card is cast only as its creature; it has no
Adventure to cast from hand. -/
def angelInHand : Game :=
  withWhiteMana (addToHand afterDraw blossomBlessedAngel ⟨0⟩) ⟨0⟩ 4

#guard blossomBlessedAngel.adventure.isNone && blossomBlessedAngel.prepareFace.isSome
#guard rejects angelInHand ⟨0⟩
  (.castAdventure (handCardNamed angelInHand ⟨0⟩ "Blossom-Blessed Angel").id) "no Adventure"
#guard
  let g := mustApply angelInHand ⟨0⟩ (.cast (handCardNamed angelInHand ⟨0⟩ "Blossom-Blessed Angel").id)
  (g.object! g.stack.back!.objectId).printed.isCreature

/- Ruling 736: the copy of a prepare spell in exile doesn't cease to exist
when state-based actions are checked. -/
#guard (exiledCopies preparedAngel.checkSBA "Seed Suture").size == 1

/-- Ruling 737: unpreparing removes the copy; unpreparing an unprepared
creature does nothing. -/
def angelUnprepared : Game :=
  preparedAngel.unprepare (namedPermanent preparedAngel "Blossom-Blessed Angel")

#guard !(namedPermanent angelUnprepared "Blossom-Blessed Angel").status.prepared
#guard (exiledCopies angelUnprepared "Seed Suture").isEmpty
#guard
  let g := angelUnprepared.unprepare (namedPermanent angelUnprepared "Blossom-Blessed Angel")
  g.objects.size == angelUnprepared.objects.size && g.log.size == angelUnprepared.log.size

/-- Ruling 738: a preparation card is a creature card in every zone. In a
graveyard, Diviner of Victory is a blue creature card with mana value 1. -/
def divinerInGraveyard : GameObject :=
  let g := addToGraveyard afterDraw divinerOfVictory ⟨0⟩
  match g.objects.find? (fun o => o.name == "Diviner of Victory") with
  | some o => o
  | none => panic! "expected Diviner of Victory"

#guard divinerInGraveyard.printed.isCreature
#guard !divinerInGraveyard.printed.isInstantOrSorcery
#guard afterDraw.objectManaValue divinerInGraveyard == 1
#guard divinerInGraveyard.printed.colors == ColorSet.singleton .blue

/-- Ruling 739: being prepared isn't copied. A permanent that becomes a copy
of the prepared Angel (or a token copy of a prepared creature without "enters
prepared") isn't prepared, though it has the prepare spell and can become
prepared later. -/
def angelTokenCopy : Game × GameObject :=
  let ogre := namedPermanent preparedAngel "Gray Ogre"
  let angel := namedPermanent preparedAngel "Blossom-Blessed Angel"
  let g := preparedAngel.createEffect (.copy ogre.id angel.printed)
  (g, g.object! ogre.id)

#guard !angelTokenCopy.2.status.prepared
#guard (angelTokenCopy.1.baseCard angelTokenCopy.2).prepareFace.isSome
#guard
  let (g, copyPerm) := angelTokenCopy
  let g := g.becomePrepared copyPerm
  (g.object! copyPerm.id).status.prepared && (exiledCopies g "Seed Suture").size == 2
#guard
  let g0 := enterPermanent afterDraw bloodlineRecollector ⟨0⟩
  let g1 := g0.becomePrepared (namedPermanent g0 "Bloodline Recollector")
  let (g2, tok) := g1.createToken ⟨0⟩ (namedPermanent g1 "Bloodline Recollector").printed
  !tok.status.prepared && tok.printed.prepareFace.isSome &&
    let g3 := g2.becomePrepared tok
    (g3.object! tok.id).status.prepared && (exiledCopies g3 "Ancestral Craving").size == 2

/-- Ruling 740: a prepared creature that stops being a creature stays
prepared, and its controller may still cast the copy. -/
def angelNoLongerCreature : Game :=
  let o := namedPermanent preparedAngel "Blossom-Blessed Angel"
  preparedAngel.createEffect (.returnedAsArtifact o.id)

#guard !angelNoLongerCreature.isCreature (namedPermanent angelNoLongerCreature "Blossom-Blessed Angel")
#guard (namedPermanent angelNoLongerCreature "Blossom-Blessed Angel").status.prepared
#guard angelNoLongerCreature.mayPlayFromExile ⟨0⟩ (seedSutureCopy angelNoLongerCreature)

/-- Ruling 741: the exiled copy is made from the printed prepare spell, so
copy exceptions on the creature don't change it. A 1/1 green Frog copy of
the Angel still exiles a sorcery Seed Suture with no power or toughness. -/
def frogAngel : Game :=
  let frog := { blossomBlessedAngel with
    subtypes := #[.frog], power := some (.fixed 1), toughness := some (.fixed 1),
    colorIndicator := some (ColorSet.singleton .green) }
  let (g, tok) := afterDraw.createToken ⟨0⟩ frog
  g.becomePrepared tok

#guard (exiledCopies frogAngel "Seed Suture").size == 1
#guard (exiledCopies frogAngel "Seed Suture").all (fun c =>
  c.printed.isSorcery && !c.printed.isCreature && c.printed.power.isNone &&
    !c.printed.hasSubtype .frog)

/- Ruling 742: the copy stays only while its permanent is on the
battlefield and prepared. -/
#guard
  let o := namedPermanent preparedAngel "Blossom-Blessed Angel"
  let (g, _) := preparedAngel.move o.id (.graveyard ⟨0⟩) none
  (exiledCopies g "Seed Suture").isEmpty

/- Ruling 743: a prepared creature can't become prepared again. -/
#guard
  let g := preparedAngel.becomePrepared (namedPermanent preparedAngel "Blossom-Blessed Angel")
  (exiledCopies g "Seed Suture").size == 1 && g.log.any (fun s => mentions s "already prepared")

/-- Ruling 743: Bloodline Recollector's end-step trigger doesn't prepare it
twice; with fewer than three deaths it does nothing. -/
def recollectorTrigger : TriggeredAbility := bloodlineRecollector.triggeredAbilities[0]!

def recollectorWithDeaths (prepared : Bool) (deaths : Nat) : Game :=
  let g := enterPermanent afterDraw bloodlineRecollector ⟨0⟩
  let o := namedPermanent g "Bloodline Recollector"
  let g := if prepared then g.becomePrepared o else g
  let g := (List.range deaths).foldl (fun g i =>
    g.record (GameEvent.moved g.turnNumber
      { id := some ⟨90 + i⟩, owner := ⟨0⟩, types := #[.creature] }
      .battlefield (.graveyard ⟨0⟩) (cause := .stateBased .lethalDamage))) g
  g.applyTriggeredAbility ⟨0⟩ recollectorTrigger (some o.id)

#guard (exiledCopies (recollectorWithDeaths true 3) "Ancestral Craving").size == 1
#guard (namedPermanent (recollectorWithDeaths false 3) "Bloodline Recollector").status.prepared
#guard !(namedPermanent (recollectorWithDeaths false 2) "Bloodline Recollector").status.prepared

/- Upkeep triggers prepare a creature only if it isn't already prepared. -/
#guard
  let g := enterPermanent afterDraw paradoxShaper ⟨0⟩
  let o := namedPermanent g "Paradox Shaper"
  let g := g.applyTriggeredAbility ⟨0⟩ paradoxShaper.triggeredAbilities[0]! (some o.id)
  (namedPermanent g "Paradox Shaper").status.prepared &&
    (exiledCopies g "Omit Variables").size == 1

/-- Ruling 744: only the current controller of the prepared creature may cast
the copy. -/
def angelStolen : Game :=
  let o := namedPermanent preparedAngel "Blossom-Blessed Angel"
  preparedAngel.changeControl o ⟨1⟩

#guard !angelStolen.mayPlayFromExile ⟨0⟩ (seedSutureCopy angelStolen)
#guard angelStolen.mayPlayFromExile ⟨1⟩ (seedSutureCopy angelStolen)

/- Ruling 746: losing all abilities doesn't unprepare the creature. -/
#guard
  let o := namedPermanent preparedAngel "Blossom-Blessed Angel"
  let g := preparedAngel.createEffect (.losesAbilitiesWhileSource o.id o.id)
  (namedPermanent g "Blossom-Blessed Angel").status.prepared &&
    (exiledCopies g "Seed Suture").size == 1

/-- Ruling 747: a creature without a prepare spell can't become prepared,
including through Hexhaven Dueling Arena or Codie. -/
def bearsTriedToPrepare : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  g.becomePrepared (namedPermanent g "Grizzly Bears")

#guard !(namedPermanent bearsTriedToPrepare "Grizzly Bears").status.prepared
#guard !bearsTriedToPrepare.objects.any (fun o =>
  o.zone == .exile && ((bearsTriedToPrepare.playPermission o).bind (·.prepareSource)).isSome)
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := enterPermanent g paradoxShaper ⟨0⟩
  let g := g.applyAbilityEffect ⟨0⟩ Effect.eachCreatureYouControlBecomesPrepared #[]
  !(namedPermanent g "Grizzly Bears").status.prepared &&
    (namedPermanent g "Paradox Shaper").status.prepared
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.applyAbilityEffect ⟨0⟩ Effect.targetCreatureBecomesPrepared
    #[.permanent (namedPermanent g "Grizzly Bears").id]
  !(namedPermanent g "Grizzly Bears").status.prepared

/- Ruling 748: the copy is cast for its own mana cost, not an alternative
cost. -/
#guard preparedAngel.playManaCost (seedSutureCopy preparedAngel)
    (seedSutureCopy preparedAngel).printed ==
  (blossomBlessedAngel.prepareFace.map (·.manaCost)).getD ManaCost.empty

/-- Ruling 749: if Seed Suture's target is illegal as it resolves, none of
its effects happen (no life gain), and the Angel stays unprepared. The copy
ceases to exist. -/
def sutureAtBears : Game :=
  let g := addPermanent preparedAngel grizzlyBears ⟨0⟩ ⟨0⟩
  let g := withWhiteMana g ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.cast (seedSutureCopy g).id)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
  mustApply g ⟨0⟩ .pay

def sutureFizzled : Game :=
  let bears := namedPermanent sutureAtBears "Grizzly Bears"
  let (g, _) := sutureAtBears.move bears.id (.graveyard ⟨0⟩) none
  passBoth g

#guard (sutureFizzled.player ⟨0⟩).life == (sutureAtBears.player ⟨0⟩).life
#guard !(namedPermanent sutureFizzled "Blossom-Blessed Angel").status.prepared
#guard !sutureFizzled.objects.any (fun o => o.name == "Seed Suture")

end Mtg.Engine.FraRulingTests.Part1

-- Merged from FraOracleTests2.lean
/-
# Engine behavior for Reality Fracture (FRA) judge rulings (part 2)

Card-specific FRA rulings: flashback, `{X}` in mana value, life gain
triggers, Break Under Pressure, Multiply by Zero, Violent Echoes, Heartwood,
Tarmogoyf, the Commons and slow lands, Ghalta, Samut's split second, and
Karn, Argent Defender.
-/

namespace Mtg.Engine.FraRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-!
## Flashback (rulings 32, 33, 37, 752–754)
-/

/-- Ruling 754: a flashback card put into the graveyard without being cast
(here milled) can still be cast with flashback. Ruling 33: in your main
phase you have priority, so you can cast it before anyone else acts. -/
def incursionInGraveyard : Game :=
  withGreenMana (addToGraveyard afterDraw bestialIncursion ⟨0⟩) ⟨0⟩ 6

#guard incursionInGraveyard.hasPriority ⟨0⟩
#guard incursionInGraveyard.canCast ⟨0⟩ (graveyardCard incursionInGraveyard ⟨0⟩ "Bestial Incursion")

/- Rulings 752 / 753: the flashback cost replaces the mana cost; the mana
value is still that of the mana cost. -/
#guard
  let card := graveyardCard incursionInGraveyard ⟨0⟩ "Bestial Incursion"
  incursionInGraveyard.playManaCost card card.printed == bestialIncursion.flashback.get! &&
    incursionInGraveyard.objectManaValue card == 4

/-- Rulings 32 / 752: a spell cast with flashback is exiled as it leaves the
stack. Bestial Incursion creates a 4/4 green Beast with trample. -/
def incursionFlashedBack : Game :=
  let g := incursionInGraveyard
  let g := mustApply g ⟨0⟩ (.cast (graveyardCard g ⟨0⟩ "Bestial Incursion").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard incursionFlashedBack.objects.any (fun o => o.zone == .exile && o.name == "Bestial Incursion")
#guard !(incursionFlashedBack.player ⟨0⟩).graveyard.any (fun id =>
  (incursionFlashedBack.object! id).name == "Bestial Incursion")
#guard
  let beast := namedPermanent incursionFlashedBack "Beast"
  beast.printed.isToken && incursionFlashedBack.power beast == 4 &&
    incursionFlashedBack.hasTrample beast && beast.printed.colors == ColorSet.singleton .green

/- Ruling 37: flashback follows the card's timing; a sorcery can't be cast
at the beginning of combat. -/
#guard
  let g := skipTo incursionInGraveyard .beginningOfCombat 80
  !g.canCast ⟨0⟩ (graveyardCard g ⟨0⟩ "Bestial Incursion")

/-!
## X in mana value (rulings 751, 763, 765, 777, 807)

Off the stack, X in a mana cost is 0 (CR 107.3g). Guiding Hydra costs
X and one white, so its mana value is 1 in every zone except the stack.
-/

/- Ruling 751: a graveyard card's X is 0, so Enlightened Confidant
returns Guiding Hydra after gaining 1 life. -/
#guard
  let g := addToGraveyard afterDraw guidingHydra ⟨0⟩
  g.objectManaValue (graveyardCard g ⟨0⟩ "Guiding Hydra") == 1 &&
    (let g := addPermanent afterDraw enlightenedConfidant ⟨0⟩ ⟨0⟩
     let g := addToLibraryTop g guidingHydra ⟨0⟩
     let g := skipTo (g.gainLife ⟨0⟩ 1) .end 80
     let g := passBoth g
     let g := mustApply g ⟨0⟩ (.surveil #[] (g.scryLookedIds ⟨0⟩ 1))
     (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Guiding Hydra")) &&
    (fraRuling 751).comment.contains "graveyard" &&
    (fraRuling 751).comment.contains "X is 0"

/- Ruling 763: Your Fate Ends Here sees a battlefield X creature as
mana value 1, so Guiding Hydra is not a legal target and Hill Giant is. -/
#guard
  match yourFateEndsHere.spellEffect with
  | some e =>
    let g := addPermanent afterDraw guidingHydra ⟨1⟩ ⟨1⟩
    let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
    let hydra := (namedPermanent g "Guiding Hydra").id
    let giant := (namedPermanent g "Hill Giant").id
    g.objectManaValue (g.object! hydra) == 1 &&
      !(g.legalTargetsForSpec ⟨0⟩ e.targetSpec).contains (Target.permanent hydra) &&
      (g.legalTargetsForSpec ⟨0⟩ e.targetSpec).contains (Target.permanent giant) &&
      (fraRuling 763).comment.contains "creature or planeswalker" &&
      (fraRuling 763).comment.contains "X is 0"
  | none => false

/- Ruling 765: Unwind History can target Guiding Hydra on the battlefield
because its mana value is 1, and cannot target Hill Giant. -/
#guard
  match divinerOfVictory.prepareFace.bind (·.spellEffect) with
  | some e =>
    let g := addPermanent afterDraw guidingHydra ⟨1⟩ ⟨1⟩
    let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
    let hydra := (namedPermanent g "Guiding Hydra").id
    let giant := (namedPermanent g "Hill Giant").id
    (g.legalTargetsForSpec ⟨0⟩ e.targetSpec).contains (Target.permanent hydra) &&
      !(g.legalTargetsForSpec ⟨0⟩ e.targetSpec).contains (Target.permanent giant) &&
      (fraRuling 765).comment.contains "battlefield" &&
      (fraRuling 765).comment.contains "X is 0"
  | none => false

/- Ruling 777: Rewrite Regrets can return Guiding Hydra from the graveyard
because X there is 0. On the stack the chosen X is included. -/
#guard
  match rewriteRegrets.spellEffect with
  | some e =>
    let g := addToGraveyard afterDraw guidingHydra ⟨0⟩
    let card := graveyardCard g ⟨0⟩ "Guiding Hydra"
    let (gStack, spell) := g.allocObject guidingHydra ⟨0⟩ .stack (some ⟨0⟩)
    let gStack := gStack.record (GameEvent.announced gStack.turnNumber spell.id (x := some 5))
    g.objectManaValue card == 1 &&
      (g.legalTargetsForSpec ⟨0⟩ e.targetSpec).contains (Target.card card.id) &&
      gStack.objectManaValue (gStack.object! spell.id) == 6 &&
      (fraRuling 777).comment.contains "graveyard" &&
      (fraRuling 777).comment.contains "X is 0"
  | none => false

/- Ruling 807: Vindictive Triumph uses the permanent's mana value with
X as 0, so Guiding Hydra returns tapped even if a value was chosen for X. -/
#guard
  match vindictiveTriumph.spellEffect with
  | some e =>
    let g := addPermanent afterDraw guidingHydra ⟨1⟩ ⟨1⟩
    let o := namedPermanent g "Guiding Hydra"
    let g := g.record (GameEvent.announced g.turnNumber o.id (x := some 9))
    let id := (namedPermanent g "Guiding Hydra").id
    g.objectManaValue (g.object! id) == 1 &&
      (let g := g.applyEffect ⟨0⟩ e #[Target.permanent id]
       let back := namedPermanent g "Guiding Hydra"
       g.controlledBy back ⟨0⟩ && back.status.tapped) &&
      (fraRuling 807).comment.contains "mana value" &&
      (fraRuling 807).comment.contains "X is 0"
  | none => false

/-!
## Life gain triggers (rulings 761 / 762 / 876 / 877)
-/

/-- Ruling 761: two creatures with lifelink dealing combat damage at once are
two life-gain events, so Unflinching Hortimancer triggers twice. -/
def hortimancerTwoLifelinkers : Game :=
  let g := addPermanent afterDraw unflinchingHortimancer ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := withLifelink (withLifelink g "Grizzly Bears") "Gray Ogre"
  attackWith g #["Grizzly Bears", "Gray Ogre"]

#guard (hortimancerTwoLifelinkers.player ⟨0⟩).life == 24
#guard
  let g := resolveStack hortimancerTwoLifelinkers 20
  (namedPermanent g "Unflinching Hortimancer").status.plusOnePlusOne == 2

/-- Ruling 762: if Hortimancer is dealt lethal damage as you gain life, it
dies before its counter arrives. -/
def hortimancerTradesWithBears : Game :=
  let g := addPermanent afterDraw unflinchingHortimancer ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withLifelink g "Unflinching Hortimancer"
  attackWith g #["Unflinching Hortimancer"] #[("Grizzly Bears", "Unflinching Hortimancer")]

#guard (hortimancerTradesWithBears.player ⟨0⟩).life == 22
#guard !hortimancerTradesWithBears.battlefield.any (fun o => o.name == "Unflinching Hortimancer")

/-- Rulings 876 / 877: Titanbones triggers once per lifelink creature and
puts two +1/+1 counters on itself each time. -/
def titanbonesTwoLifelinkers : Game :=
  let g := addPermanent afterDraw titanbonesToweringHeart ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := withLifelink (withLifelink g "Grizzly Bears") "Gray Ogre"
  resolveStack (attackWith g #["Grizzly Bears", "Gray Ogre"]) 20

#guard (namedPermanent titanbonesTwoLifelinkers "Titanbones, Towering Heart").status.plusOnePlusOne == 4

def titanbonesTradesWithWurm : Game :=
  let g := addPermanent afterDraw titanbonesToweringHeart ⟨0⟩ ⟨0⟩
  let g := addPermanent g crawWurm ⟨1⟩ ⟨1⟩
  let g := withLifelink g "Titanbones, Towering Heart"
  attackWith g #["Titanbones, Towering Heart"] #[("Craw Wurm", "Titanbones, Towering Heart")]

#guard !titanbonesTradesWithWurm.battlefield.any (fun o => o.name == "Titanbones, Towering Heart")

/-!
## Germinate Recruits (ruling 755)
-/

/-- Germinate Recruits counts life gained this turn, ignoring life lost: gain
3 and lose 3, and three Cadets are created. -/
def recruitsResolved : Game :=
  let g := (afterDraw.gainLife ⟨0⟩ 3).loseLife ⟨0⟩ 3
  let g := withWhiteMana (addToHand g germinateRecruits ⟨0⟩) ⟨0⟩ 3
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Germinate Recruits").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard (recruitsResolved.player ⟨0⟩).life == 20
#guard (recruitsResolved.battlefield.filter (fun o => o.name == "Cadet")).size == 3

/-!
## Break Under Pressure (rulings 771–773)
-/

/-- Cast Break Under Pressure on Nissa after setting up her board. -/
def breakUnderPressureOn (g : Game) : Game :=
  let g := withBlackMana (addToHand g breakUnderPressure ⟨0⟩) ⟨0⟩ 3
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Break Under Pressure").id (.player ⟨1⟩)
  passBoth (mustApply g ⟨0⟩ .pay)

/-- Ruling 771: creatures and planeswalkers form one group. Nissa controls
Grizzly Bears (mana value 2) and Jace, Reality Sculptor (5); she sacrifices
Jace. You gain 2 life. -/
def breakJaceAndBears : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  breakUnderPressureOn (enterPermanent g jaceRealitySculptor ⟨1⟩)

#guard !breakJaceAndBears.battlefield.any (fun o => o.name == "Jace, Reality Sculptor")
#guard breakJaceAndBears.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard (breakJaceAndBears.player ⟨0⟩).life == 22

/-- Ruling 773: only the player is targeted, so a hexproof creature with the
greatest mana value is sacrificed. Ruling 772: the choice is made as the
spell resolves, after the hexproof Craw Wurm entered. -/
def breakHexproofWurm : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withBlackMana (addToHand g breakUnderPressure ⟨0⟩) ⟨0⟩ 3
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Break Under Pressure").id (.player ⟨1⟩)
  let g := mustApply g ⟨0⟩ .pay
  let g := addPermanent g crawWurm ⟨1⟩ ⟨1⟩
  let g := g.createEffect (.keywordsUntilEot (namedPermanent g "Craw Wurm").id #[Keyword.hexproof])
  passBoth g

#guard !breakHexproofWurm.battlefield.any (fun o => o.name == "Craw Wurm")
#guard breakHexproofWurm.battlefield.any (fun o => o.name == "Grizzly Bears")

/-!
## Tarmogoyf and Multiply by Zero (rulings 776, 797–801)
-/

/-- A 2/2 legendary artifact creature card, for card-type counting. -/
def testArtifactCreature : CardDef :=
  { legendaryCreature "Test Construct" ManaCost.empty #[.construct] 2 2 with
    types := #[.artifact, .creature] }

def goyfOnBattlefield : Game := addPermanent afterDraw tarmogoyf ⟨0⟩ ⟨0⟩

/- Ruling 797: card types are counted, not cards. -/
#guard
  let g := goyfOnBattlefield
  let o := namedPermanent g "Tarmogoyf"
  g.power o == 0 && g.toughness o == 1
#guard
  let g := addToGraveyard goyfOnBattlefield testArtifactCreature ⟨1⟩
  let o := namedPermanent g "Tarmogoyf"
  g.power o == 2 && g.toughness o == 3
#guard
  let g := (List.range 10).foldl (fun g _ => addToGraveyard g testArtifactCreature ⟨1⟩)
    goyfOnBattlefield
  let o := namedPermanent g "Tarmogoyf"
  g.power o == 2 && g.toughness o == 3

/- Ruling 800: legendary and basic are supertypes; a basic land card adds
only the land type. Kindred and battle are card types. -/
#guard
  let g := addToGraveyard (addToGraveyard goyfOnBattlefield forest ⟨0⟩) testArtifactCreature ⟨0⟩
  g.graveyardCardTypeCount == 3

/- Ruling 799: the ability works in every zone. In a graveyard alone,
Tarmogoyf counts itself and is 1/2. -/
#guard
  let g := addToGraveyard afterDraw tarmogoyf ⟨0⟩
  let o := graveyardCard g ⟨0⟩ "Tarmogoyf"
  g.power o == 1 && g.toughness o == 2

/-- Ruling 798: Shock is put into the graveyard before state-based actions,
so the new instant type raises Tarmogoyf's toughness in time. With a
creature card in a graveyard, Tarmogoyf is 1/2; Shock's 2 damage doesn't
kill it because it is then 2/3. -/
def shockedGoyf : Game :=
  let g := addToGraveyard goyfOnBattlefield grizzlyBears ⟨1⟩
  let g := withRedMana (addToHand g shock ⟨0⟩) ⟨0⟩ 1
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Shock").id
    (.permanent (namedPermanent g "Tarmogoyf").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard shockedGoyf.battlefield.any (fun o => o.name == "Tarmogoyf")
#guard shockedGoyf.toughness (namedPermanent shockedGoyf "Tarmogoyf") == 3

/-- Ruling 776: Multiply by Zero's 0/0 overrides Tarmogoyf's ability, but a
+1/+1 counter still applies, so it survives as a 1/1. -/
def zeroedGoyf : Game :=
  let g := addToGraveyard goyfOnBattlefield grizzlyBears ⟨1⟩
  let g := g.recordPutCounters (namedPermanent g "Tarmogoyf").id .plusOnePlusOne 1
  let g := withBlackMana (addToHand g multiplyByZero ⟨0⟩) ⟨0⟩ 2
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Multiply by Zero").id
    (.permanent (namedPermanent g "Tarmogoyf").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard
  let o := namedPermanent zeroedGoyf "Tarmogoyf"
  zeroedGoyf.power o == 1 && zeroedGoyf.toughness o == 1
#guard
  let g := passBoth (skipTo zeroedGoyf .end 80)
  let o := namedPermanent g "Tarmogoyf"
  g.toughness o == 4

/-!
## Violent Echoes (rulings 121 / 790)
-/

def violentEchoesAt (g : Game) (target : String) : Game :=
  let g := withRedMana (addToHand g violentEchoes ⟨0⟩) ⟨0⟩ 4
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Violent Echoes").id
    (.permanent (namedPermanent g target).id)
  passBoth (mustApply g ⟨0⟩ .pay)

/- Ruling 121: damage beyond lethal damage is excess. Grizzly Bears with 1
damage marked needs 1 more, so 5 of the 6 is excess: Empower Jace 5. -/
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let b := namedPermanent g "Grizzly Bears"
  let g := g.dealDamageToPermanent b 1 (source := some (g.snapshot b))
  let g := violentEchoesAt g "Grizzly Bears"
  (jaceTokenOf g).status.loyaltyCounters == 5

/- Ruling 790: for a planeswalker, excess is damage beyond its loyalty.
Jace, Reality Sculptor has 5, so 1 is excess. -/
#guard
  let g := violentEchoesAt (enterPermanent afterDraw jaceRealitySculptor ⟨1⟩)
    "Jace, Reality Sculptor"
  (jaceTokenOf g).status.loyaltyCounters == 1 &&
    !g.battlefield.any (fun o => o.name == "Jace, Reality Sculptor")

/-!
## Heartwood tokens (ruling 793)
-/

/- A Heartwood is a red and green artifact with the Heartwood subtype and
“{T}: Add {R} or {G}.” Soul Tether creates one. -/
#guard
  let g := afterDraw.applyEffect ⟨0⟩ (Effect.createTokens .heartwood 1) #[]
  let o := namedPermanent g "Heartwood"
  o.printed.isToken && o.printed.isArtifact && g.hasSubtype o .heartwood &&
    o.printed.colors == (ColorSet.singleton .red).insert .green &&
    o.printed.manaAbilities == #[.colored .red, .colored .green]
#guard (heartwoodCrafter.prepareFace.bind (·.spellEffect)).map (·.body) ==
  some (Instruction.createTokensFixed .heartwood 1)

/- Ruling 823: the Ajani's Pridemate token has no mana cost. -/
#guard Game.pridemateToken.manaValue == 0

/- Ruling 888: Sculpture is a creature type and Treasure an artifact type. -/
#guard Game.sculptureToken.subtypes == #[.sculpture, .treasure]
#guard !isNoncreatureSubtype "Sculpture" && isNoncreatureSubtype "Treasure"

/-!
## Lands that enter tapped (rulings 808 / 809)
-/

/- Dedicated Commons enters tapped unless you control a planeswalker. -/
#guard (namedPermanent (playLandNamed afterDraw dedicatedCommons) "Dedicated Commons").status.tapped
#guard !(namedPermanent (playLandNamed (afterDraw.empowerJace ⟨0⟩ 1) dedicatedCommons)
  "Dedicated Commons").status.tapped

/- Deserted Beach enters tapped unless you control two or more other lands. -/
#guard
  let g := addPermanent afterDraw plains ⟨0⟩ ⟨0⟩
  (namedPermanent (playLandNamed g desertedBeach) "Deserted Beach").status.tapped
#guard
  let g := addPermanent (addPermanent afterDraw plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩
  !(namedPermanent (playLandNamed g desertedBeach) "Deserted Beach").status.tapped

/-!
## Ghalta (rulings 824–829, 870–874)
-/

/-- A 0/12 wall used to push Ghalta's reduction past its generic mana. -/
def testWall : CardDef :=
  creature "Test Wall" ManaCost.empty #[.wall] 0 12

/-- Cost of Ghalta from hand once it is on the stack (CR 601.2a / 601.2f). -/
def ghaltaCost (g : Game) (card : CardDef) : ManaCost :=
  let g := addToHand g card ⟨0⟩
  let ghalta := handCardNamed g ⟨0⟩ card.name
  let (g, _) := g.move ghalta.id .stack (some ⟨0⟩)
  g.playManaCost ghalta ghalta.printed

/- Ruling 827: Ghalta the Immovable costs {X} less for the greatest
toughness, but never less than {W}. Ruling 829: its mana value stays 9. -/
#guard
  let c := ghaltaCost (addPermanent afterDraw hillGiant ⟨0⟩ ⟨0⟩) ghaltaTheImmovable
  c.manaValue == 6 && c.coloredCount .white == 1
#guard
  let c := ghaltaCost (addPermanent afterDraw testWall ⟨0⟩ ⟨0⟩) ghaltaTheImmovable
  c.manaValue == 1 && c.coloredCount .white == 1
#guard ghaltaTheImmovable.manaValue == 9

/- Rulings 870 / 872: Ghalta the Unstoppable uses the greatest power and
can't go below {G}. -/
#guard
  let c := ghaltaCost (addPermanent afterDraw crawWurm ⟨0⟩ ⟨0⟩) ghaltaTheUnstoppable
  c.manaValue == 3 && c.coloredCount .green == 1
#guard ghaltaTheUnstoppable.manaValue == 9

/-- A 0/5 creature whose power is the number of cards in your hand. -/
def testHandSizer : CardDef :=
  { creature "Test Hand Sizer" ManaCost.empty #[.elemental] 0 5 with
    staticAbilities := #[.powerEqualCardsInHand] }

/-- Chandra holds Ghalta the Unstoppable and three other cards and controls
the hand-sized creature (power 4), then begins casting Ghalta. -/
def ghaltaProposed : Game :=
  let g := emptyHand (addPermanent afterDraw testHandSizer ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g := addToHand (addToHand (addToHand g grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩
  let g := addToHand g ghaltaTheUnstoppable ⟨0⟩
  mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Ghalta the Unstoppable").id)

/- Ruling 874 (and 824 for Ghalta the Immovable): Ghalta moves to the stack
first, so the hand-sized creature has power 3 when the cost is determined. -/
#guard
  let c := (ghaltaProposed.proposedSpell.map (·.cost)).getD ManaCost.empty
  c.manaValue == 6 && c.coloredCount .green == 1

/- Rulings 873 / 826: no player may act until the spell is paid for. -/
#guard !ghaltaProposed.hasPriority ⟨1⟩
#guard !(ghaltaProposed.apply ⟨1⟩ .pass).isOk

/- Rulings 871 / 828: the determined cost stays locked even if the greatest
power changes while paying. -/
#guard
  let o := namedPermanent ghaltaProposed "Test Hand Sizer"
  let g := ghaltaProposed.createEffect (.pump o.id 10 0)
  let g := withGreenMana g ⟨0⟩ 6
  let g := mustApply g ⟨0⟩ .pay
  g.stack.size == 1 && (g.player ⟨0⟩).manaPool.total == 0

/-!
## Blazing Crescendo (rulings 388 / 567 / 568)
-/

def crescendoCast : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := withRedMana (addToHand g realityFractureBlazingCrescendo ⟨0⟩) ⟨0⟩ 2
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Blazing Crescendo").id
    (.permanent (namedPermanent g "Grizzly Bears").id)
  mustApply g ⟨0⟩ .pay

/- Rulings 567 / 568: with its target gone, the spell doesn't resolve and no
card is exiled. -/
#guard
  let bears := namedPermanent crescendoCast "Grizzly Bears"
  let (g, _) := crescendoCast.move bears.id (.graveyard ⟨0⟩) none
  let g := passBoth g
  !g.objects.any (fun o => o.zone == .exile && o.name == "Mountain") &&
    (g.player ⟨0⟩).library.size == (crescendoCast.player ⟨0⟩).library.size

/-- Ruling 388: an exiled land is played with the normal timing rules — only
in a main phase with an empty stack. -/
def crescendoResolved : Game := passBoth crescendoCast

#guard crescendoResolved.power (namedPermanent crescendoResolved "Grizzly Bears") == 5
#guard
  let mtn := crescendoResolved.objects.find? (fun o => o.zone == .exile && o.name == "Mountain")
  match mtn with
  | some m =>
    let g := crescendoResolved
    g.apply ⟨0⟩ (.playLand m.id) |>.isOk
  | none => false
#guard
  let g := skipTo crescendoResolved .beginningOfCombat 80
  match g.objects.find? (fun o => o.zone == .exile && o.name == "Mountain") with
  | some m => !(g.apply ⟨0⟩ (.playLand m.id)).isOk
  | none => false

/-!
## Split second (rulings 837–841)
-/

/-- Chandra controls Samut and casts Shock at Nissa. Nissa holds Lightning
Bolt and red mana. -/
def samutShock : Game :=
  let g := addPermanent afterDraw samutTyrantOfNaktamun ⟨0⟩ ⟨0⟩
  let g := addPermanent g mountain ⟨1⟩ ⟨1⟩
  let g := withRedMana (addToHand g lightningBolt ⟨1⟩) ⟨1⟩ 1
  let g := withRedMana (addToHand g shock ⟨0⟩) ⟨0⟩ 1
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Shock").id (.player ⟨1⟩)
  mustApply (mustApply g ⟨0⟩ .pay) ⟨0⟩ .pass

#guard samutShock.splitSecondOnStack
#guard samutShock.hasPriority ⟨1⟩
/- Ruling 837: Nissa still gets priority but can't cast Lightning Bolt. She
may still activate a mana ability. -/
#guard rejects samutShock ⟨1⟩ (.cast (handCardNamed samutShock ⟨1⟩ "Lightning Bolt").id)
  "split second"
#guard (samutShock.apply ⟨1⟩ (.tapForMana (namedPermanent samutShock "Mountain").id
  (.colored .red))).isOk

/- Ruling 838: split second doesn't stop triggered abilities. Guttersnipe
still triggers when Shock is cast. -/
#guard
  let g := addPermanent afterDraw samutTyrantOfNaktamun ⟨0⟩ ⟨0⟩
  let g := addPermanent g guttersnipe ⟨0⟩ ⟨0⟩
  let g := withRedMana (addToHand g shock ⟨0⟩) ⟨0⟩ 1
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Shock").id (.player ⟨1⟩)
  let g := mustApply g ⟨0⟩ .pay
  g.stack.size == 2 && g.splitSecondOnStack &&
    (resolveStack g 20 |>.player ⟨1⟩).life == 16

/- Ruling 839: a spell can't be cast as part of a resolving ability while a
spell with split second is on the stack. -/
#guard
  let g := addToHand (emptyHand samutShock ⟨0⟩) lightningBolt ⟨0⟩
  let bolt := handCardNamed g ⟨0⟩ "Lightning Bolt"
  let g := g.castAsPartOfResolution ⟨0⟩ bolt.id
  (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Lightning Bolt") &&
    g.stack.size == 1
#guard
  let g := addToHand (emptyHand afterDraw ⟨0⟩) lightningBolt ⟨0⟩
  let bolt := handCardNamed g ⟨0⟩ "Lightning Bolt"
  let g := g.castAsPartOfResolution ⟨0⟩ bolt.id
  g.stack.size == 1 && !(g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Lightning Bolt")

/-- Ruling 841: once Shock resolves, Nissa may cast spells again. -/
def samutShockResolved : Game := mustApply samutShock ⟨1⟩ .pass

#guard !samutShockResolved.splitSecondOnStack
#guard (samutShockResolved.player ⟨1⟩).life == 18
#guard
  let g := mustApply samutShockResolved ⟨0⟩ .pass
  (g.apply ⟨1⟩ (.cast (handCardNamed g ⟨1⟩ "Lightning Bolt").id)).isOk

/-- Ruling 840: an ability already on the stack still resolves after a split
second spell is cast in response. -/
def samutOverJace : Game :=
  let g := addPermanent (afterDraw.empowerJace ⟨0⟩ 3) samutTyrantOfNaktamun ⟨0⟩ ⟨0⟩
  let g := withRedMana (addToHand g shock ⟨0⟩) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate (jaceTokenOf g).id 1)
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Shock").id (.player ⟨1⟩)
  mustApply g ⟨0⟩ .pay

#guard samutOverJace.stack.size == 2
#guard
  let g := resolveStack samutOverJace 20
  (g.player ⟨1⟩).life == 18 &&
    (g.player ⟨0⟩).hand.size == (samutOverJace.player ⟨0⟩).hand.size + 1

/-!
## Karn, Argent Defender (rulings 890–893)
-/

def withKarn : Game := addPermanent afterDraw karnArgentDefender ⟨0⟩ ⟨0⟩

/-- Ruling 892: a creature entering doesn't cause abilities to trigger, so
Mindseeker Oculus's empower trigger never happens. -/
def oculusUnderKarn : Game :=
  passBoth ((enterPermanent withKarn mindseekerOculus ⟨0⟩).receivePriority ⟨0⟩)

#guard (oculusUnderKarn.jacePlaneswalkerTokens ⟨0⟩).isEmpty

/- Ruling 890: replacement effects still apply. The Angel enters prepared,
and a planeswalker enters with loyalty. -/
#guard
  let g := enterPermanent withKarn blossomBlessedAngel ⟨0⟩
  (namedPermanent g "Blossom-Blessed Angel").status.prepared
#guard
  let g := enterPermanent withKarn jaceRealitySculptor ⟨0⟩
  (namedPermanent g "Jace, Reality Sculptor").status.loyaltyCounters == 5

/- Ruling 891: Karn entering doesn't trigger Mentor of the Meek either. -/
#guard
  let g := addPermanent afterDraw mentorOfTheMeek ⟨0⟩ ⟨0⟩
  let g := enterPermanent g karnArgentDefender ⟨0⟩
  g.waitingTriggers.isEmpty
#guard
  let g := addPermanent afterDraw mentorOfTheMeek ⟨0⟩ ⟨0⟩
  let g := enterPermanent g grizzlyBears ⟨0⟩
  !g.waitingTriggers.isEmpty

/-- Ruling 893: a land that is neither an artifact nor a creature still
causes landfall, but an artifact land doesn't. -/
def testArtifactLand : CardDef :=
  { name := "Test Artifact Land", types := #[.artifact, .land] }

#guard
  let g := addPermanent withKarn avatarOfBurgeoningEchoes ⟨0⟩ ⟨0⟩
  let g := playLandNamed g forest
  g.waitingTriggers.size + g.stack.size == 1
#guard
  let g := addPermanent withKarn avatarOfBurgeoningEchoes ⟨0⟩ ⟨0⟩
  let g := playLandNamed g testArtifactLand
  g.waitingTriggers.isEmpty && g.stack.isEmpty

end Mtg.Engine.FraRulingTests.Part2

-- Merged from FraOracleTests3.lean
/-
# Engine behavior for Reality Fracture (FRA) judge rulings (part 3)

Inventory of every FRA judge ruling. Each id is in exactly one list:

- `fraEngineCheckedIds`: checked against game states in the other
  `Mtg.Engine.FraOracleTests*` and `Mtg.Engine.FraCardTests*` modules.
  Rulings that need a card from another set (745, 757, 884) parse it locally
  in `Mtg.Engine.FraOracleTests8`.
- `fraSharedCheckedIds`: comments shared with HOB/HOC or MSH cards, whose
  behavior those suites check. The FRA cards that repeat them are not
  modeled further.

Catalog-to-ruling card-name coverage and full FRA prepare-face completeness are
verified natively in `Mtg/OracleRoundtrip.lean`.
-/

namespace Mtg.Engine.FraRulingTests.Part3
open Mtg.Engine

def fraEngineCheckedIds : List Nat := [
  32, 33, 37, 121, 388, 567, 568, 729, 730, 731, 732, 733, 734, 735, 736,
  737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751,
  752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766,
  767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781,
  782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796,
  797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811,
  812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826,
  827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841,
  842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856,
  857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871,
  872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886,
  887, 888, 889, 890, 891, 892, 893]

def fraSharedCheckedIds : List Nat := [153, 314, 403, 405, 413, 416]

/-- Every FRA ruling id is in exactly one inventory list. -/
def fraInventoryOk : Bool :=
  let all := fraEngineCheckedIds ++ fraSharedCheckedIds
  all.length == uniqueFraOracleRulingCount && all.eraseDups.length == all.length &&
    uniqueFraOracleRulings.all (fun r => all.contains r.id)

#guard fraInventoryOk

/- Shared rulings also apply to a HOB/HOC or MSH card, whose suite checks
them. -/
#guard fraSharedCheckedIds.all (fun i =>
  uniqueOracleRulings.any (fun r =>
    r.id == i && r.sets.any (· == "fra") && r.sets.any (· != "fra")))


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (778, "it will not be put into its owner's graveyard"),
  (732, "create a blue Jace planeswalker token with 0 loyalty"),
  (779, "Only one loyalty ability of each planeswalker"),
  (766, "only one loyalty ability of each permanent"),
  (856, "Loyalty abilities can't be mana abilities"),
  (862, "Loyalty abilities can't be mana abilities"),
  (731, "you'll choose one of those tokens"),
  (733, "nontoken Jace planeswalkers"),
  (734, "You won't empower Jace"),
  (735, "only with their base characteristics"),
  (736, "this does not apply to copies of prepare spells"),
  (737, "associated copy of its prepare spell in exile ceases to exist"),
  (738, "creature card in every zone"),
  (739, "Being prepared isn't a copiable value"),
  (740, "it will still be prepared"),
  (741, "ignores copy exceptions"),
  (742, "That copy remains in exile"),
  (743, "won't cause it to become prepared a second time"),
  (744, "Only the current controller"),
  (746, "it won't stop being prepared"),
  (747, "A creature without a prepare spell can't become prepared"),
  (748, "isn't casting it for an alternative cost"),
  (749, "the associated permanent will still not be prepared"),
  (754, "without having been cast"),
  (33, "before any other player can take any actions"),
  (753, "mana value of the spell is determined only by its mana cost"),
  (32, "will always be exiled afterward"),
  (752, "exile this card instead of putting it anywhere else"),
  (37, "you can cast a sorcery using flashback only when"),
  (761, "trigger once for each of those creatures"),
  (762, "won't receive a counter from its ability in time"),
  (877, "trigger once for each of those creatures"),
  (876, "won't receive a counter from his ability in time"),
  (755, "without taking into account any life you lost"),
  (771, "as one group"),
  (772, "determined as Break Under Pressure resolves"),
  (773, "targets only the opponent"),
  (797, "counts card types, not cards"),
  (800, "Legendary, basic, and snow are supertypes"),
  (801, "kindred"),
  (799, "works in all zones"),
  (798, "put into its owner's graveyard before state-based actions"),
  (776, "overrides any other effect that sets a creature's base power"),
  (121, "damage already marked on the creature is taken into account"),
  (790, "in excess of the planeswalker's loyalty"),
  (793, "artifact subtype Heartwood"),
  (823, "Its mana value is 0"),
  (888, "Sculpture is a creature type"),
  (808, "that planeswalker isn't considered"),
  (809, "those other lands are not counted"),
  (827, "can't reduce the total cost to cast the spell below {W}"),
  (829, "mana value doesn't change"),
  (870, "below {G}"),
  (872, "mana value doesn't change"),
  (874, "The first step of casting a spell is to move it to the stack"),
  (824, "The first step of casting a spell is to move it to the stack"),
  (873, "no player may take actions until the spell has been paid for"),
  (826, "no player may take actions until the spell has been paid for"),
  (871, "the cost to cast Ghalta remains what you previously determined"),
  (828, "the cost to cast Ghalta remains what you previously determined"),
  (567, "No card will be exiled"),
  (568, "No card will be exiled"),
  (388, "you may play it only during your main phase"),
  (837, "limited to mana abilities"),
  (838, "Split second doesn't stop triggered abilities"),
  (839, "that spell can't be cast if a spell with split second is on the stack"),
  (841, "players may again cast spells"),
  (840, "won't affect spells and abilities that are already on the stack"),
  (892, "Look at the permanent as it exists on the battlefield"),
  (890, "Replacement effects"),
  (891, "neither one will cause triggered abilities to trigger"),
  (893, "If an artifact land or creature land you control enters")
] == none

end Mtg.Engine.FraRulingTests.Part3
end
