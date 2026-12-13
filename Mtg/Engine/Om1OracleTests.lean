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

#guard uniqueOracleRulingCount == 6654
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

#guard uniqueOracleRulingCount == 6654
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
