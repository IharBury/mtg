import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ThroughTheOmenpaths
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures

/-!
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

namespace Mtg.Engine.Om1RulingTests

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

#guard (om1Ruling 5056).comment.contains "Enweb represents an alternative cost"
#guard (om1Ruling 5079).comment.contains "tap a creature with a mana ability to pay part of the spell's enweb cost"
#guard (om1Ruling 5094).comment.contains "You must follow all normal timing rules when casting a spell with enweb"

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

#guard (om1Ruling 5052).comment.contains "\"Harnessed\" is a designation that the permanent has once an ability instructs you to harness it"
#guard (om1Ruling 5055).comment.contains "Being harnessed isn't copiable"
#guard (om1Ruling 5087).comment.contains "Until it is harnessed, The Terminus of Return doesn't have the ability listed after the word \"origin\""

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

#guard (om1Ruling 5057).comment.contains "Fleem's cost-reduction ability doesn't itself allow you to cast any spells from your graveyard"
#guard (om1Ruling 5058).comment.contains "Fleem's cost-reduction ability reduces only the generic mana component"
#guard (om1Ruling 5091).comment.contains "You can play Exclusive Nightclub using its mayhem ability only if you have available land plays"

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

#guard (om1Ruling 5054).comment.contains "Bayo's last ability triggers without requiring a target"
#guard (om1Ruling 5073).comment.contains "Once Bayo leaves the battlefield, you have until the end of the current step"
#guard (om1Ruling 5090).comment.contains "You can keep unspent red mana indefinitely while Bayo is under your control"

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

#guard (om1Ruling 5063).comment.contains "If multiple effects modify your hand size, apply them in timestamp order"
#guard (om1Ruling 5082).comment.contains "The number of cards you ultimately draw may be affected by replacement effects"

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

#guard (om1Ruling 5053).comment.contains "Egrix lets you look at the top card of your library whenever you want"
#guard (om1Ruling 5072).comment.contains "Olx lets you look at the top card of your library whenever you want"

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

#guard (om1Ruling 5066).comment.contains "If, while you control Arachnomania, you also control a legendary Spider permanent and a single legendary non-Spider permanent"
#guard (om1Ruling 5067).comment.contains "the legend rule applies to only the non-Spider permanents"
#guard (om1Ruling 5074).comment.contains "Once you choose to copy a spell with Arachnomania's last ability, that ability won't trigger again"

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

#guard (om1Ruling 5088).comment.contains "While Kraza is on the battlefield, spells and abilities can still be the target"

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

#guard (om1Ruling 5068).comment.contains "Lavabrink Repels the Magmaloth's first chapter ability affects all creatures until your next turn"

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

end Mtg.Engine.Om1RulingTests
