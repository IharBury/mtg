import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from SlzOracleTests.lean
/-!
# Secret Lair Drop: The Zeta Set (SLZ) Oracle rulings table invariants

Every official Gatherer judge ruling for *Secret Lair Drop: The Zeta Set* (SLZ)
is recorded in `uniqueOracleRulings`. Full SLZ catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SLZ rulings live in `Mtg.Engine.SlzOracleTests2`,
`Mtg.Engine.SlzOracleTests3`, `Mtg.Engine.SlzOracleTests4`, and
`Mtg.Engine.Tests.TheZetaSet`.
-/

namespace Mtg.Engine.SlzRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueSlzOracleRulingCount == 261
#guard uniqueSlzOracleRulings.all (fun r => (slzRuling r.id).id == r.id)
#guard uniqueSlzOracleRulings.all (fun r => r.sets.any (· == "slz"))
#guard (uniqueSlzOracleRulings.filter (fun r => r.id ≥ 2322)).size == 196

end Mtg.Engine.SlzRulingTests.Part1

-- Merged from SlzOracleTests2.lean
/-
# Engine behavior for Secret Lair Drop: The Zeta Set (SLZ) judge rulings (part 2)

Live `Game` checks for official Gatherer Oracle rulings on White, Blue, and Black SLZ cards:
- `All That Glitters` (`2322–2324`), `Eerie Interlude` (`2325–2326`), `Generous Gift` (`2327`),
  `Land Tax` (`2328–2330`), `White Sun's Zenith` (`2331`)
- `Clone` (`2332–2338`), `Dig Through Time` / `Delve` (`2339–2341`), `Ghostly Flicker` (`2342`),
  `High Tide` (`2343–2344`), `Imprisoned in the Moon` (`2345–2349`), `Laboratory Maniac` (`2350–2351`),
  `Mental Misstep` (`2352–2353`), `Mulldrifter` (`2354`), `Narcomoeba` (`2355–2356`),
  `An Offer You Can't Refuse` (`2357–2358`), `Power Sink` (`2359–2361`),
  `Quicksilver Elemental` (`2362–2369`), `Thought Scour` (`2370–2371`)
- `Animate Dead` (`2372–2376`), `Cauldron Familiar` (`2377–2379`), `Cruel Reality` (`2380–2381`),
  `Cut Down` (`2382`), `Doomsday` (`2383–2384`), `Feed the Swarm` (`2385–2387`),
  `Go for the Throat` (`2388`), `Gray Merchant of Asphodel` (`2389–2391`),
  `Hypnotic Specter` (`2392`), `Imp's Mischief` (`2393–2402`), `Mortuary` (`2403`),
  `Sengir Vampire` (`2404–2406`), `Unearth` (`2407`), `Vito, Thorn of the Dusk Rose` (`2408–2411`)
-/

namespace Mtg.Engine.SlzRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def slzMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2322–2331 — White SLZ cards (`All That Glitters`, `Generous Gift`, `Land Tax`, `White Sun's Zenith`) -/

#guard (slzRuling 2322).comment.contains "at least +1/+1"
#guard (slzRuling 2323).comment.contains "counted only once"
#guard (slzRuling 2324).comment.contains "still control Auras"
#guard (slzRuling 2325).comment.contains "put into their owners' graveyards"
#guard (slzRuling 2326).comment.contains "front face up"
#guard (slzRuling 2327).comment.contains "indestructible"
#guard (slzRuling 2328).comment.contains "supertype basic"
#guard (slzRuling 2329).comment.contains "intervening 'if' clause"
#guard (slzRuling 2330).comment.contains "shuffle your library"
#guard (slzRuling 2331).comment.contains "go to the graveyard rather than"

/- Rulings 2322–2324: All That Glitters counts itself (+1/+1) and counts an artifact
enchantment only once; enchanting an opponent's creature still counts controller's
artifacts/enchantments. -/
#guard
  let artEnch := fromOracle ["Test ArtEnch", "{1}", "Artifact Enchantment"]
  let g0 := addPermanent (addPermanent slzMain grizzlyBears ⟨0⟩ ⟨0⟩) artEnch ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := addAttachedAura g0 allThatGlitters bear ⟨0⟩ ⟨0⟩
  let b1 := namedPermanent g1 "Grizzly Bears"
  -- All That Glitters (enchantment) + Test ArtEnch (counted once) = +2/+2 -> 4/4
  g1.power b1 == 4 && g1.toughness b1 == 4

/- Ruling 2327: Generous Gift destroying an indestructible target still gives its controller a 3/3 Elephant. -/
#guard
  let indCre := fromOracle ["Indestructo", "{1}", "Creature — Bear", "2/2", "Indestructible"]
  let g0 := addPermanent (addToHand (withWhiteMana slzMain ⟨0⟩ 3) generousGift ⟨0⟩) indCre ⟨1⟩ ⟨1⟩
  let ind := namedPermanent g0 "Indestructo"
  let gg := handCardNamed g0 ⟨0⟩ "Generous Gift"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ gg.id (.permanent ind.id)) ⟨0⟩ .pay) 20
  onBattlefield g1 "Indestructo" &&
    (g1.permanentsOf ⟨1⟩).any (fun o => g1.hasSubtype o .elephant && o.printed.isToken && g1.power o == 3)

/- Rulings 2328–2330: Land Tax intervening-if does not trigger when P0 has ≥ opponent's lands;
triggers on upkeep when opponent controls more lands, letting P0 search up to 3 basic lands. -/
#guard
  let advanceToP0Upkeep (g : Game) : Game :=
    let g1 := skipTo g .upkeep 60
    skipTo (skipTo g1 .precombatMain 60) .upkeep 60
  let gNoTrig := addPermanent (addPermanent (addPermanent slzMain landTax ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨1⟩ ⟨1⟩
  let gUp0 := advanceToP0Upkeep gNoTrig
  let noTrigOk := gUp0.activePlayer == ⟨0⟩ && gUp0.stack.isEmpty
  -- Opponent controls 2 lands vs P0's 0 lands: Land Tax triggers at P0's upkeep
  let gTrig := addToLibraryTop (addToLibraryTop
    (addPermanent (addPermanent (addPermanent slzMain landTax ⟨0⟩ ⟨0⟩) island ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩)
    plains ⟨0⟩) plains ⟨0⟩
  let gUp1 := advanceToP0Upkeep gTrig
  let trigOk := gUp1.activePlayer == ⟨0⟩ &&
    gUp1.stack.any (fun se => (gUp1.findObject? se.objectId).any (·.name == "Land Tax's ability"))
  noTrigOk && trigOk

/-! ## 2332–2371 — Blue SLZ cards (`Dig Through Time`, `High Tide`, `Imprisoned in the Moon`, `Laboratory Maniac`, `Mental Misstep`, `Mulldrifter`, `Narcomoeba`, `Power Sink`, `Quicksilver Elemental`) -/

#guard (slzRuling 2332).comment.contains "doesn't target"
#guard (slzRuling 2333).comment.contains "printed on the original creature"
#guard (slzRuling 2334).comment.contains "token"
#guard (slzRuling 2335).comment.contains "copying something else"
#guard (slzRuling 2336).comment.contains "enters abilities"
#guard (slzRuling 2337).comment.contains "already on the battlefield"
#guard (slzRuling 2338).comment.contains "0/0 Shapeshifter"
#guard (slzRuling 2339).comment.contains "mana value is 8"
#guard (slzRuling 2340).comment.contains "generic mana"
#guard (slzRuling 2341).comment.contains "flashback"
#guard (slzRuling 2342).comment.contains "different card types"
#guard (slzRuling 2343).comment.contains "land type Island"
#guard (slzRuling 2344).comment.contains "entered the battlefield after High Tide"
#guard (slzRuling 2345).comment.contains "lose all abilities"
#guard (slzRuling 2346).comment.contains "continue to be legendary"
#guard (slzRuling 2347).comment.contains "only for {C}"
#guard (slzRuling 2348).comment.contains "loyalty ability"
#guard (slzRuling 2349).comment.contains "illegally attached"
#guard (slzRuling 2350).comment.contains "won't lose"
#guard (slzRuling 2351).comment.contains "immediately over"
#guard (slzRuling 2352).comment.contains "value chosen for it"
#guard (slzRuling 2353).comment.contains "mana value is 1"
#guard (slzRuling 2354).comment.contains "evoke triggered ability"
#guard (slzRuling 2355).comment.contains "put into your graveyard"
#guard (slzRuling 2356).comment.contains "removed from your graveyard"
#guard (slzRuling 2357).comment.contains "no Treasure tokens"
#guard (slzRuling 2358).comment.contains "still create two Treasure tokens"
#guard (slzRuling 2359).comment.contains "separate expenditure"
#guard (slzRuling 2360).comment.contains "not \"tapped for mana\""
#guard (slzRuling 2361).comment.contains "mana abilities"
#guard (slzRuling 2362).comment.contains "Morph"
#guard (slzRuling 2363).comment.contains "once a turn"
#guard (slzRuling 2364).comment.contains "multiple creatures"
#guard (slzRuling 2365).comment.contains "only activated abilities"
#guard (slzRuling 2366).comment.contains "don't control"
#guard (slzRuling 2367).comment.contains "this permanent"
#guard (slzRuling 2368).comment.contains "unattach"
#guard (slzRuling 2369).comment.contains "colon"
#guard (slzRuling 2370).comment.contains "won't draw a card"
#guard (slzRuling 2371).comment.contains "top two cards"

/- Rulings 2339–2341 (Delve — `Dig Through Time`):
Exiling cards from graveyard pays generic mana {1} each, cannot exile more than
the generic mana cost (6), and does not change the spell's mana value (8). -/
#guard
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard
    (addToGraveyard (addToGraveyard (addToHand (withBlueMana slzMain ⟨0⟩ 2)
      digThroughTime ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩)
      mountain ⟨0⟩) mountain ⟨0⟩
  let dtt := handCardNamed g0 ⟨0⟩ "Dig Through Time"
  let gyIds := (g0.player ⟨0⟩).graveyard
  let g1 := mustApply g0 ⟨0⟩ (.cast dtt.id)
  -- Delve prompt asks to choose up to 6 cards from graveyard to exile
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents gyIds)
  let stackSpell := g2.findObject? (g2.proposedSpell.get!.spellId) |>.get!
  let mvStill8 := g2.objectManaValue stackSpell == 8
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  mvStill8 && handSize g3 ⟨0⟩ == 2 && (g3.zoneObjects .exile).size == 6

/- Rulings 2343–2344 (`High Tide`):
CR 605.1b triggered mana ability adds extra {U} whenever ANY player taps any Island
(including an Island that enters after High Tide resolved), without using the stack! -/
#guard
  let g0 := addToHand (addToHand (withBlueMana slzMain ⟨0⟩ 1) highTide ⟨0⟩) island ⟨0⟩
  let ht := handCardNamed g0 ⟨0⟩ "High Tide"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ht.id)) ⟨0⟩ .pay) 20
  let isl := handCardNamed g1 ⟨0⟩ "Island"
  let g2 := mustApply g1 ⟨0⟩ (.playLand isl.id)
  let islPerm := namedPermanent g2 "Island"
  let g3 := mustApply g2 ⟨0⟩ (.tapForMana islPerm.id (.colored .blue))
  -- Tapping Island added {U} + {U} = 2 blue mana immediately, stack stayed empty
  (g3.player ⟨0⟩).manaPool.get (.colored .blue) == 2 && g3.stack.isEmpty

/- Rulings 2345–2347 (`Imprisoned in the Moon`):
Enchanted permanent becomes a colorless land with "{T}: Add {C}" and loses all other
card types and abilities while retaining its supertypes (legendary) and land subtypes. -/
#guard
  let g0 := addPermanent (addPermanent slzMain garthOneEye ⟨0⟩ ⟨0⟩) plains ⟨1⟩ ⟨1⟩
  let garth := namedPermanent g0 "Garth One-Eye"
  let pl := namedPermanent g0 "Plains"
  let g1 := addAttachedAura (addAttachedAura g0 imprisonedInTheMoon garth ⟨0⟩ ⟨0⟩)
    imprisonedInTheMoon pl ⟨0⟩ ⟨0⟩
  let garth' := namedPermanent g1 "Garth One-Eye"
  let pl' := namedPermanent g1 "Plains"
  -- Garth is a legendary colorless land (not a creature) with only {T}: Add {C}
  let garthOk := g1.isLand garth' && !g1.isCreature garth' &&
    g1.hasSupertype garth' .legendary && (g1.colors garth').isColorless
  -- Plains retains subtype Plains, loses {T}: Add {W}, and can tap for {C}
  let plOk := g1.hasSubtype pl' .plains &&
    (g1.manaAbilityDefs pl').any (fun d => d.output == .fixed #[.colorless]) &&
    !(g1.manaAbilityDefs pl').any (fun d => d.output == .fixed #[.colored .white])
  garthOk && plOk

/- Rulings 2350–2351 (`Laboratory Maniac`):
Drawing from an empty library with Laboratory Maniac wins the game instead of losing;
if you can't win the game, the draw is still replaced so you don't lose either. -/
#guard
  let gEmpty := emptyLibrary (addPermanent slzMain laboratoryManiac ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gWin := gEmpty.draw ⟨0⟩ 1
  let wonOk := gWin.over && gWin.result == some (.won ⟨0⟩)
  -- With a "can't win the game" static active, draw is still replaced and player does not lose!
  let noWinEnch := fromOracle ["Platinum Angel Test", "{7}", "Artifact Creature — Angel", "4/4",
    "You can't lose the game and your opponents can't win the game."]
  let gCantWin := addPermanent gEmpty noWinEnch ⟨1⟩ ⟨1⟩
  let gAfter := Idle.settle (gCantWin.draw ⟨0⟩ 1) 10
  let noLoseOk := !gAfter.over && gAfter.stillInGame ⟨0⟩
  wonOk && noLoseOk

/- Rulings 2352–2353 (`Mental Misstep`):
Phyrexian {U/P} can be paid with 2 life; Mental Misstep has mana value 1 regardless. -/
#guard
  mentalMisstep.manaValue == 1 &&
    let g0 := addToHand (addToHand (withRedMana slzMain ⟨0⟩ 1) shock ⟨0⟩) mentalMisstep ⟨1⟩
    let sh := handCardNamed g0 ⟨0⟩ "Shock"
    let mm := handCardNamed g0 ⟨1⟩ "Mental Misstep"
    let g1 := mustApply (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
    let shStack := g1.stack.back!.objectId
    let g2 := mustApply (proposeTargeted g1 ⟨1⟩ mm.id (.card shStack)) ⟨1⟩ .accept
    let g3 := Idle.settle (mustApply g2 ⟨1⟩ .pay) 20
    (g3.player ⟨1⟩).life == 18 && inGraveyard g3 ⟨0⟩ "Shock"

/- Rulings 2355–2356 (`Narcomoeba`):
Milling Narcomoeba from library to graveyard triggers its optional return to battlefield. -/
#guard
  let g0 := addToLibraryTop slzMain narcomoeba ⟨0⟩
  let g1 := passBoth ((g0.mill ⟨0⟩ 1).receivePriority ⟨0⟩)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 20
  onBattlefield g2 "Narcomoeba"

/- Rulings 2364–2367 (`Quicksilver Elemental`):
Copies activated abilities of any creature (including opponent's), treats self-name as
Quicksilver Elemental, and lets controller spend {U} as any color to activate its abilities. -/
#guard
  let redPumper := fromOracle ["Red Pumper", "{R}", "Creature — Goblin", "1/1", "{R}: Red Pumper gets +2/+0 until end of turn."]
  let g0 := addPermanent (addPermanent (withBlueMana slzMain ⟨0⟩ 3) quicksilverElemental ⟨0⟩ ⟨0⟩) redPumper ⟨1⟩ ⟨1⟩
  let qe := namedPermanent g0 "Quicksilver Elemental"
  let rp := namedPermanent g0 "Red Pumper"
  -- Activate Quicksilver Elemental's {U}: gain all activated abilities of target creature
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate qe.id 0)) ⟨0⟩ (.target (.permanent rp.id))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 20
  let qe2 := namedPermanent g2 "Quicksilver Elemental"
  -- Now Quicksilver Elemental has the copied {R}: gets +2/+0 ability and can pay {R} with {U}!
  let hasCopied := (g2.activatedAbilitiesOf qe2).size == 2
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate qe2.id 1)) ⟨0⟩ .pay) 20
  let qe3 := namedPermanent g3 "Quicksilver Elemental"
  hasCopied && g3.power qe3 == 5 && g3.toughness qe3 == 4

/- CR 609.4b / 107.4c / 107.4e (`Quicksilver Elemental`):
Blue mana may pay copied `{R/G}` hybrid and `{2/R}` twobrid (for 1 `{U}`) costs both from
the mana pool and via untapped Islands (`ManaSolver`), while `{W}` alone cannot pay `{2/R}`
(though `{W}{W}` can) and `{U}` still cannot pay `{C}`. -/
#guard
  let hybridDonor := fromOracle [
    "Hybrid Twobrid Donor", "{2}", "Creature — Horror", "2/2",
    "{5}{R/G}{R/G}: Hybrid Twobrid Donor gets +3/+0 until end of turn.",
    "{2/R}: Hybrid Twobrid Donor gets +1/+0 until end of turn.",
    "{C}: Hybrid Twobrid Donor gets +0/+1 until end of turn."
  ]
  let g0 := addPermanent (addPermanent (withBlueMana slzMain ⟨0⟩ 1) quicksilverElemental ⟨0⟩ ⟨0⟩)
    hybridDonor ⟨1⟩ ⟨1⟩
  let qe := namedPermanent g0 "Quicksilver Elemental"
  let donor := namedPermanent g0 "Hybrid Twobrid Donor"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate qe.id 0)) ⟨0⟩ (.target (.permanent donor.id))
  let gCopied := Idle.settle (mustApply g1 ⟨0⟩ .pay) 20
  let qeC := namedPermanent gCopied "Quicksilver Elemental"
  let abs := gCopied.activatedAbilitiesOf qeC
  let abHybrid := abs[1]!
  let abTwobrid := abs[2]!
  let abColorless := abs[3]!
  -- 1. Pay {5}{R/G}{R/G} using 7 {U} from pool, AND verify ManaSolver sees 7 untapped Islands as payable!
  let g7U := withBlueMana gCopied ⟨0⟩ 7
  let gHybPaid := Idle.settle (mustApply (mustApply g7U ⟨0⟩ (.activate qeC.id 1)) ⟨0⟩ .pay) 20
  let hybridPoolOk := gHybPaid.power (namedPermanent gHybPaid "Quicksilver Elemental") == 6
  let g7Isl := (List.range 7).foldl (fun acc _ => addPermanent acc island ⟨0⟩ ⟨0⟩) gCopied
  let hybridSolverOk := g7Isl.canPayAbilityCostFromSources ⟨0⟩ qeC abHybrid abHybrid.cost.mana
  -- 2. Pay {2/R} using a SINGLE {U} (pool + 1 Island solver); 1 {W} fails, {W}{W} succeeds!
  let g1U := withBlueMana gCopied ⟨0⟩ 1
  let gTbU := Idle.settle (mustApply (mustApply g1U ⟨0⟩ (.activate qeC.id 2)) ⟨0⟩ .pay) 20
  let twobridBlueOk := gTbU.power (namedPermanent gTbU "Quicksilver Elemental") == 4
  let g1Isl := addPermanent gCopied island ⟨0⟩ ⟨0⟩
  let twobridSolverBlueOk := g1Isl.canPayAbilityCostFromSources ⟨0⟩ qeC abTwobrid abTwobrid.cost.mana
  let g1W := withWhiteMana gCopied ⟨0⟩ 1
  let gTb1W := Idle.settle (mustApply (mustApply g1W ⟨0⟩ (.activate qeC.id 2)) ⟨0⟩ .pay) 10
  let twobrid1WReverses := gTb1W.power (namedPermanent gTb1W "Quicksilver Elemental") == 3
  let g2W := withWhiteMana gCopied ⟨0⟩ 2
  let gTb2W := Idle.settle (mustApply (mustApply g2W ⟨0⟩ (.activate qeC.id 2)) ⟨0⟩ .pay) 20
  let twobrid2WOk := gTb2W.power (namedPermanent gTb2W "Quicksilver Elemental") == 4
  -- 3. {U} CANNOT pay {C} (CR 107.4c) — neither from pool nor via Islands!
  let gCReverses := Idle.settle (mustApply (mustApply g1U ⟨0⟩ (.activate qeC.id 3)) ⟨0⟩ .pay) 10
  let colorlessRejected :=
    gCReverses.toughness (namedPermanent gCReverses "Quicksilver Elemental") == 4 &&
    !g1Isl.canPayAbilityCostFromSources ⟨0⟩ qeC abColorless abColorless.cost.mana
  hybridPoolOk && hybridSolverOk && twobridBlueOk && twobridSolverBlueOk &&
    twobrid1WReverses && twobrid2WOk && colorlessRejected

/-! ## 2372–2411 — Black SLZ cards (`Animate Dead`, `Cruel Reality`, `Cut Down`, `Doomsday`, `Imp's Mischief`, `Sengir Vampire`, `Vito`) -/

#guard (slzRuling 2372).comment.contains "target a creature card in a graveyard"
#guard (slzRuling 2373).comment.contains "isn't on the battlefield"
#guard (slzRuling 2374).comment.contains "shroud"
#guard (slzRuling 2375).comment.contains "protection from black"
#guard (slzRuling 2376).comment.contains "can't be attached to anything other than it"
#guard (slzRuling 2377).comment.contains "in your graveyard"
#guard (slzRuling 2378).comment.contains "Two-Headed Giant"
#guard (slzRuling 2379).comment.contains "any Food artifact"
#guard (slzRuling 2380).comment.contains "creatures and planeswalkers"
#guard (slzRuling 2381).comment.contains "can't choose to lose 5 life"
#guard (slzRuling 2382).comment.contains "adding its power and toughness"
#guard (slzRuling 2383).comment.contains "must choose five cards"
#guard (slzRuling 2384).comment.contains "fewer than five cards"
#guard (slzRuling 2385).comment.contains "indestructible"
#guard (slzRuling 2386).comment.contains "last existed on the battlefield"
#guard (slzRuling 2387).comment.contains "X is 0"
#guard (slzRuling 2388).comment.contains "also an artifact"
#guard (slzRuling 2389).comment.contains "don't count toward your devotion"
#guard (slzRuling 2390).comment.contains "still control the Aura"
#guard (slzRuling 2391).comment.contains "total amount of life lost"
#guard (slzRuling 2392).comment.contains "redirected"
#guard (slzRuling 2393).comment.contains "targeted by the deflected spell"
#guard (slzRuling 2394).comment.contains "only targets the spell"
#guard (slzRuling 2395).comment.contains "any other spell on the stack"
#guard (slzRuling 2396).comment.contains "target itself"
#guard (slzRuling 2397).comment.contains "target this spell"
#guard (slzRuling 2398).comment.contains "does not change the target"
#guard (slzRuling 2399).comment.contains "single target"
#guard (slzRuling 2400).comment.contains "on resolution"
#guard (slzRuling 2401).comment.contains "must change the target if possible"
#guard (slzRuling 2402).comment.contains "targets multiple things"
#guard (slzRuling 2403).comment.contains "not an optional ability"
#guard (slzRuling 2404).comment.contains "nonlethal damage"
#guard (slzRuling 2405).comment.contains "dealt any damage"
#guard (slzRuling 2406).comment.contains "same time"
#guard (slzRuling 2407).comment.contains "X is considered to be 0"
#guard (slzRuling 2408).comment.contains "doesn't deal damage"
#guard (slzRuling 2409).comment.contains "loop"
#guard (slzRuling 2410).comment.contains "separate life-gaining event"
#guard (slzRuling 2411).comment.contains "one event"

/- Rulings 2372 & 2376 (`Animate Dead`):
Targets creature card in graveyard, returns it to battlefield under your control,
attaches to it giving −1/−0, and when Animate Dead leaves the battlefield the
creature's controller sacrifices it! -/
#guard
  let g0 := addToGraveyard (addToHand (withBlackMana slzMain ⟨0⟩ 2) animateDead ⟨0⟩) hillGiant ⟨1⟩
  let ad := handCardNamed g0 ⟨0⟩ "Animate Dead"
  let hgGy := namedGraveyardCard g0 ⟨1⟩ "Hill Giant"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ ad.id (.card hgGy.id)) ⟨0⟩ .pay) 30
  let hgBf := namedPermanent g1 "Hill Giant"
  let adBf := namedPermanent g1 "Animate Dead"
  let animatedOk := g1.controlledBy hgBf ⟨0⟩ && adBf.attachedTo == some hgBf.id &&
    g1.power hgBf == 2 && g1.toughness hgBf == 3
  -- Destroy Animate Dead -> delayed trigger makes Hill Giant's controller sacrifice it!
  let g2 := addToHand (withGreenMana g1 ⟨0⟩ 2) naturesClaim ⟨0⟩
  let nc := handCardNamed g2 ⟨0⟩ "Nature's Claim"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ nc.id (.permanent adBf.id)) ⟨0⟩ .pay) 30
  animatedOk && !onBattlefield g3 "Animate Dead" && !onBattlefield g3 "Hill Giant"

/- Rulings 2380–2381 (`Cruel Reality`):
Enchant player; on enchanted player's upkeep they must sacrifice a creature or
planeswalker if able, otherwise lose 5 life. -/
#guard
  let g0 := addToHand (withBlackMana slzMain ⟨0⟩ 7) cruelReality ⟨0⟩
  let cr := handCardNamed g0 ⟨0⟩ "Cruel Reality"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ cr.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let crBf := namedPermanent g1 "Cruel Reality"
  let attachedOk := crBf.attachedToPlayer == some ⟨1⟩
  -- Advance to P1's upkeep with no creatures/planeswalkers -> P1 loses 5 life (20 -> 15)
  let g2 := Idle.settle (skipTo g1 .upkeep 60) 30
  attachedOk && (g2.player ⟨1⟩).life == 15

/- Rulings 2383–2384 (`Doomsday`):
Search library and graveyard for five cards, exile the rest, put chosen cards on top
of library in any order, lose half life rounded up (20 -> 10). -/
#guard
  let g0 := emptyLibrary (addToHand (withBlackMana slzMain ⟨0⟩ 3) doomsday ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0
    mountain ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) forest ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard g0 plains ⟨0⟩) shock ⟨0⟩
  let dd := handCardNamed g0 ⟨0⟩ "Doomsday"
  let lib4 := (g0.player ⟨0⟩).library
  let plGy := namedGraveyardCard g0 ⟨0⟩ "Plains"
  let pick5 := lib4.push plGy.id
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay)
  -- Choose 5 cards from combined library (4) + graveyard (2); Shock is exiled!
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents pick5)
  -- Order the 5 chosen cards on top of library
  let live5 := (g2.player ⟨0⟩).library
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents live5)) 20
  (g3.player ⟨0⟩).life == 10 &&
    (g3.player ⟨0⟩).library.size == 5 &&
    (g3.player ⟨0⟩).graveyard.size == 1 &&
    inGraveyard g3 ⟨0⟩ "Doomsday" &&
    (g3.zoneObjects .exile).any (·.name == "Shock")

/- Rulings 2393–2402 (`Imp's Mischief`):
Must change target of target spell with a single target if another legal target exists;
cannot decline when another legal target exists; controller loses life equal to spell's MV. -/
#guard
  let g0 := addToHand (addToHand (withRedMana (withBlackMana slzMain ⟨1⟩ 2) ⟨0⟩ 1)
    lightningBolt ⟨0⟩) impsMischief ⟨1⟩
  let lb := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let im := handCardNamed g0 ⟨1⟩ "Imp's Mischief"
  let g1 := mustApply (mustApply (proposeTargeted g0 ⟨0⟩ lb.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let lbStack := g1.stack.back!.objectId
  let g2 := passBoth (mustApply (proposeTargeted g1 ⟨1⟩ im.id (.card lbStack)) ⟨1⟩ .pay)
  -- Must change target: declining or keeping P1 (mode 1) is rejected; choosing P0 (mode 0) succeeds!
  let rejectsDecline := !(g2.apply ⟨1⟩ .decline).isOk
  let rejectsSame := !(g2.apply ⟨1⟩ (.chooseMode 1)).isOk
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.chooseMode 0)) 20
  rejectsDecline && rejectsSame &&
    (g3.player ⟨0⟩).life == 17 && (g3.player ⟨1⟩).life == 19

/- Rulings 2404–2405 (`Sengir Vampire`):
Nonlethal damage dealt by Sengir Vampire followed by another kill effect later that
turn still triggers Sengir Vampire's +1/+1 counter trigger. -/
#guard
  let g0 := addPermanent (addPermanent (addToHand (withBlackMana slzMain ⟨0⟩ 2)
    goForTheThroat ⟨0⟩) sengirVampire ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let sv := namedPermanent g0 "Sengir Vampire"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := g0.dealDamageFrom "Sengir Vampire" cw 1 (source := some sv)
  let gftt := handCardNamed g1 ⟨0⟩ "Go for the Throat"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ gftt.id (.permanent cw.id)) ⟨0⟩ .pay) 20
  let sv2 := namedPermanent g2 "Sengir Vampire"
  !onBattlefield g2 "Craw Wurm" && sv2.status.plusOnePlusOne == 1 && g2.power sv2 == 5

/- Rulings 2382 & 2408 (`Cut Down`, `Vito, Thorn of the Dusk Rose`):
Cut Down checks total P+T ≤ 5 (destroys 3/2, rejects 3/3); Vito causes target opponent
to lose life equal to life gained without causing damage. -/
#guard
  let g0 := addPermanent (addPermanent (addToHand (withBlackMana slzMain ⟨0⟩ 2)
    cutDown ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let cd := handCardNamed g0 ⟨0⟩ "Cut Down"
  let hg := namedPermanent g0 "Hill Giant"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gProp := mustApply g0 ⟨0⟩ (.cast cd.id)
  let rejectsGiant := !(gProp.apply ⟨0⟩ (.target (.permanent hg.id))).isOk
  let g1 := Idle.settle (mustApply (mustApply gProp ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 20
  let cutOk := rejectsGiant && !onBattlefield g1 "Grizzly Bears"
  -- Vito triggers on life gain, making target opponent lose that much life
  let gV0 := addPermanent slzMain vitoThornOfTheDuskRose ⟨0⟩ ⟨0⟩
  let gV1 := (gV0.gainLife ⟨0⟩ 4).receivePriority ⟨0⟩
  let gV2 := Idle.settle (mustApply gV1 ⟨0⟩ (.target (.player ⟨1⟩))) 20
  cutOk && (gV2.player ⟨0⟩).life == 24 && (gV2.player ⟨1⟩).life == 16

end Mtg.Engine.SlzRulingTests.Part2

-- Merged from SlzOracleTests3.lean
/-
# Engine behavior for Secret Lair Drop: The Zeta Set (SLZ) judge rulings (part 3)

Live `Game` checks for official Gatherer Oracle rulings on Red, Green, and Multicolor SLZ cards:
- `Anger` (`2412`), `Cathartic Reunion` (`2413`), `Disintegrate` (`2414–2415`),
  `Fireball` (`2416–2419`), `Glimpse the Impossible` (`2420–2421`), `Imperial Recruiter` (`2422`),
  `Kazuul, Tyrant of the Cliffs` (`2423–2428`), `Mana Echoes` (`2429–2431`),
  `Pyroblast` (`2432–2433`), `Pyrokinesis` (`2434–2436`), `Simian Spirit Guide` (`2437`),
  `Vandalblast` (`2438–2441`), `Wheel of Misfortune` (`2442`)
- `Chatterstorm` (`2443–2447`), `Giant Spider` (`2448`), `Invigorate` (`2449–2450`),
  `Life from the Loam` / `Dredge` (`2451–2456`), `Nature's Claim` (`2457`),
  `Ruxa, Patient Professor` (`2458–2461`), `Scythecat Cub` (`2462`),
  `Wild Growth` (`2463`), `Wild Nacatl` (`2464`)
- `Dueling Grounds` (`2465`), `Garth One-Eye` (`2466–2471`),
  `The Jolly Balloon Man` (`2472–2474`), `Obeka, Brute Chronologist` (`2475–2478`),
  `Raffine, Scheming Seer` (`2479–2480`)
-/

namespace Mtg.Engine.SlzRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def slzMain3 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2412–2442 — Red SLZ cards (`Anger`, `Disintegrate`, `Fireball`, `Glimpse the Impossible`, `Pyroblast`, `Vandalblast`, `Wheel of Misfortune`) -/

#guard (slzRuling 2412).comment.contains "timestamp"
#guard (slzRuling 2413).comment.contains "additional cost"
#guard (slzRuling 2414).comment.contains "can't regenerate"
#guard (slzRuling 2415).comment.contains "do not go to the graveyard"
#guard (slzRuling 2416).comment.contains "total cost of {7}{R}"
#guard (slzRuling 2417).comment.contains "zero targets"
#guard (slzRuling 2418).comment.contains "as Fireball resolves"
#guard (slzRuling 2419).comment.contains "greater than X"
#guard (slzRuling 2420).comment.contains "normal timing rules"
#guard (slzRuling 2421).comment.contains "remain in exile"
#guard (slzRuling 2422).comment.contains "all zones"
#guard (slzRuling 2423).comment.contains "once for each creature that attacks"
#guard (slzRuling 2424).comment.contains "option to pay {3}"
#guard (slzRuling 2425).comment.contains "declare attackers step"
#guard (slzRuling 2426).comment.contains "put on the stack first"
#guard (slzRuling 2427).comment.contains "multiplayer game"
#guard (slzRuling 2428).comment.contains "defending player"
#guard (slzRuling 2429).comment.contains "isn't a mana ability"
#guard (slzRuling 2430).comment.contains "shares a creature type with itself"
#guard (slzRuling 2431).comment.contains "five {C}"
#guard (slzRuling 2432).comment.contains "mode can't be changed"
#guard (slzRuling 2433).comment.contains "only on resolution"
#guard (slzRuling 2434).comment.contains "at least 1 damage"
#guard (slzRuling 2435).comment.contains "divide the damage as you cast"
#guard (slzRuling 2436).comment.contains "additional cost"
#guard (slzRuling 2437).comment.contains "before you begin paying costs"
#guard (slzRuling 2438).comment.contains "won't have any targets"
#guard (slzRuling 2439).comment.contains "hexproof"
#guard (slzRuling 2440).comment.contains "mana value of the spell remains unchanged"
#guard (slzRuling 2441).comment.contains "without paying its mana cost"
#guard (slzRuling 2442).comment.contains "4, 7, 7, and 7"

/- Ruling 2412 (`Anger`):
Creatures you control have haste while Anger is in your graveyard and you control a Mountain. -/
#guard
  let gNoMtn := addToGraveyard (addPermanent slzMain3 grizzlyBears ⟨0⟩ ⟨0⟩) anger ⟨0⟩
  let gWithMtn := addPermanent gNoMtn mountain ⟨0⟩ ⟨0⟩
  let b0 := namedPermanent gNoMtn "Grizzly Bears"
  let b1 := namedPermanent gWithMtn "Grizzly Bears"
  !(gNoMtn.currentKeywords b0).any (· == Keyword.haste) &&
    (gWithMtn.currentKeywords b1).any (· == Keyword.haste)

/- Rulings 2414–2415 (`Disintegrate`):
Marks target creature as can't be regenerated and exiles it instead of dying this turn,
so death triggers do not fire. -/
#guard
  let g0 := addPermanent (addToHand (withRedMana slzMain3 ⟨0⟩ 4) disintegrate ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let dis := handCardNamed g0 ⟨0⟩ "Disintegrate"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dis.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.permanent bear.id))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 20
  !onBattlefield g2 "Grizzly Bears" && !inGraveyard g2 ⟨1⟩ "Grizzly Bears" &&
    (g2.zoneObjects .exile).any (·.name == "Grizzly Bears")

/- Rulings 2416–2419 (`Fireball`):
- X=5 with 3 targets costs {5}{R} + {2} = {7}{R} total, has MV 6, deals floor(5/3) = 1 to each!
- Casting with 0 targets is legal and deals no damage. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent
    (addToHand (withRedMana slzMain3 ⟨0⟩ 8) fireball ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let fb := handCardNamed g0 ⟨0⟩ "Fireball"
  let hg := namedPermanent g0 "Hill Giant"
  let cw := namedPermanent g0 "Craw Wurm"
  let gb := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast fb.id)) ⟨0⟩ (.chooseX 5)
  let g2 := mustApply g1 ⟨0⟩ (.targets #[.permanent hg.id, .permanent cw.id, .permanent gb.id])
  let totalCost := g2.proposedSpell.get!.cost
  let costIs7R := totalCost.genericCount == 7 && totalCost.manaValue == 8
  let stackSpell := g2.findObject? (g2.proposedSpell.get!.spellId) |>.get!
  let mvIs6 := g2.objectManaValue stackSpell == 6
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  let dealt1Each :=
    (namedPermanent g3 "Hill Giant").status.damage == 1 &&
    (namedPermanent g3 "Craw Wurm").status.damage == 1 &&
    (namedPermanent g3 "Grizzly Bears").status.damage == 1
  -- Zero targets legal (decline when choosing optional/any-number targets)
  let gZero0 := addToHand (withRedMana slzMain3 ⟨0⟩ 3) fireball ⟨0⟩
  let fb0 := handCardNamed gZero0 ⟨0⟩ "Fireball"
  let gZero1 := mustApply (mustApply (mustApply gZero0 ⟨0⟩ (.cast fb0.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .decline
  let gZero2 := Idle.settle (mustApply gZero1 ⟨0⟩ .pay) 20
  costIs7R && mvIs6 && dealt1Each && (gZero2.player ⟨1⟩).life == 20

/- Rulings 2420–2421 (`Glimpse the Impossible`):
Exiles top 3 cards; playing one leaves only the remaining 2 in exile so at the next end
step only 2 cards go to graveyard and only 2 Eldrazi Spawn tokens are created! -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToHand (withRedMana slzMain3 ⟨0⟩ 4) glimpseTheImpossible ⟨0⟩)
    mountain ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  let gti := handCardNamed g0 ⟨0⟩ "Glimpse the Impossible"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gti.id)) ⟨0⟩ .pay) 20
  let exiled3 := (g1.zoneObjects .exile).size == 3
  -- Play the exiled Mountain during main phase
  let exMtn := (g1.zoneObjects .exile).find? (·.name == "Mountain") |>.get!
  let g2 := mustApply g1 ⟨0⟩ (.playLand exMtn.id)
  -- Advance through end step -> delayed trigger puts the 2 remaining exiled cards into GY and makes 2 Spawns!
  let g3 := Idle.settle (skipTo g2 .end 40) 40
  let spawns := (g3.permanentsOf ⟨0⟩).filter fun o =>
    g3.hasSubtype o .eldrazi && g3.hasSubtype o (CardSubtype.ofName "Spawn")
  exiled3 && onBattlefield g3 "Mountain" && spawns.size == 2 &&
    inGraveyard g3 ⟨0⟩ "Grizzly Bears" && inGraveyard g3 ⟨0⟩ "Hill Giant"

/- Rulings 2438–2441 (`Vandalblast` Overload):
Paying overload {4}{R} replaces "target" with "each", requires no targets, destroys an
opponent's hexproof artifact, and preserves Vandalblast's mana value (1). -/
#guard
  let hexArt := fromOracle ["Hex Idol", "{2}", "Artifact", "Hexproof"]
  let g0 := addPermanent (addPermanent (addToHand (withRedMana slzMain3 ⟨0⟩ 5)
    vandalblast ⟨0⟩) hexArt ⟨1⟩ ⟨1⟩) solRing ⟨0⟩ ⟨0⟩
  let vb := handCardNamed g0 ⟨0⟩ "Vandalblast"
  let g1 := mustApply g0 ⟨0⟩ (.cast vb.id)
  -- Choose Overload alternative cost ({4}{R}); no target prompt opens!
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let stackSpell := g2.findObject? (g2.proposedSpell.get!.spellId) |>.get!
  let mvStill1 := g2.objectManaValue stackSpell == 1
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 20
  mvStill1 && !onBattlefield g3 "Hex Idol" && onBattlefield g3 "Sol Ring"

/- Ruling 2442 (`Wheel of Misfortune`):
All players secretly choose a number; highest bidder(s) take that much damage;
every player who did NOT choose the lowest number wheels (discards hand, draws 7).
If all players choose the same number, all take damage and nobody wheels! -/
#guard
  let g0 := emptyHand slzMain3 ⟨1⟩
  let g0 := addToHand (addToHand (addToHand (withRedMana g0 ⟨0⟩ 3)
    wheelOfMisfortune ⟨0⟩) mountain ⟨0⟩) forest ⟨1⟩
  let wm := handCardNamed g0 ⟨0⟩ "Wheel of Misfortune"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wm.id)) ⟨0⟩ .pay)
  -- P0 bids 5, P1 bids 2 -> P0 takes 5 damage and wheels (draws 7); P1 chose lowest (2) so keeps hand!
  let g2 := mustApply g1 ⟨0⟩ (.chooseX 5)
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.chooseX 2)) 40
  let diffBidOk := (g3.player ⟨0⟩).life == 15 && (g3.player ⟨1⟩).life == 20 &&
    handSize g3 ⟨0⟩ == 7 && handSize g3 ⟨1⟩ == 1
  -- Equal bids (4 and 4): both take 4 damage and NEITHER wheels!
  let gEq2 := mustApply g1 ⟨0⟩ (.chooseX 4)
  let gEq3 := Idle.settle (mustApply gEq2 ⟨1⟩ (.chooseX 4)) 40
  let tieBidOk := (gEq3.player ⟨0⟩).life == 16 && (gEq3.player ⟨1⟩).life == 16 &&
    handSize gEq3 ⟨0⟩ == 1 && handSize gEq3 ⟨1⟩ == 1
  diffBidOk && tieBidOk

/-! ## 2443–2464 — Green SLZ cards (`Chatterstorm`, `Invigorate`, `Dredge`, `Ruxa`, `Wild Growth`, `Wild Nacatl`) -/

#guard (slzRuling 2443).comment.contains "aren't cast"
#guard (slzRuling 2444).comment.contains "countered"
#guard (slzRuling 2445).comment.contains "individually"
#guard (slzRuling 2446).comment.contains "countered by anything that can counter a triggered ability"
#guard (slzRuling 2447).comment.contains "new targets"
#guard (slzRuling 2448).comment.contains "Reach"
#guard (slzRuling 2449).comment.contains "alternative cost of Invigorate"
#guard (slzRuling 2450).comment.contains "can't gain life"
#guard (slzRuling 2451).comment.contains "any card draw"
#guard (slzRuling 2452).comment.contains "not drawing a card"
#guard (slzRuling 2453).comment.contains "multiple dredge abilities"
#guard (slzRuling 2454).comment.contains "enough cards in your library"
#guard (slzRuling 2455).comment.contains "can't take any actions"
#guard (slzRuling 2456).comment.contains "one at a time"
#guard (slzRuling 2457).comment.contains "indestructible"
#guard (slzRuling 2458).comment.contains "no rules text at all"
#guard (slzRuling 2459).comment.contains "give any creatures an ability"
#guard (slzRuling 2460).comment.contains "Auras and Equipment"
#guard (slzRuling 2461).comment.contains "split damage assignment"
#guard (slzRuling 2462).comment.contains "equal to the number it already has"
#guard (slzRuling 2463).comment.contains "not an ability of the land"
#guard (slzRuling 2464).comment.contains "subtypes Mountain and Plains"

/- Rulings 2443–2447 (`Chatterstorm` Storm):
Casting 1 spell beforehand makes Chatterstorm's storm trigger create 1 copy -> 2 total Squirrels. -/
#guard
  let g0 := addToHand (addToHand (withRedMana (withGreenMana slzMain3 ⟨0⟩ 3) ⟨0⟩ 1)
    shock ⟨0⟩) chatterstorm ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let cs := handCardNamed g1 ⟨0⟩ "Chatterstorm"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast cs.id)) ⟨0⟩ .pay) 30
  let squirrels := (g2.permanentsOf ⟨0⟩).filter fun o => g2.hasSubtype o .squirrel && o.printed.isToken
  squirrels.size == 2

/- Rulings 2449–2450 (`Invigorate`):
With a Forest in play and 0 mana, you can pay the alternative cost (opponent gains 3 life);
if the opponent can't gain life, the alternative cost cannot be chosen! -/
#guard
  let g0 := addPermanent (addPermanent (addToHand slzMain3 invigorate ⟨0⟩)
    forest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let inv := handCardNamed g0 ⟨0⟩ "Invigorate"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast inv.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent bear.id))
  let g2 := Idle.settle g1 20
  let bear2 := namedPermanent g2 "Grizzly Bears"
  let altOk := (g2.player ⟨1⟩).life == 23 && g2.power bear2 == 6 && g2.toughness bear2 == 6
  -- When opponent can't gain life, Invigorate cannot choose its alternative cost (goes straight
  -- to normal {2}{G} cast targeting, and reverses back to hand on .pay with 0 mana)!
  let noLifeGain := fromOracle ["No Life Gain Test", "{1}", "Enchantment", "Players can't gain life."]
  let gNoGain := addPermanent g0 noLifeGain ⟨1⟩ ⟨1⟩
  let inv2 := handCardNamed gNoGain ⟨0⟩ "Invigorate"
  let bearNoGain := namedPermanent gNoGain "Grizzly Bears"
  let gNoCast := mustApply gNoGain ⟨0⟩ (.cast inv2.id)
  let noAltOffered := !(gNoCast.apply ⟨0⟩ (.announceAlternativeCast true)).isOk
  let gNoTgt := mustApply gNoCast ⟨0⟩ (.target (.permanent bearNoGain.id))
  let gNoPay := Idle.settle (mustApply gNoTgt ⟨0⟩ .pay) 10
  let reversedToHand := (gNoPay.handObjects ⟨0⟩).any (·.name == "Invigorate") && (gNoPay.player ⟨1⟩).life == 20
  altOk && noAltOffered && reversedToHand

/- Rulings 2451–2456 (`Life from the Loam` Dredge):
Dredging replaces a draw by milling N cards and returning the dredge card to hand;
cannot dredge when library has fewer than N cards. -/
#guard
  let g0 := addToGraveyard slzMain3 lifeFromTheLoam ⟨0⟩
  let libBefore := (g0.player ⟨0⟩).library.size
  let lftl := namedGraveyardCard g0 ⟨0⟩ "Life from the Loam"
  let g1 := g0.draw ⟨0⟩ 1
  -- Pending chooseReplacement offers dredgeDraw for Life from the Loam and declineDredgeDraw
  let dredgeId : ReplacementId := { kind := .dredgeDraw lftl.id 3, object := some lftl.id }
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseReplacement dredgeId)) 20
  let dredgeOk := (g2.handObjects ⟨0⟩).any (·.name == "Life from the Loam") &&
    (g2.player ⟨0⟩).library.size == libBefore - 3 &&
    (g2.player ⟨0⟩).graveyard.size == 3
  -- With only 2 cards in library, Dredge 3 is NOT offered and normal draw occurs!
  let gSmall := addToLibraryTop (addToLibraryTop (emptyLibrary g0 ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let gSmall1 := gSmall.draw ⟨0⟩ 1
  let tooSmallOk := gSmall1.pending == .none && (gSmall1.player ⟨0⟩).library.size == 1 &&
    inGraveyard gSmall1 ⟨0⟩ "Life from the Loam"
  dredgeOk && tooSmallOk

/- Rulings 2458–2461 (`Ruxa, Patient Professor`):
Vanilla creatures (Grizzly Bears) get +1/+1 while creatures with abilities (Llanowar Elves)
do not; blocked vanilla creature may assign its full combat damage to defending player. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent slzMain3
    ruxaPatientProfessor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let elf := namedPermanent g0 "Llanowar Elves"
  let giant := namedPermanent g0 "Hill Giant"
  let buffOk := g0.power bear == 3 && g0.toughness bear == 3 &&
    g0.power elf == 1 && g0.toughness elf == 1
  let gAtk := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩))
  let gBlk := mustApply (skipToPending gAtk .declareBlockers 40) ⟨1⟩ (.declareBlockers #[(giant.id, bear.id)])
  let gDmg := skipToPending gBlk (.assignCombatDamage ⟨0⟩ true) 40
  -- Ruxa lets blocked vanilla Grizzly Bears assign all 3 damage to defending player!
  let gDone := skipTo (mustApply gDmg ⟨0⟩ (.assignCombatDamage #[{ source := bear.id, toPlayer := 3 }])) .postcombatMain 40
  buffOk && (gDone.player ⟨1⟩).life == 17

/- Ruling 2463 (`Wild Growth`):
Triggered mana ability adds {G} to the enchanted land's controller (even if enchanted
opponent's land) without using the stack. -/
#guard
  let g0 := addPermanent slzMain3 island ⟨1⟩ ⟨1⟩
  let isl := namedPermanent g0 "Island"
  let g1 := addAttachedAura g0 wildGrowth isl ⟨0⟩ ⟨0⟩
  let isl1 := namedPermanent g1 "Island"
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ (.tapForMana isl1.id (.colored .blue))
  (g2.player ⟨1⟩).manaPool.get (.colored .blue) == 1 &&
    (g2.player ⟨1⟩).manaPool.get (.colored .green) == 1 &&
    (g2.player ⟨0⟩).manaPool.get (.colored .green) == 0 &&
    g2.stack.isEmpty

/-! ## 2465–2480 — Multicolor SLZ cards (`Dueling Grounds`, `Garth One-Eye`, `Obeka`, `Raffine`) -/

#guard (slzRuling 2465).comment.contains "all players"
#guard (slzRuling 2466).comment.contains "Gatherer"
#guard (slzRuling 2467).comment.contains "become tokens"
#guard (slzRuling 2468).comment.contains "choose that card name again"
#guard (slzRuling 2469).comment.contains "keeps track of card names chosen for itself"
#guard (slzRuling 2470).comment.contains "pay the costs"
#guard (slzRuling 2471).comment.contains "won't do anything"
#guard (slzRuling 2472).comment.contains "printed on the original creature"
#guard (slzRuling 2473).comment.contains "token"
#guard (slzRuling 2474).comment.contains "copying something else"
#guard (slzRuling 2475).comment.contains "exiled"
#guard (slzRuling 2476).comment.contains "cleanup step"
#guard (slzRuling 2477).comment.contains "next turn at the beginning of the end step"
#guard (slzRuling 2478).comment.contains "won't trigger again next turn"
#guard (slzRuling 2479).comment.contains "Connive X"
#guard (slzRuling 2480).comment.contains "Leader, Super-Genius"

/- Ruling 2465 (`Dueling Grounds`):
No more than one creature can attack each combat and no more than one can block. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent slzMain3
    duelingGrounds ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let b := namedPermanent g0 "Grizzly Bears"
  let hg := namedPermanent g0 "Hill Giant"
  let gAtk := skipToPending g0 .declareAttackers 40
  !(gAtk.apply ⟨0⟩ (.declareAttackers #[b.id, hg.id] (some ⟨1⟩))).isOk &&
    (gAtk.apply ⟨0⟩ (.declareAttackers #[b.id] (some ⟨1⟩))).isOk

/- Rulings 2467–2470 (`Garth One-Eye`):
Choosing Black Lotus creates a copy and casts it as a permanent spell copy that becomes a
Black Lotus token on the battlefield; Black Lotus cannot be chosen a second time by the same Garth! -/
#guard
  let g0 := addPermanent slzMain3 garthOneEye ⟨0⟩ ⟨0⟩
  let garth := namedPermanent g0 "Garth One-Eye"
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.activate garth.id 0))
  -- Choose Black Lotus (index 5 in NamedCopyCard.all)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 5)
  -- Cast the Black Lotus copy for {0}
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 30
  let lotusOk := (g3.permanentsOf ⟨0⟩).any (fun o => o.name == "Black Lotus" && o.printed.isToken)
  -- Untap Garth and activate again: Black Lotus is no longer offered (only 5 options remain)!
  let g3u := g3.record (GameEvent.untapped g3.turnNumber (g3.snapshot (g3.object! garth.id)) (cause := .turnBased .untapAll))
  let g4 := passBoth (mustApply g3u ⟨0⟩ (.activate garth.id 0))
  let noLotusAgain :=
    match g4.pending with
    | .resolutionChoice _ (.chooseOption (.chooseNamedCopyCard _ opts)) =>
      opts.size == 5 && !opts.contains .blackLotus
    | _ => false
  lotusOk && noLotusAgain

/- Rulings 2475–2476 (`Obeka, Brute Chronologist`):
Ending the turn exiles all spells and abilities from the stack (even uncounterable spells
like Hullbreaker Horror) and skips straight to cleanup, advancing to opponent's turn! -/
#guard
  let g0 := addPermanent (addToHand (withBlueMana slzMain3 ⟨0⟩ 7) hullbreakerHorror ⟨0⟩)
    obekaBruteChronologist ⟨0⟩ ⟨0⟩
  let hh := handCardNamed g0 ⟨0⟩ "Hullbreaker Horror"
  let obeka := namedPermanent g0 "Obeka, Brute Chronologist"
  let turn0 := g0.turnNumber
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast hh.id)) ⟨0⟩ .pay
  -- With uncounterable Hullbreaker Horror on stack, activate Obeka and accept ending the turn!
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.activate obeka.id 0))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  (g3.zoneObjects .exile).any (·.name == "Hullbreaker Horror") &&
    !onBattlefield g3 "Hullbreaker Horror" &&
    g3.turnNumber == turn0 + 1 && g3.activePlayer == ⟨1⟩

/- CR 725.1b–d (`Obeka, Brute Chronologist`):
Ending the turn checks state-based actions (725.1c) BEFORE removing creatures from combat
and expiring "until end of combat" effects (725.1d). An attacking 2/2 with 2 marked damage
kept at 2/3 by either an attacking-only static bonus or an "until end of combat" boost
survives 725.1c and has its damage cleared during the skipped-to cleanup step! -/
#guard
  -- Case 1: static "+0/+1" while attacking
  let atkBuff := fromOracle ["Attacking Shield", "{1}", "Enchantment",
    "Attacking creatures you control get +0/+1."]
  let g0 := addPermanent (addPermanent (addPermanent (addToHand slzMain3 shock ⟨1⟩)
    obekaBruteChronologist ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) atkBuff ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let obeka := namedPermanent g0 "Obeka, Brute Chronologist"
  let gAtk := withRedMana
    (mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear.id] (some ⟨1⟩))) ⟨1⟩ 1
  -- Pass priority to opponent, opponent Shocks attacking 2/3 Bears for 2 damage, Shock resolves!
  let gP1 := mustApply gAtk ⟨0⟩ .pass
  let sh := handCardNamed gP1 ⟨1⟩ "Shock"
  let gShocked := passBoth (mustApply (proposeTargeted gP1 ⟨1⟩ sh.id (.permanent bear.id)) ⟨1⟩ .pay)
  let bearsAttackingAndDamaged :=
    gShocked.toughness (namedPermanent gShocked "Grizzly Bears") == 3 &&
    (namedPermanent gShocked "Grizzly Bears").status.damage == 2
  -- P0 activates Obeka and ends the turn during declare attackers
  let gEnd1 := Idle.settle (mustApply (passBoth (mustApply gShocked ⟨0⟩ (.activate obeka.id 0))) ⟨0⟩ .accept) 40
  let case1Survived := onBattlefield gEnd1 "Grizzly Bears" && gEnd1.activePlayer == ⟨1⟩
  -- Case 2: "until end of combat" +0/+1 boost
  let combatGuard := fromOracle ["Combat Guard", "{W}", "Instant",
    "Target creature gets +0/+1 until end of combat."]
  let g20 := addPermanent (addPermanent
    (addToHand (addToHand slzMain3 combatGuard ⟨0⟩) shock ⟨1⟩)
    obekaBruteChronologist ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bear2 := namedPermanent g20 "Grizzly Bears"
  let obeka2 := namedPermanent g20 "Obeka, Brute Chronologist"
  let g2Atk := withRedMana (withWhiteMana
    (mustApply (skipToPending g20 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear2.id] (some ⟨1⟩)))
    ⟨0⟩ 1) ⟨1⟩ 1
  let cg := handCardNamed g2Atk ⟨0⟩ "Combat Guard"
  let g2Buffed := passBoth (mustApply (proposeTargeted g2Atk ⟨0⟩ cg.id (.permanent bear2.id)) ⟨0⟩ .pay)
  let g2P1 := mustApply g2Buffed ⟨0⟩ .pass
  let sh2 := handCardNamed g2P1 ⟨1⟩ "Shock"
  let g2Shocked := passBoth (mustApply (proposeTargeted g2P1 ⟨1⟩ sh2.id (.permanent bear2.id)) ⟨1⟩ .pay)
  let gEnd2 := Idle.settle (mustApply (passBoth (mustApply g2Shocked ⟨0⟩ (.activate obeka2.id 0))) ⟨0⟩ .accept) 40
  let case2Survived := onBattlefield gEnd2 "Grizzly Bears" && gEnd2.activePlayer == ⟨1⟩
  bearsAttackingAndDamaged && case1Survived && case2Survived

/- Ruling 2479 (`Raffine, Scheming Seer` — Connive X):
Attacking with 2 creatures triggers Raffine: target attacking creature connives 2
(draw 2, discard 2, +1/+1 counter for each nonland card discarded). -/
#guard
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent (addPermanent slzMain3
    raffineSchemingSeer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) shock ⟨0⟩) mountain ⟨0⟩
  let raf := namedPermanent g0 "Raffine, Scheming Seer"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gAtk := mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[raf.id, bear.id] (some ⟨1⟩))
  -- Target Grizzly Bears with Raffine's trigger (X = 2 attacking creatures)
  let g1 := passBoth (mustApply gAtk ⟨0⟩ (.target (.permanent bear.id)))
  -- Discard the 2 drawn cards (Mountain + Shock -> 1 nonland -> 1 +1/+1 counter!)
  let c1 := (g1.handObjects ⟨0⟩)[0]!
  let g2 := mustApply g1 ⟨0⟩ (.discard c1.id)
  let c2 := (g2.handObjects ⟨0⟩)[0]!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.discard c2.id)) 20
  let bear3 := namedPermanent g3 "Grizzly Bears"
  bear3.status.plusOnePlusOne == 1 && g3.power bear3 == 3

end Mtg.Engine.SlzRulingTests.Part3

-- Merged from SlzOracleTests4.lean
/-
# Engine behavior for Secret Lair Drop: The Zeta Set (SLZ) judge rulings (part 4)

Live `Game` checks for official Gatherer Oracle rulings on Colorless, Artifact,
and Land SLZ cards (`2481–2517`), plus shared SLZ rulings:
- `Chromatic Orrery` (`2481`), `Cloud Key` (`2482–2483`), `Clown Car` (`2484–2491`),
  `Darksteel Monolith` (`2492–2493`), `Eternity Vessel` (`2494–2496`),
  `Foundry Inspector` (`2497–2498`), `Jester's Cap` (`2499`), `Manifold Key` (`2500`),
  `Mycosynth Golem` (`2501–2503`), `Panoptic Mirror` (`2504–2510`),
  `Sensei's Divining Top` (`2511–2512`), `Ward of Bones` (`2513`),
  `Urborg, Tomb of Yawgmoth` (`2514–2517`), and `Mox Tantalite` (Suspend).
-/

namespace Mtg.Engine.SlzRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def slzMain4 : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ## 2481–2517 — Colorless, Artifact, and Land SLZ cards -/

#guard (slzRuling 2481).comment.contains "at most five cards"
#guard (slzRuling 2482).comment.contains "generic mana"
#guard (slzRuling 2483).comment.contains "Cloud Key"
#guard (slzRuling 2484).comment.contains "large number"
#guard (slzRuling 2485).comment.contains "Clown Robot"
#guard (slzRuling 2486).comment.contains "six-sided die"
#guard (slzRuling 2487).comment.contains "whenever you roll a die"
#guard (slzRuling 2488).comment.contains "tell you to roll a die"
#guard (slzRuling 2489).comment.contains "modify the result"
#guard (slzRuling 2490).comment.contains "rerolled"
#guard (slzRuling 2491).comment.contains "0 or 7"
#guard (slzRuling 2492).comment.contains "timing rules"
#guard (slzRuling 2493).comment.contains "alternative cost of {0}"
#guard (slzRuling 2494).comment.contains "charge counters"
#guard (slzRuling 2495).comment.contains "gain or lose the necessary amount of life"
#guard (slzRuling 2496).comment.contains "Two-Headed Giant"
#guard (slzRuling 2497).comment.contains "choose the value for X first"
#guard (slzRuling 2498).comment.contains "locked in"
#guard (slzRuling 2499).comment.contains "must find three cards"
#guard (slzRuling 2500).comment.contains "become unblocked"
#guard (slzRuling 2501).comment.contains "put onto the stack"
#guard (slzRuling 2502).comment.contains "locked in"
#guard (slzRuling 2503).comment.contains "cumulative"
#guard (slzRuling 2504).comment.contains "Exile zone"
#guard (slzRuling 2505).comment.contains "X is 0"
#guard (slzRuling 2506).comment.contains "only once each upkeep"
#guard (slzRuling 2507).comment.contains "in response to the upkeep-triggered ability"
#guard (slzRuling 2508).comment.contains "mana value equal to X"
#guard (slzRuling 2509).comment.contains "both optional"
#guard (slzRuling 2510).comment.contains "split card"
#guard (slzRuling 2511).comment.contains "in response to its first ability"
#guard (slzRuling 2512).comment.contains "leaves the battlefield"
#guard (slzRuling 2513).comment.contains "can't play land cards"
#guard (slzRuling 2514).comment.contains "not on the battlefield"
#guard (slzRuling 2515).comment.contains "Land cards not on the battlefield"
#guard (slzRuling 2516).comment.contains "{T}: Add {B}"
#guard (slzRuling 2517).comment.contains "Magus of the Moon"

/- Ruling 2481 & CR 107.4c / 609.4b (`Chromatic Orrery`):
Chromatic Orrery lets you spend colorless mana as colored mana (e.g., cast Grizzly Bears
with {C}{C}), STILL requires actual {C} for {C} costs, and its {5},{T} ability draws a
card for each color among permanents you control (max 5; colorless artifacts don't add a color). -/
#guard
  let g0 := addPermanent (addToHand (slzMain4.addMana ⟨0⟩ .colorless 2) grizzlyBears ⟨0⟩)
    chromaticOrrery ⟨0⟩ ⟨0⟩
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 20
  let castWithColorless := onBattlefield g1 "Grizzly Bears"
  -- Activate {5},{T}: draw for each color among permanents you control (only Green from Bears -> 1 card!)
  let g2 := g1.addMana ⟨0⟩ .colorless 5
  let orr := namedPermanent g2 "Chromatic Orrery"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate orr.id 1)) ⟨0⟩ .pay) 20
  let drew1Color := handSize g3 ⟨0⟩ == 1
  -- Must still pay actual {C} for a {C} cost (cannot pay {C} using only {G} even with Chromatic Orrery!)
  let colorlessCostSpell := fromOracle ["Colorless Test", "{C}", "Instant", "Draw a card."]
  let gC := addPermanent (addToHand (withGreenMana slzMain4 ⟨0⟩ 2) colorlessCostSpell ⟨0⟩)
    chromaticOrrery ⟨0⟩ ⟨0⟩
  let cSpell := handCardNamed gC ⟨0⟩ "Colorless Test"
  let gC1 := mustApply gC ⟨0⟩ (.cast cSpell.id)
  let gC2 := Idle.settle (mustApply gC1 ⟨0⟩ .pay) 10
  let cannotPayCWithG := (gC2.handObjects ⟨0⟩).any (·.name == "Colorless Test") && handSize gC2 ⟨0⟩ == 1
  castWithColorless && drew1Color && cannotPayCWithG

/- CR 107.4f & 609.4b (`Chromatic Orrery` + Phyrexian Suspend & colored Ward):
With Chromatic Orrery in play, a `Suspend 2—{U/P}` card can STILL be suspended by paying
2 life with 0 mana (CR 107.4f), OR by paying `{C}` as `{U}` when at 1 life (CR 609.4b);
and a colored `Ward {U}` cost can be paid with `{C}`. -/
#guard
  let phyrSusp := fromOracle ["Phyrexian Suspend Test", "{3}{U}", "Sorcery", "Suspend 2—{U/P}", "Draw a card."]
  let gBase := addPermanent (addToHand slzMain4 phyrSusp ⟨0⟩) chromaticOrrery ⟨0⟩ ⟨0⟩
  let ps := handCardNamed gBase ⟨0⟩ "Phyrexian Suspend Test"
  -- 1. 0 mana + 20 life: suspends via CR 107.4f (pays 2 life -> 18)
  let gPayLife := mustApply gBase ⟨0⟩ (.suspend ps.id)
  let payLifeOk :=
    gBase.hasGameStatePriorityAction ⟨0⟩ &&
    (gPayLife.player ⟨0⟩).life == 18 &&
    (gPayLife.zoneObjects .exile).any (fun o => o.name == "Phyrexian Suspend Test" && o.status.time == 2)
  -- 2. At 1 life (cannot pay 2 life) + {C} in pool: suspends via CR 609.4b ({C} as {U}, life stays 1)
  let g1Life := (gBase.loseLife ⟨0⟩ 19).addMana ⟨0⟩ .colorless 1
  let gPayC := mustApply g1Life ⟨0⟩ (.suspend ps.id)
  let payCOk :=
    g1Life.hasGameStatePriorityAction ⟨0⟩ &&
    (gPayC.player ⟨0⟩).life == 1 &&
    (gPayC.zoneObjects .exile).any (fun o => o.name == "Phyrexian Suspend Test" && o.status.time == 2)
  -- 3. At 1 life with 0 mana and no untapped mana sources (tap Orrery): cannot suspend
  let orrB := namedPermanent gBase "Chromatic Orrery"
  let gBroke := (gBase.loseLife ⟨0⟩ 19).becomeTapped orrB
  let brokeRejected := !gBroke.hasGameStatePriorityAction ⟨0⟩ && !(gBroke.apply ⟨0⟩ (.suspend ps.id)).isOk
  -- 4. Paying colored Ward {U} using {C} with Chromatic Orrery in play
  let wardCre := fromOracle ["Ward Blue Bear", "{1}{U}", "Creature — Bear", "2/2", "Ward {U}"]
  let gW0 := addPermanent (addPermanent (addToHand ((withRedMana slzMain4 ⟨0⟩ 1).addMana ⟨0⟩ .colorless 1)
    shock ⟨0⟩) chromaticOrrery ⟨0⟩ ⟨0⟩) wardCre ⟨1⟩ ⟨1⟩
  let sh := handCardNamed gW0 ⟨0⟩ "Shock"
  let wb := namedPermanent gW0 "Ward Blue Bear"
  let gW1 := passBoth (mustApply (proposeTargeted gW0 ⟨0⟩ sh.id (.permanent wb.id)) ⟨0⟩ .pay)
  let gW2 := Idle.settle (mustApply gW1 ⟨0⟩ .payGeneric) 20
  let wardWithCOk := !onBattlefield gW2 "Ward Blue Bear"
  payLifeOk && payCOk && brokeRejected && wardWithCOk

/- Rulings 2482–2483 (`Cloud Key`):
Choose card type (artifact/creature/enchantment/instant/sorcery) as it enters; spells of
that type cost {1} less (generic only) while mana value is unchanged. -/
#guard
  let g0 := addToHand (addToHand (withGreenMana slzMain4 ⟨0⟩ 4) cloudKey ⟨0⟩) grizzlyBears ⟨0⟩
  let ck := handCardNamed g0 ⟨0⟩ "Cloud Key"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ck.id)) ⟨0⟩ .pay)
  -- Choose Creature (index 1 in #[.artifact, .creature, .enchantment, .instant, .sorcery])
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 1)) 20
  let bear := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  -- Grizzly Bears ({1}{G}) now costs only {G}!
  let g3 := mustApply g2 ⟨0⟩ (.cast bear.id)
  let reducedToG := g3.proposedSpell.get!.cost == ManaCost.ofColor .green
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 20
  reducedToG && onBattlefield g4 "Grizzly Bears"

/- Rulings 2484–2491 (`Clown Car`):
Cast for X=3 rolls 3 six-sided dice; every odd roll creates a 1/1 Clown Robot token and
every even roll puts a +1/+1 counter on Clown Car (so tokens + counters == 3!). -/
#guard
  let g0 := addToHand (withRedMana slzMain4 ⟨0⟩ 3) clownCar ⟨0⟩
  let cc := handCardNamed g0 ⟨0⟩ "Clown Car"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ .pay) 40
  let ccBf := namedPermanent g1 "Clown Car"
  let robots := (g1.permanentsOf ⟨0⟩).filter fun o => g1.hasSubtype o (CardSubtype.ofName "Clown") && o.printed.isToken
  robots.size + ccBf.status.plusOnePlusOne == 3

/- Rulings 2492–2493 (`Darksteel Monolith`):
Once each turn you may pay {0} rather than the mana cost for a colorless spell you cast
from your hand; second colorless spell in the same turn cannot use {0}! -/
#guard
  let g0 := addPermanent (addToHand (addToHand slzMain4 solRing ⟨0⟩) eternityVessel ⟨0⟩)
    darksteelMonolith ⟨0⟩ ⟨0⟩
  let ev := handCardNamed g0 ⟨0⟩ "Eternity Vessel"
  -- Cast Eternity Vessel ({6}) for {0} via Darksteel Monolith!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ev.id)) ⟨0⟩ (.announceAlternativeCast true)) 20
  let firstFreeOk := onBattlefield g1 "Eternity Vessel"
  -- Second colorless spell (Sol Ring, {1}) cannot use Darksteel Monolith's {0} alt cost;
  -- it proposes with cost {1} (no alt-cost prompt) and reverses back to hand on .pay with 0 mana!
  let sr := handCardNamed g1 ⟨0⟩ "Sol Ring"
  let g2 := mustApply g1 ⟨0⟩ (.cast sr.id)
  let secondCosts1 := g2.proposedSpell.get!.cost == ManaCost.ofGeneric 1
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 10
  let secondReversed := !onBattlefield g3 "Sol Ring" && (g3.handObjects ⟨0⟩).any (·.name == "Sol Ring")
  firstFreeOk && secondCosts1 && secondReversed

/- Rulings 2494–2495 (`Eternity Vessel`):
Enters with charge counters equal to your life total (20); after losing 7 life (to 13),
playing a land triggers Landfall, making your life total become 20 (gaining 7 life). -/
#guard
  let g0 := addToHand (addToHand (withRedMana slzMain4 ⟨0⟩ 6) eternityVessel ⟨0⟩) mountain ⟨0⟩
  let ev := handCardNamed g0 ⟨0⟩ "Eternity Vessel"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ev.id)) ⟨0⟩ .pay) 20
  let evBf := namedPermanent g1 "Eternity Vessel"
  let counters20 := evBf.status.charge == 20
  let g2 := g1.loseLife ⟨0⟩ 7
  let mtn := handCardNamed g2 ⟨0⟩ "Mountain"
  -- Play Mountain -> Landfall trigger asks whether to set life to charge counters (accept)
  let g3 := passBoth (mustApply g2 ⟨0⟩ (.playLand mtn.id))
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .accept) 20
  counters20 && (g4.player ⟨0⟩).life == 20

/- Ruling 2497 (`Foundry Inspector`) & Rulings 2501–2503 (`Mycosynth Golem`):
Foundry Inspector reduces X-cost artifact spell after X is chosen; Mycosynth Golem grants
affinity for artifacts to artifact creature spells on the stack. -/
#guard
  let g0 := addPermanent (addToHand (withRedMana slzMain4 ⟨0⟩ 3) clownCar ⟨0⟩)
    foundryInspector ⟨0⟩ ⟨0⟩
  let cc := handCardNamed g0 ⟨0⟩ "Clown Car"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.chooseX 4)
  -- X=4 reduced by {1} -> {3}
  let fiOk := g1.proposedSpell.get!.cost.genericCount == 3
  -- Mycosynth Golem: with 3 artifacts on board (Mycosynth Golem + Sol Ring + Ornithopter),
  -- Foundry Inspector ({3}) costs {0}!
  let gMg := addPermanent (addPermanent (addPermanent (addToHand slzMain4 foundryInspector ⟨0⟩)
    mycosynthGolem ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩) ornithopter ⟨0⟩ ⟨0⟩
  let fiCard := handCardNamed gMg ⟨0⟩ "Foundry Inspector"
  let gMg1 := Idle.settle (mustApply gMg ⟨0⟩ (.cast fiCard.id)) 20
  fiOk && onBattlefield gMg1 "Foundry Inspector"

/- Rulings 2504–2509 (`Panoptic Mirror`):
Imprint exiles an instant/sorcery with MV X from hand; at beginning of your upkeep,
you may copy a card exiled with Panoptic Mirror and cast the copy without paying its mana cost! -/
#guard
  let g0 := addPermanent (addToHand (withRedMana slzMain4 ⟨0⟩ 2) lightningBolt ⟨0⟩)
    panopticMirror ⟨0⟩ ⟨0⟩
  let pm := namedPermanent g0 "Panoptic Mirror"
  -- Activate {X}, {T} with X=1 to imprint Lightning Bolt (MV 1; unique matching card in hand)
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate pm.id 0)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay)
  let g3 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 20
  let imprintedOk := (g3.zoneObjects .exile).any (·.name == "Lightning Bolt")
  -- Advance to P0's next upkeep -> Panoptic Mirror triggers!
  let gUp := passBoth (skipTo (skipTo (skipTo g3 .upkeep 60) .precombatMain 60) .upkeep 60)
  -- Accept copying the imprinted Lightning Bolt, then accept casting the copy targeting P1
  let gCopy := mustApply gUp ⟨0⟩ .accept
  let gCast := mustApply gCopy ⟨0⟩ .accept
  let gDone := Idle.settle (mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))) 30
  imprintedOk && (gDone.player ⟨1⟩).life == 17 &&
    (gDone.zoneObjects .exile).any (·.name == "Lightning Bolt")

/- Ruling 2513 (`Ward of Bones`):
Each opponent who controls more lands/creatures than you can't play land/creature cards. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent slzMain4 wardOfBones ⟨0⟩ ⟨0⟩)
    mountain ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := skipTo g0 .precombatMain 60
  let g1 := addToHand (addToHand (withGreenMana g1 ⟨1⟩ 3) forest ⟨1⟩) grizzlyBears ⟨1⟩
  let fr := handCardNamed g1 ⟨1⟩ "Forest"
  let bear := handCardNamed g1 ⟨1⟩ "Grizzly Bears"
  -- P1 controls 1 land & 1 creature vs P0's 0 -> P1 cannot play lands OR cast creatures!
  !(g1.apply ⟨1⟩ (.playLand fr.id)).isOk && !(g1.apply ⟨1⟩ (.cast bear.id)).isOk

/- Rulings 2514–2517 (`Urborg, Tomb of Yawgmoth`):
Urborg makes every land on the battlefield a Swamp in addition to its other types
(gaining {T}: Add {B}); when Blood Moon / Magus of the Moon removes Urborg's abilities
(CR 613.8 dependency), Urborg does NOT turn lands into Swamps regardless of timestamps! -/
#guard
  let g0 := addPermanent (addPermanent slzMain4 urborgTombOfYawgmoth ⟨0⟩ ⟨0⟩) plains ⟨1⟩ ⟨1⟩
  let pl := namedPermanent g0 "Plains"
  let urbOk := g0.hasSubtype pl .swamp && g0.hasSubtype pl .plains &&
    (g0.manaAbilityDefs pl).any (fun d => d.output == .fixed #[.colored .black]) &&
    (g0.manaAbilityDefs pl).any (fun d => d.output == .fixed #[.colored .white])
  -- Add Blood Moon (nonbasic lands are Mountains, losing abilities) -> CR 613.8 dependency:
  -- Blood Moon applies before Urborg, stripping Urborg's static ability, so Plains is NOT a Swamp!
  let bloodMoon := fromOracle ["Blood Moon", "{2}{R}", "Enchantment", "Nonbasic lands are Mountains."]
  let gBm := addPermanent g0 bloodMoon ⟨0⟩ ⟨0⟩
  let plBm := namedPermanent gBm "Plains"
  let urbBm := namedPermanent gBm "Urborg, Tomb of Yawgmoth"
  let depOk := !gBm.hasSubtype plBm .swamp && gBm.hasSubtype urbBm .mountain &&
    !gBm.hasSubtype urbBm .swamp
  urbOk && depOk

/- Shared Suspend ruling (`Mox Tantalite`):
Cannot be cast from hand (no mana cost), can be suspended for {0} with 3 time counters! -/
#guard
  let g0 := addToHand slzMain4 moxTantalite ⟨0⟩
  let mt := handCardNamed g0 ⟨0⟩ "Mox Tantalite"
  let cantCast := !(g0.apply ⟨0⟩ (.cast mt.id)).isOk
  let g1 := mustApply g0 ⟨0⟩ (.suspend mt.id)
  let suspended := (g1.zoneObjects .exile).any fun o =>
    o.name == "Mox Tantalite" && o.status.time == 3
  cantCast && suspended

end Mtg.Engine.SlzRulingTests.Part4
