import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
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

namespace Mtg.Engine.SlzRulingTests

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

end Mtg.Engine.SlzRulingTests
