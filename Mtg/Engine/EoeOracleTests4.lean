import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternities
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Edge of Eternities (EOE) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for official Gatherer EOE Oracle
rulings `5229–5294`.
-/

namespace Mtg.Engine.EoeRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eoeMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def advanceToPlayerMain4 (g : Game) (p : PlayerId) : Game :=
  let g1 := skipTo (passBoth g) .precombatMain 200
  if g1.activePlayer == p then g1
  else skipTo (passBoth g1) .precombatMain 200

private def addToExile4 (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p .exile

/-! ## 5229–5234, 5242–5243, 5245–5246, 5249, 5277 — Cost locks, cast triggers, timing, protection, batch draw -/

#guard (eoeRuling 5229).comment.contains "cost to activate Survey Mechan's last ability"
#guard (eoeRuling 5230).comment.contains "cost to cast Fungal Colossus, you may activate mana abilities"
#guard (eoeRuling 5231).comment.contains "Pinnacle Emissary's first ability resolves before the spell that caused it to trigger"
#guard (eoeRuling 5232).comment.contains "Playing the exiled card follows all normal timing restrictions"
#guard (eoeRuling 5233).comment.contains "protection will be unable to prevent combat damage while Frenzied Baloth is on the battlefield"
#guard (eoeRuling 5234).comment.contains "applies to an instruction to draw more than one card before any replacement effects apply to individual cards drawn"
#guard (eoeRuling 5242).comment.contains "Station Monitor's ability resolves before the spell that caused it to trigger"
#guard (eoeRuling 5243).comment.contains "If Station Monitor was the first spell you cast this turn, the next spell you cast this turn is your second spell"
#guard (eoeRuling 5245).comment.contains "Sunstar Lightsmith's ability resolves before the spell that caused it to trigger"
#guard (eoeRuling 5246).comment.contains "If Sunstar Lightsmith was the first spell you cast this turn, the next spell you cast this turn is your second spell"
#guard (eoeRuling 5249).comment.contains "The Endstone's first ability resolves before the spell that caused it to trigger"
#guard (eoeRuling 5277).comment.contains "If Uthros Psionicist was the first spell you cast this turn, the next spell you cast this turn is your second spell"

#guard
  -- 5231: Pinnacle Emissary's cast trigger still resolves and creates a 1/1 Drone even if the artifact spell is countered!
  let g0 := everyColor (everyColor (addToHand (addToHand (addPermanent eoeMain4 pinnacleEmissary ⟨0⟩ ⟨0⟩) nutrientBlock ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 4) ⟨1⟩ 4
  let nb := handCardNamed g0 ⟨0⟩ "Nutrient Block"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast nb.id)) ⟨0⟩ .pay
  let nbStackId := (g1.stack.find? (fun e => (g1.object! e.objectId).name == "Nutrient Block")).get!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let cs := handCardNamed g2 ⟨1⟩ "Counterspell"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ cs.id (.card nbStackId)) ⟨1⟩ .pay) 40
  let emissaryTriggered := !onBattlefield g3 "Nutrient Block" && onBattlefield g3 "Drone"
  -- 5277: Cast Uthros Psionicist (1st spell), then Grizzly Bears ({1}{G}, 2nd spell) costs only {G}!
  let gU0 := everyColor (addToHand (addToHand eoeMain4 uthrosPsionicist ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 4
  let up := handCardNamed gU0 ⟨0⟩ "Uthros Psionicist"
  let gU1 := Idle.settle (mustApply (mustApply gU0 ⟨0⟩ (.cast up.id)) ⟨0⟩ .pay) 40
  let gU2 := { gU1 with players := gU1.players.map fun pl => { pl with manaPool := {} } }
  let gU3 := withMana gU2 ⟨0⟩ .green 1
  let gb := handCardNamed gU3 ⟨0⟩ "Grizzly Bears"
  let gU4 := Idle.settle (mustApply (mustApply gU3 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay) 40
  let secondSpellDiscount := onBattlefield gU4 "Grizzly Bears" && (gU4.player ⟨0⟩).manaPool.total == 0
  emissaryTriggered && secondSpellDiscount

/-! ## 5235, 5238–5239, 5244, 5278 — Intervening-if end-step triggers -/

#guard (eoeRuling 5235).comment.contains "Ragost's last ability will check as the end step starts to see if you gained life this turn"
#guard (eoeRuling 5238).comment.contains "void abilities are triggered abilities with intervening if clauses"
#guard (eoeRuling 5239).comment.contains "Sothera's last ability will check as your end step starts to see if any player controls no creatures"
#guard (eoeRuling 5244).comment.contains "Sunstar Chaplain's first ability will check as your end step starts to see if you control two or more tapped creatures"
#guard (eoeRuling 5278).comment.contains "Vaultguard Trooper's ability will check as your end step starts to see if you control two or more tapped creatures"

#guard
  -- 5235: Tapped Ragost does NOT untap at end step if you haven't gained life, DOES untap if you gained life!
  let g0 := addPermanent eoeMain4 ragostDeftGastronaut ⟨0⟩ ⟨0⟩
  let rag0 := namedPermanent g0 "Ragost, Deft Gastronaut"
  let gNoLife := skipTo (g0.becomeTapped rag0) .end 40
  let stayedTapped := (namedPermanent gNoLife "Ragost, Deft Gastronaut").status.tapped
  let gGain := (g0.becomeTapped rag0).gainLife ⟨0⟩ 1
  let gWithLife := Idle.settle (skipTo gGain .end 40) 40
  let untappedWithLife := !(namedPermanent gWithLife "Ragost, Deft Gastronaut").status.tapped
  -- 5244: Sunstar Chaplain does NOT trigger at end step with 1 tapped creature, DOES trigger with 2 tapped creatures!
  let gC0 := addPermanent (addPermanent eoeMain4 sunstarChaplain ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let sc0 := namedPermanent gC0 "Sunstar Chaplain"
  let gb0 := namedPermanent gC0 "Grizzly Bears"
  let gOneTap := skipTo (gC0.becomeTapped sc0) .end 40
  let noCounterOneTap := counters gOneTap "Sunstar Chaplain" == 0 && counters gOneTap "Grizzly Bears" == 0
  let gTwoTap0 := (gC0.becomeTapped sc0).becomeTapped gb0
  let gTwoTap1 := skipToPending gTwoTap0 (.chooseTargets ⟨0⟩) 40
  let gTwoTap2 := Idle.settle (mustApply gTwoTap1 ⟨0⟩ (.target (.permanent sc0.id))) 40
  let gotCounterTwoTap := counters gTwoTap2 "Sunstar Chaplain" == 1
  stayedTapped && untappedWithLife && noCounterOneTap && gotCounterTwoTap

/-! ## 5236–5237, 5240–5241 — `Starfield Vocalist` (replacement effects vs. ETB triggers) & Lander fizzle -/

#guard (eoeRuling 5236).comment.contains "Replacement effects are unaffected by Starfield Vocalist's first ability"
#guard (eoeRuling 5237).comment.contains "The Lander token won't be created"
#guard (eoeRuling 5240).comment.contains "affects a permanent's own \"enters\" triggered abilities as well as other triggered abilities"
#guard (eoeRuling 5241).comment.contains "doesn't copy the triggered ability; it just causes the ability to trigger an additional time"

#guard
  -- 5236: Dockworker Drone entering with Starfield Vocalist on battlefield still gets ONLY 1 +1/+1 counter (replacement effect)!
  let g0 := everyColor (addToHand (addPermanent eoeMain4 starfieldVocalist ⟨0⟩ ⟨0⟩) dockworkerDrone ⟨0⟩) ⟨0⟩ 4
  let dd := handCardNamed g0 ⟨0⟩ "Dockworker Drone"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  counters g1 "Dockworker Drone" == 1

/-! ## 5247–5251 — `Syr Vondam`, `Tapestry Warden`, `Loading Zone`, Station charge-counter dynamic abilities -/

#guard (eoeRuling 5247).comment.contains "It won't trigger if a creature card is put into exile from another zone"
#guard (eoeRuling 5248).comment.contains "don't actually change any creature's power"
#guard (eoeRuling 5250).comment.contains "The Loading Zone is for immediate loading and unloading only"
#guard (eoeRuling 5251).comment.contains "gets charge counters due to some other effect (such as proliferate) or loses charge counters somehow"

#guard
  -- 5247: Syr Vondam does NOT trigger when a creature card is exiled from graveyard,
  -- DOES trigger (+1/+1 counter + 1 life) when another creature you control is exiled from battlefield!
  let g0 := addToGraveyard (addPermanent (addPermanent eoeMain4 syrVondamSunstarExemplar ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩
  let cwGy := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  let life0 := life g0 ⟨0⟩
  let g1 := Idle.settle (g0.move cwGy.id .exile).1 40
  let noGyTrigger := counters g1 "Syr Vondam, Sunstar Exemplar" == 0 && life g1 ⟨0⟩ == life0
  let gb := namedPermanent g1 "Grizzly Bears"
  let g2 := Idle.settle (g1.move gb.id .exile).1 40
  let bfExileTriggered := counters g2 "Syr Vondam, Sunstar Exemplar" == 1 && life g2 ⟨0⟩ == life0 + 1
  -- 5251: Removing charge counters from an 8-counter Atmospheric Greenhouse turns it back into a noncreature Spacecraft!
  let gS0 := addPermanent eoeMain4 atmosphericGreenhouse ⟨0⟩ ⟨0⟩
  let ag0 := namedPermanent gS0 "Atmospheric Greenhouse"
  let gS1 := gS0.addCounters ag0 .charge 8
  let ag1 := namedPermanent gS1 "Atmospheric Greenhouse"
  let isCreatureAt8 := gS1.isCreature ag1
  let gS2 := gS1.recordRemoveCounters ag1.id .charge 2
  let notCreatureAt6 := !gS2.isCreature (namedPermanent gS2 "Atmospheric Greenhouse")
  noGyTrigger && bfExileTriggered && isCreatureAt8 && notCreatureAt6

/-! ## 5252–5254 — `Cosmogoyf`, `Harmonious Grovestrider` all-zones CDA & `Ragost` retains types/abilities -/

#guard (eoeRuling 5252).comment.contains "If Cosmogoyf is in exile, its ability will count itself"
#guard (eoeRuling 5253).comment.contains "defines Harmonious Grovestrider's power and toughness works in all zones"
#guard (eoeRuling 5254).comment.contains "The artifacts retain any types, subtypes, supertypes, and abilities they have"

#guard
  -- 5252: Cosmogoyf in exile counts itself (+ 2 other owned cards in exile = 3/4 in exile)!
  let g0 := addToExile4 (addToExile4 (addToExile4 eoeMain4 cosmogoyf ⟨0⟩) grizzlyBears ⟨0⟩) crawWurm ⟨0⟩
  let cgEx := (g0.objects.find? (fun o => o.zone == .exile && o.name == "Cosmogoyf")).get!
  let cosmoInExile := g0.power cgEx == 3 && g0.toughness cgEx == 4
  -- 5253: Harmonious Grovestrider in hand has P/T equal to lands you control (3 lands -> 3/3 in hand)!
  let gH0 := addToHand (addPermanent (addPermanent (addPermanent eoeMain4 forest ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) harmoniousGrovestrider ⟨0⟩
  let hgHand := handCardNamed gH0 ⟨0⟩ "Harmonious Grovestrider"
  let grovestriderInHand := gH0.power hgHand == 3 && gH0.toughness hgHand == 3
  -- 5254: Ragost makes All-Fates Scroll a Food while keeping Artifact type and its mana ability!
  let gR0 := addPermanent (addPermanent eoeMain4 ragostDeftGastronaut ⟨0⟩ ⟨0⟩) allFatesScroll ⟨0⟩ ⟨0⟩
  let afs := namedPermanent gR0 "All-Fates Scroll"
  let ragostKeepsTypes := gR0.isArtifact afs && gR0.hasSubtype afs .food &&
    (gR0.activatedAbilitiesOf afs).size >= 3
  cosmoInExile && grovestriderInHand && ragostKeepsTypes

/-! ## 5255–5264 — Bracelet lock, Layer-7b overwrite, Icetill Explorer, Moonlit Meditation, Tezzeret/Labship, Blade of the Swarm, Unravel -/

#guard (eoeRuling 5255).comment.contains "cost of the activated ability granted by The Dominion Bracelet is locked in before costs are paid"
#guard (eoeRuling 5256).comment.contains "Atomic Microsizer's second ability will overwrite any previous effects that set the creature's power and toughness"
#guard (eoeRuling 5257).comment.contains "Genemorph Imago's landfall ability will overwrite any previous effects that set the creature's power and toughness"
#guard (eoeRuling 5258).comment.contains "effect of Icetill Explorer's first ability is cumulative with similar effects"
#guard (eoeRuling 5259).comment.contains "Moonlit Meditation's last ability applies before anything that modifies how those tokens enter"
#guard (eoeRuling 5260).comment.contains "can apply to any token, not just artifact or creature tokens"
#guard (eoeRuling 5261).comment.contains "doesn't remove any abilities, types, subtypes, or supertypes the artifact has"
#guard (eoeRuling 5262).comment.contains "target any card in exile that has the warp ability"
#guard (eoeRuling 5263).comment.contains "mana value of a spell isn't changed by alternative costs, cost increases, or cost reductions"
#guard (eoeRuling 5264).comment.contains "doesn't matter how long it's been a creature, just how long it's been on the battlefield"

#guard
  -- 5257: Genemorph Imago sets Craw Wurm (with +1/+1 counter) base P/T to 3/3 -> +1/+1 counter still applies (net 4/4)!
  let g0 := addPermanent (addPermanent (addToHand eoeMain4 forest ⟨0⟩) genemorphImago ⟨0⟩ ⟨0⟩) crawWurm ⟨0⟩ ⟨0⟩
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := g0.addCounters cw .plusOnePlusOne 1
  let f := handCardNamed g1 ⟨0⟩ "Forest"
  let g2 := mustApply g1 ⟨0⟩ (.playLand f.id)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent cw.id))) 40
  let imagoOverwriteOk := g3.power (namedPermanent g3 "Craw Wurm") == 4 &&
    g3.toughness (namedPermanent g3 "Craw Wurm") == 4
  -- 5258: Icetill Explorer lets you play 2 lands on your turn (including a land from your graveyard)!
  let gI0 := addToGraveyard (addToHand (addPermanent eoeMain4 icetillExplorer ⟨0⟩ ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩
  let f1 := handCardNamed gI0 ⟨0⟩ "Forest"
  let gI1 := Idle.settle (mustApply gI0 ⟨0⟩ (.playLand f1.id)) 40
  let plGy := namedGraveyardCard gI1 ⟨0⟩ "Plains"
  let gI2 := Idle.settle (mustApply gI1 ⟨0⟩ (.playLand plGy.id)) 40
  let icetillTwoLands := onBattlefield gI2 "Forest" && onBattlefield gI2 "Plains"
  -- 5263: Fungal Colossus (MV 7) cast for {3}{G} (4 mana < MV 7) countered by Unravel -> caster of Unravel draws a card!
  let gU0 := everyColor (addToHand (addToHand (addPermanent (addPermanent (addPermanent eoeMain4 forest ⟨0⟩ ⟨0⟩) plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) fungalColossus ⟨0⟩) unravel ⟨1⟩) ⟨1⟩ 4
  let gU1 := withMana gU0 ⟨0⟩ .green 4
  let fc := handCardNamed gU1 ⟨0⟩ "Fungal Colossus"
  let gU2 := mustApply (mustApply gU1 ⟨0⟩ (.cast fc.id)) ⟨0⟩ .pay
  let fcStackId := (gU2.stack.find? (fun e => (gU2.object! e.objectId).name == "Fungal Colossus")).get!.objectId
  let gU3 := mustApply gU2 ⟨0⟩ .pass
  let unr := handCardNamed gU3 ⟨1⟩ "Unravel"
  let gU4 := Idle.settle (mustApply (proposeTargeted gU3 ⟨1⟩ unr.id (.card fcStackId)) ⟨1⟩ .pay) 40
  let unravelDrew := !onBattlefield gU4 "Fungal Colossus" && (gU4.handObjects ⟨1⟩).size == 1
  imagoOverwriteOk && icetillTwoLands && unravelDrew

/-! ## 5265–5276 — Printed-only copies, X-once-at-resolution, and LKI triggers -/

#guard (eoeRuling 5265).comment.contains "copies exactly what was printed on the original permanent and nothing else"
#guard (eoeRuling 5266).comment.contains "copy exactly what was printed on the original permanent and nothing else"
#guard (eoeRuling 5267).comment.contains "The value of X is calculated only once, as Cerebral Download resolves"
#guard (eoeRuling 5268).comment.contains "The value of X is calculated only once, as Consult the Star Charts resolves"
#guard (eoeRuling 5269).comment.contains "The value of X is calculated only once, as Famished Worldsire's last ability resolves"
#guard (eoeRuling 5270).comment.contains "The value of X is calculated only once, as Focus Fire resolves"
#guard (eoeRuling 5271).comment.contains "The value of X is calculated only once, as Hemosymbic Mite's ability resolves"
#guard (eoeRuling 5272).comment.contains "The value of X is calculated only once, as Monoist Circuit-Feeder's last ability resolves"
#guard (eoeRuling 5273).comment.contains "The value of X is calculated only once, as Ouroboroid's ability resolves"
#guard (eoeRuling 5274).comment.contains "The value of X is determined only once, as All-Fates Scroll's last ability resolves"
#guard (eoeRuling 5275).comment.contains "permanent's mana value as it last existed on the battlefield"
#guard (eoeRuling 5276).comment.contains "sacrificed creature's power as it last existed on the battlefield"

#guard
  -- 5266: Devastating Onslaught copying a tapped Grizzly Bears with a +1/+1 counter creates an UNTAPPED 2/2 with 0 counters!
  let g0 := everyColor (addPermanent (addToHand eoeMain4 devastatingOnslaught ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let g1 := (g0.addCounters bears0 .plusOnePlusOne 1).becomeTapped bears0
  let dev := handCardNamed g1 ⟨0⟩ "Devastating Onslaught"
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast dev.id)) ⟨0⟩ (.chooseX 1)) ⟨0⟩ (.target (.permanent bears0.id))
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .pay) 40
  let copyBear := (g3.battlefield.filter (fun o => o.name == "Grizzly Bears" && o.id != bears0.id))[0]!
  let printedCopyOk := !copyBear.status.tapped && copyBear.status.counterCount .plusOnePlusOne == 0 &&
    g3.power copyBear == 2 && g3.toughness copyBear == 2
  -- 5273: Ouroboroid (1/3) puts 1 +1/+1 counter on each creature you control at beginning of combat!
  let gO0 := addPermanent (addPermanent eoeMain4 ouroboroid ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gO1 := skipTo gO0 .declareAttackers 40
  let ouroboroidOk := counters gO1 "Ouroboroid" == 1 && counters gO1 "Grizzly Bears" == 1
  printedCopyOk && ouroboroidOk

/-! ## 5279–5294 — Cryoshatter LTB, Bracelet choices, Gene Pollinator, Food single-sac, Roving Actuator, Attack target, Selfcraft Mechan, Singularity Rupture, Worldsire, Play timing, Mutinous Massacre -/

#guard (eoeRuling 5279).comment.contains "even if Cryoshatter has left the battlefield or is somehow enchanting a different creature"
#guard (eoeRuling 5280).comment.contains "make all choices and decisions that player is allowed to make or is told to make during that turn"
#guard (eoeRuling 5281).comment.contains "You must have controlled Gene Pollinator continuously since the beginning of your most recent turn"
#guard (eoeRuling 5282).comment.contains "can't sacrifice Dubious Delicacy to activate one of its own abilities and also"
#guard (eoeRuling 5283).comment.contains "can't sacrifice a Nutrient Block to activate its own last ability and also"
#guard (eoeRuling 5284).comment.contains "can't sacrifice a single Food to pay the cost of its own ability and also"
#guard (eoeRuling 5285).comment.contains "cast the copy while Roving Actuator's ability is resolving and still on the stack"
#guard (eoeRuling 5286).comment.contains "choose the player, planeswalker, or battle the creature you put onto the battlefield is attacking"
#guard (eoeRuling 5287).comment.contains "choose the player, planeswalker, or battle the token is attacking"
#guard (eoeRuling 5288).comment.contains "a second \"reflexive\" ability triggers when you sacrifice an artifact this way"
#guard (eoeRuling 5289).comment.contains "You don't have to choose any targets for Singularity Rupture"
#guard (eoeRuling 5290).comment.contains "may choose not to sacrifice any lands for the devour land ability"
#guard (eoeRuling 5291).comment.contains "cast with the permission granted by Territorial Bruntar's landfall ability"
#guard (eoeRuling 5292).comment.contains "played with the permission granted by Memorial Vault's ability"
#guard (eoeRuling 5293).comment.contains "played with the permission granted by Possibility Technician's first ability"
#guard (eoeRuling 5294).comment.contains "You'll untap all creatures, including those you already control. They'll also gain haste even if they were already untapped"

#guard
  -- 5281: Summoning-sick Gene Pollinator CANNOT activate its {T} ability;
  -- an old Gene Pollinator CAN tap a summoning-sick Craw Wurm to add mana!
  let g0 := everyColor (addToHand (addPermanent eoeMain4 grizzlyBears ⟨0⟩ ⟨0⟩) genePollinator ⟨0⟩) ⟨0⟩ 4
  let gpHand := handCardNamed g0 ⟨0⟩ "Gene Pollinator"
  let gSick := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gpHand.id)) ⟨0⟩ .pay) 40
  let gp0 := namedPermanent gSick "Gene Pollinator"
  let sickCantActivate := match gSick.apply ⟨0⟩ (.activateManaAbility gp0.id 0 #[.colored .green] #[(namedPermanent gSick "Grizzly Bears").id]) with | .error _ => true | .ok _ => false
  let g1 := advanceToPlayerMain4 gSick ⟨0⟩
  let g2 := everyColor (addToHand g1 crawWurm ⟨0⟩) ⟨0⟩ 6
  let cwHand := handCardNamed g2 ⟨0⟩ "Craw Wurm"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast cwHand.id)) ⟨0⟩ .pay) 40
  let gp1 := namedPermanent g3 "Gene Pollinator"
  let cwSick := namedPermanent g3 "Craw Wurm"
  let poolBefore := (g3.player ⟨0⟩).manaPool.total
  let g5 := mustApply g3 ⟨0⟩ (.activateManaAbility gp1.id 0 #[.colored .green] #[cwSick.id])
  let oldCanTapSick := cwSick.status.summoningSick &&
    (g5.player ⟨0⟩).manaPool.total == poolBefore + 1 &&
    (namedPermanent g5 "Craw Wurm").status.tapped
  -- 5288: Selfcraft Mechan sacrifices Nutrient Block -> reflexive trigger puts +1/+1 counter & draws (plus NB draw = 2)!
  let gM0 := everyColor (addPermanent (addToHand eoeMain4 selfcraftMechan ⟨0⟩) nutrientBlock ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let sm := handCardNamed gM0 ⟨0⟩ "Selfcraft Mechan"
  let nb := namedPermanent gM0 "Nutrient Block"
  let gM1 := passBoth (mustApply (mustApply gM0 ⟨0⟩ (.cast sm.id)) ⟨0⟩ .pay)
  let gM2 := passBoth gM1
  let gM3 := match gM2.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply gM2 ⟨0⟩ (.choosePermanents #[nb.id])
    | _ => gM2
  let gM5 := Idle.settle gM3 40
  let smBf := namedPermanent gM5 "Selfcraft Mechan"
  let gM6 := match gM5.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gM5 ⟨0⟩ (.target (.permanent smBf.id))) 40
    | _ => gM5
  let selfcraftOk := !onBattlefield gM6 "Nutrient Block" &&
    counters gM6 "Selfcraft Mechan" == 1 &&
    (gM6.handObjects ⟨0⟩).size == 2
  -- 5294: Mutinous Massacre choosing "odd" keeps Grizzly Bears (MV 2), untaps it AND gives it haste!
  let gMM0 := everyColor (addPermanent (addToHand eoeMain4 mutinousMassacre ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let gbMM := namedPermanent gMM0 "Grizzly Bears"
  let gMM1 := gMM0.becomeTapped gbMM
  let mm := handCardNamed gMM1 ⟨0⟩ "Mutinous Massacre"
  let gMM2 := passBoth (mustApply (mustApply gMM1 ⟨0⟩ (.cast mm.id)) ⟨0⟩ .pay)
  let gMM3 := match gMM2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply gMM2 ⟨0⟩ (.chooseMode 0)) 40
    | _ => Idle.settle gMM2 40
  let gbAfter := namedPermanent gMM3 "Grizzly Bears"
  let massacreOk := onBattlefield gMM3 "Grizzly Bears" &&
    !gbAfter.status.tapped && gMM3.hasSimpleKeyword gbAfter .haste
  sickCantActivate && oldCanTapSick && selfcraftOk && massacreOk

end Mtg.Engine.EoeRulingTests
