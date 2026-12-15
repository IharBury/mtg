import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.DemoFixtures
import Mtg.Engine.Tests.RealityFractureFixtures
import Mtg.Engine.Tests.RulingFixtures
import Mtg.Demo.Render
import Mtg.Demo.Shortcuts

/-!
# Compile-time tests for console rendering (Part B).
-/

namespace Mtg.Demo.RenderTestsB

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game hiding snapshot
open Mtg.Engine.Tests
open Mtg.Demo.Render

-- Creature spells on the stack print types and P/T (CR 205.1a / 208.2).
#guard
  let g := paidGuide
  let o := g.object! g.stack.back!.objectId
  g.isCreature o &&
    g.typeLine o == "Creature — Elf Scout" &&
    g.power o == 3 && g.toughness o == 4 &&
    mentions (stackBlock g) "Creature — Elf Scout" &&
    mentions (stackBlock g) "3/4" &&
    mentions (zoneBlock g .stack) "Creature — Elf Scout" &&
    mentions (zoneBlock g .stack) "3/4" &&
    mentions (snapshot g) "Creature — Elf Scout" &&
    mentions (stackObjectLine g g.stack.back!) "Creature — Elf Scout 3/4"
#guard
  let g := proposedOgre
  let o := g.object! g.stack.back!.objectId
  g.typeLine o == "Creature — Ogre" &&
    g.power o == 2 && g.toughness o == 2 &&
    mentions (stackBlock g) "Creature — Ogre" &&
    mentions (stackBlock g) "2/2"
#guard
  let g := paidGandalf
  let o := g.object! g.stack.back!.objectId
  g.typeLine o == "Legendary Creature — Avatar Wizard" &&
    g.power o == 4 && g.toughness o == 3 &&
    mentions (stackBlock g) "Legendary Creature — Avatar Wizard" &&
    mentions (stackBlock g) "4/3" &&
    mentions (stackBlock g) "reach"
-- CDA power/toughness still apply on the stack (CR 604.3).
#guard
  let g := paidPathmaker
  let o := g.object! g.stack.back!.objectId
  g.typeLine o == "Creature — Elf Ranger" &&
    g.power o == 2 && g.toughness o == 2 &&
    mentions (stackBlock g) "Creature — Elf Ranger" &&
    mentions (stackBlock g) "2/2"
-- Noncreature spells and stacked abilities omit creature types and P/T.
#guard !mentions (stackBlock proposedBolt) "Creature"
#guard !mentions (stackBlock proposedBauble) "Creature"
#guard
  let g := guideEntered
  !mentions (stackBlock g) "Creature — Elf Scout" &&
    !mentions (stackBlock g) "3/4"

#guard mentions (stackBlock guideEntered) "Galadhrim Guide's ability"
#guard mentions (stackBlock guideEntered) "When this permanent enters, scry 2"
#guard
  let g := guideEntered
  let guide := namedPermanent g "Galadhrim Guide"
  mentions (stackBlock g) s!"*source {guide.id} Galadhrim Guide*" &&
    mentions (zoneBlock g .stack) s!"*source {guide.id} Galadhrim Guide*" &&
    mentions (objectLine g guide) "3/4"
#guard mentions (header guideScrying) "scry 2"
#guard mentions (snapshot guideScrying) "Looking at (scry 2, top last):"
#guard
  let g := guideKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 2
  match looked[0]?, looked[1]? with
  | some forestId, some elvesId =>
    mentions (zoneBlock g (.library ⟨0⟩)) "looking at (top last)" &&
      mentions (zoneBlock g (.library ⟨0⟩)) "Forest" &&
      mentions (zoneBlock g (.library ⟨0⟩)) "Llanowar Elves" &&
      mentions (zoneBlock g (.library ⟨0⟩)) (toString forestId) &&
      mentions (zoneBlock g (.library ⟨0⟩)) (toString elvesId)
  | _, _ => false

#guard mentions (stackBlock lookoutAttackDeclared) "Lothlórien Lookout's ability"
#guard mentions (stackBlock lookoutAttackDeclared) "Whenever this creature attacks, scry 1"
#guard !mentions (stackBlock lookoutAttackDeclared) "When this permanent enters"
#guard
  let g := lookoutAttackDeclared
  let src := namedPermanent g "Lothlórien Lookout"
  mentions (stackBlock g) s!"*source {src.id} Lothlórien Lookout*" &&
    mentions (objectLine g src) "1/3"
#guard mentions (header lookoutScrying) "scry 1"
#guard mentions (snapshot lookoutScrying) "Looking at (scry 1, top last):"
#guard
  let g := lookoutKnownScrying
  let looked := g.scryLookedIds ⟨0⟩ 1
  match looked[0]? with
  | some forestId =>
    mentions (zoneBlock g (.library ⟨0⟩)) "looking at (top last)" &&
      mentions (zoneBlock g (.library ⟨0⟩)) "Forest" &&
      mentions (zoneBlock g (.library ⟨0⟩)) (toString forestId)
  | none => false

#guard mentions (stackBlock visionaryEntered) "Elvish Visionary's ability"
#guard mentions (stackBlock visionaryEntered) "When this permanent enters, draw a card"
#guard
  let g := visionaryEntered
  let visionary := namedPermanent g "Elvish Visionary"
  mentions (stackBlock g) s!"*source {visionary.id} Elvish Visionary*" &&
    mentions (zoneBlock g .stack) s!"*source {visionary.id} Elvish Visionary*" &&
    mentions (objectLine g visionary) "1/1"
#guard
  let g := visionaryDrew
  mentions (zoneBlock g (.hand ⟨0⟩)) "Forest" &&
    (changedZones visionaryKnownLib g).contains (.hand ⟨0⟩) &&
    (changedZones visionaryKnownLib g).contains (.library ⟨0⟩)

#guard mentions (stackBlock woodElvesEntered) "Wood Elves's ability"
#guard mentions (stackBlock woodElvesEntered) "When this permanent enters, search your library for a Forest card"
#guard
  let g := woodElvesEntered
  let elves := namedPermanent g "Wood Elves"
  mentions (stackBlock g) s!"*source {elves.id} Wood Elves*" &&
    mentions (zoneBlock g .stack) s!"*source {elves.id} Wood Elves*" &&
    mentions (objectLine g elves) "1/1"
#guard
  let g := woodElvesResolved
  mentions (zoneBlock g .battlefield) "Forest" &&
    (changedZones woodElvesKnownLib g).contains .battlefield &&
    (changedZones woodElvesKnownLib g).contains (.library ⟨0⟩)

#guard
  let g := archAndElves
  mentions (objectLine g (namedPermanent g "Llanowar Elves")) "2/2" &&
    mentions (objectLine g (namedPermanent g "Elvish Archdruid")) "2/2" &&
    mentions (objectFaceExtras g (namedPermanent g "Elvish Archdruid"))
      "Other Elf creatures you control get +1/+1" &&
    mentions (objectFaceExtras g (namedPermanent g "Elvish Archdruid"))
      "{T}: Add {G} for each Elf you control"
#guard
  let g := tappedArchAndElves
  mentions (objectLine g (namedPermanent g "Elvish Archdruid")) "(tapped)" &&
    mentions (playerBlock g (g.player ⟨0⟩)) "{G}×2"

#guard mentions (header proposedCratermaker) "choose a mode (CR 601.2b"
#guard mentions (header proposedStature) "choose a value for X (CR 107.3a / 601.2b"
#guard mentions (header cratermakerModeChosen) "choose targets (CR 601.2c"
#guard pendingCostNotation cratermakerTargeted == some "{1}, Sacrifice"
#guard pendingCostLine cratermakerTargeted == some "Cost: {1}, Sacrifice"
#guard mentions (header cratermakerTargeted) "cost {1}, Sacrifice"
#guard (changedZones cratermakerTargeted paidCratermaker).contains .battlefield
#guard (changedZones cratermakerTargeted paidCratermaker).contains (.graveyard ⟨0⟩)
#guard (changedZones paidCratermaker resolvedCratermaker).contains (.graveyard ⟨1⟩)
#guard
  let g := paidCratermaker
  let srcId := (g.object! g.stack.back!.objectId).sourceId
  match srcId with
  | some id => mentions (stackBlock g) s!"*source {id}*"
  | none => false

#guard mentions (header proposedWarg) "choose a mode (CR 601.2b"
#guard mentions (header wargModeDestroy) "choose targets (CR 601.2c"
#guard
  let g := resolvedWargPump
  let bears := namedPermanent g "Grizzly Bears"
  mentions (objectLine g bears) "3/3" &&
    mentions (objectLine g bears) "+1/+1×1" &&
    mentions (objectLine g bears) "trample" &&
    mentions (objectLine g bears) "hexproof"
#guard
  let g := afterWargPumpCleanup
  let bears := namedPermanent g "Grizzly Bears"
  mentions (objectLine g bears) "3/3" &&
    mentions (objectLine g bears) "+1/+1×1" &&
    !mentions (objectLine g bears) "hexproof" &&
    !mentions (objectLine g bears) "trample"

#guard pendingCostNotation proposedHospitalityAnimate == some "{5}{G}{G}"
#guard pendingCostLine proposedHospitalityAnimate == some "Cost: {5}{G}{G}"
#guard mentions (header proposedHospitalityAnimate) "cost {5}{G}{G}"
#guard pendingCostNotation targetedEquip == some "{3}"
#guard pendingCostLine targetedEquip == some "Cost: {3}"

#guard mentions (header hospitalityLandPlayed) "choose targets (CR 601.2c"
#guard mentions (stackBlock hospitalityLandPlayed) "Beorn's Hospitality's ability"
#guard mentions (stackBlock hospitalityLandPlayed) "Whenever a land you control enters"
#guard !mentions (stackBlock hospitalityLandPlayed) "{5}{G}{G}"
#guard
  let g := hospitalityLandPlayed
  let src := namedPermanent g "Beorn's Hospitality"
  mentions (stackBlock g) s!"*source {src.id} Beorn's Hospitality*" &&
    !mentions (stackBlock g) "*targeting"
#guard
  let g := hospitalityLandfallTargeted
  let bears := namedPermanent g "Grizzly Bears"
  mentions (stackBlock g) s!"*targeting {bears.id} Grizzly Bears*" &&
    mentions (zoneBlock g .stack) s!"*targeting {bears.id} Grizzly Bears*" &&
    (changedZones hospitalityLandPlayed g).contains .stack
#guard
  let g := animatedHospitality
  let o := namedPermanent g "Beorn's Hospitality"
  mentions (objectLine g o) "Enchantment Creature" &&
    mentions (objectLine g o) "Bear" &&
    mentions (objectLine g o) "3/3"
#guard
  let g := hospitalityLandfallResolved
  let bears := namedPermanent g "Grizzly Bears"
  mentions (objectLine g bears) "3/3" &&
    mentions (objectLine g bears) "+1/+1×1"
#guard
  let g := pathmakerWithLands
  let o := namedPermanent g "Mirkwood Pathmaker"
  mentions (objectLine g o) "2/2"
#guard
  let g := pathmakerGrowsWithLand
  let o := namedPermanent g "Mirkwood Pathmaker"
  mentions (objectLine g o) "3/3"
#guard
  let g := pathmakerEntered
  let o := namedPermanent g "Mirkwood Pathmaker"
  mentions (objectLine g o) "2/2" &&
    mentions (objectLine g o) "(summoning sickness)"
#guard mentions (handLine pathmakerInHand
  (handCardNamed pathmakerInHand ⟨0⟩ "Mirkwood Pathmaker").id) "*/*"
#guard mentions mirkwoodPathmaker.summary "*/*"

#guard mentions (header gandalfEntered) "choose targets of this \"target\" word together (CR 601.2c"
#guard mentions (stackBlock gandalfEntered) "Gandalf, Spark Starter's ability"
#guard mentions (stackBlock gandalfEntered) "divided as you choose"
#guard mentions (stackBlock gandalfEntered) "When this permanent enters, this permanent deals 3 damage"
#guard
  let g := gandalfEntered
  let src := namedPermanent g "Gandalf, Spark Starter"
  mentions (stackBlock g) s!"*source {src.id} Gandalf, Spark Starter*" &&
    mentions (objectLine g src) "reach" &&
    mentions (objectLine g src) "4/3"
#guard mentions (objectLine flyerVsGandalf
  (namedPermanent flyerVsGandalf "Gandalf, Spark Starter")) "reach"
#guard !mentions (stackBlock gandalfEntered) "*targeting"
#guard mentions (stackBlock gandalfTargetedOpponent) "*targeting Nissa for 3*"
#guard mentions (zoneBlock gandalfTargetedOpponent .stack) "*targeting Nissa for 3*"
#guard (changedZones gandalfEntered gandalfTargetedOpponent).contains .stack
#guard
  let g := gandalfSplitAnnounced
  let bears := namedPermanent g "Grizzly Bears"
  mentions (stackBlock g) s!"*targeting Nissa for 2 and {bears.id} Grizzly Bears for 1*" &&
    !mentions (stackBlock g) "; then" &&
    (changedZones gandalfSplitSetup g).contains .stack

#guard mentions (header galionAttackDeclared) "choose targets (CR 601.2c"
#guard mentions (stackBlock galionAttackDeclared) "Galion, Elvenking's Butler's ability"
#guard mentions (stackBlock galionAttackDeclared) "base power and toughness"
#guard
  let g := galionAttackDeclared
  let src := namedPermanent g "Galion, Elvenking's Butler"
  mentions (stackBlock g) s!"*source {src.id} Galion, Elvenking's Butler*" &&
    mentions (objectLine g src) "4/4" &&
    !mentions (stackBlock g) "*targeting" &&
    !mentions (stackBlock g) "*no target"
#guard
  let g := galionTargeted
  let elves := namedPermanent g "Llanowar Elves"
  mentions (stackBlock g) s!"*targeting {elves.id} Llanowar Elves*" &&
    (changedZones galionAttackDeclared g).contains .stack
#guard
  let g := mustApply galionAttackDeclared ⟨0⟩ .decline
  mentions (stackBlock g) "*no target*" &&
    mentions (zoneBlock g .stack) "*no target*" &&
    (changedZones galionAttackDeclared g).contains .stack
#guard
  let g := galionResolved
  let elves := namedPermanent g "Llanowar Elves"
  mentions (objectLine g elves) "4/4"

#guard mentions (header oliphauntAttackDeclared) "choose targets (CR 601.2c"
#guard mentions (stackBlock oliphauntAttackDeclared) "Oliphaunt's ability"
#guard mentions (stackBlock oliphauntAttackDeclared) "+2/+0"
#guard mentions (stackBlock oliphauntAttackDeclared) "trample"
#guard !mentions (stackBlock oliphauntAttackDeclared) "Mountaincycling"
#guard
  let g := oliphauntAttackDeclared
  let src := namedPermanent g "Oliphaunt"
  mentions (stackBlock g) s!"*source {src.id} Oliphaunt*" &&
    mentions (objectLine g src) "6/4" &&
    mentions (objectLine g src) "trample"
#guard
  let g := oliphauntResolved
  let ogre := namedPermanent g "Gray Ogre"
  mentions (objectLine g ogre) "4/2" &&
    mentions (objectLine g ogre) "trample"
#guard
  let g := afterOliphauntCleanup
  let ogre := namedPermanent g "Gray Ogre"
  mentions (objectLine g ogre) "2/2" &&
    !mentions (objectLine g ogre) "trample"

#guard mentions (header titanEntered) "choose targets of this \"target\" word together (CR 601.2c"
#guard mentions (stackBlock titanEntered) "Inferno Titan's ability"
#guard mentions (stackBlock titanEntered) "divided as you choose"
#guard mentions (stackBlock titanEntered) "Whenever this creature enters or attacks"
#guard !mentions (stackBlock titanEntered) "When this permanent enters"
#guard !mentions (stackBlock titanEntered) "+1/+0"
#guard
  let g := titanEntered
  let src := namedPermanent g "Inferno Titan"
  mentions (stackBlock g) s!"*source {src.id} Inferno Titan*" &&
    mentions (objectLine g src) "6/6"
#guard mentions (header titanAttackDeclared) "choose targets of this \"target\" word together (CR 601.2c"
#guard mentions (stackBlock titanAttackDeclared) "Inferno Titan's ability"
#guard mentions (stackBlock titanAttackDeclared) "divided as you choose"
#guard mentions (stackBlock titanAttackDeclared) "Whenever this creature enters or attacks"
#guard
  let g := pumpedTitan
  let o := namedPermanent g "Inferno Titan"
  mentions (objectLine g o) "7/6"

#guard mentions (stackBlock paidGuttersnipeBolt) "Guttersnipe's ability"
#guard mentions (stackBlock paidGuttersnipeBolt) "instant or sorcery"
#guard mentions (stackBlock paidGuttersnipeBolt) "Lightning Bolt"
#guard
  let g := paidGuttersnipeBolt
  let src := namedPermanent g "Guttersnipe"
  mentions (stackBlock g) s!"*source {src.id} Guttersnipe*" &&
    mentions (objectLine g src) "2/2"
#guard
  let g := guttersnipeTriggerResolved
  mentions (playerBlock g (g.player ⟨1⟩)) "life 18"

#guard mentions (header elkEntered) "choose targets (CR 601.2c"
#guard mentions (stackBlock elkEntered) "Mirkwood Elk's ability"
#guard mentions (stackBlock elkEntered) "Elf card"
#guard mentions (stackBlock elkEntered) "Whenever this creature enters or attacks"
#guard !mentions (stackBlock elkEntered) "When this permanent enters"
#guard
  let g := elkEntered
  let src := namedPermanent g "Mirkwood Elk"
  let elf := namedGraveyardCard g ⟨0⟩ "Llanowar Elves"
  mentions (stackBlock g) s!"*source {src.id} Mirkwood Elk*" &&
    mentions (objectLine g src) "6/6" &&
    mentions (playerBlock g (g.player ⟨0⟩)) "Graveyard (1):" &&
    mentions (playerBlock g (g.player ⟨0⟩)) elf.name &&
    mentions (playerBlock g (g.player ⟨0⟩)) "{G}" &&
    mentions (playerBlock g (g.player ⟨0⟩)) "Creature — Elf Druid" &&
    mentions (playerBlock g (g.player ⟨0⟩)) "1/1" &&
    !mentions (stackBlock g) "*targeting"
#guard
  let g := elkTargeted
  let elf := namedGraveyardCard g ⟨0⟩ "Llanowar Elves"
  mentions (stackBlock g) s!"*targeting {elf.id} Llanowar Elves*" &&
    (changedZones elkEntered g).contains .stack
#guard mentions (header elkAttackDeclared) "choose targets (CR 601.2c"
#guard mentions (stackBlock elkAttackDeclared) "Mirkwood Elk's ability"
#guard mentions (stackBlock elkAttackDeclared) "Whenever this creature enters or attacks"
#guard
  let g := elkResolved
  mentions (playerBlock g (g.player ⟨0⟩)) "life 21" &&
    mentions (playerBlock g (g.player ⟨0⟩)) "Graveyard (0):"

#guard mentions (stackBlock paidTillAndTend) "Till and Tend"
#guard mentions (stackBlock paidTillAndTend) "additional land"
#guard mentions (zoneBlock resolvedTillAndTend .exile) "Beorn, Reluctant Host"
#guard mentions (zoneBlock resolvedTillAndTend .exile) "{4}{G}"
#guard mentions (zoneBlock resolvedTillAndTend .exile) "Legendary Creature"
#guard mentions (zoneBlock resolvedTillAndTend .exile) "5/5"
#guard resolvedTillAndTend.log.any (fun s => mentions s "may play an additional land this turn")
#guard mentions (objectLine resolvedExiledBeorn
  (namedPermanent resolvedExiledBeorn "Beorn, Reluctant Host")) "trample"

#guard mentions (stackBlock paidFireOfOrthanc) "Fire of Orthanc"
#guard mentions (stackBlock paidFireOfOrthanc) "artifact or land"
#guard mentions (stackBlock paidFireOfOrthanc) "can't block this turn"
#guard resolvedFireOfOrthanc.log.any (fun s => mentions s "Forest is destroyed")
#guard resolvedFireOfOrthanc.log.any (fun s =>
  mentions s "Creatures without flying can't block this turn")
#guard mentions (stackBlock attercopLandPlayed) "Attercop's ability"
#guard mentions (stackBlock attercopLandPlayed) "Whenever a land you control enters"
#guard mentions (stackBlock attercopLandPlayed) "+1/+1 until end of turn"
#guard
  let g := attercopLandPlayed
  let src := namedPermanent g "Attercop"
  mentions (stackBlock g) s!"*source {src.id} Attercop*" &&
    mentions (objectLine g src) "2/1" &&
    mentions (objectLine g src) "reach" &&
    mentions (objectLine g src) "deathtouch"
#guard
  let g := attercopLandfallResolved
  let o := namedPermanent g "Attercop"
  mentions (objectLine g o) "3/2"
#guard
  let g := afterAttercopCleanup
  let o := namedPermanent g "Attercop"
  mentions (objectLine g o) "2/1"
#guard mentions (objectLine flyerVsAttercop
  (namedPermanent flyerVsAttercop "Attercop")) "reach"

#guard pendingCostNotation targetedPassage == some "{4}, {T}"
#guard pendingCostLine targetedPassage == some "Cost: {4}, {T}"
#guard mentions (header proposedPassage) "choose targets (CR 601.2c"
#guard mentions (stackBlock paidPassage) "can't be blocked"
#guard mentions (stackBlock paidPassage) "Rogue's Passage's ability"
#guard
  let g := paidPassage
  let ogre := namedPermanent g "Gray Ogre"
  mentions (stackBlock g) s!"*targeting {ogre.id} Gray Ogre*" &&
    mentions (zoneBlock g .stack) s!"*targeting {ogre.id} Gray Ogre*"
#guard !mentions (stackBlock proposedQuarrel) "*targeting"
#guard mentions (header proposedQuarrel) "first \"target\" word"
#guard
  let g := quarrelSourceChosen
  let elves := namedPermanent g "Llanowar Elves"
  mentions (stackBlock g) s!"*targeting {elves.id} Llanowar Elves*" &&
    mentions (header g) "next \"target\" word" &&
    (changedZones proposedQuarrel g).contains .stack
#guard
  let g := targetedQuarrel
  let elves := namedPermanent g "Llanowar Elves"
  let bears := namedPermanent g "Grizzly Bears"
  mentions (stackBlock g) s!"*targeting {elves.id} Llanowar Elves; then {bears.id} Grizzly Bears*" &&
    mentions (zoneBlock g .stack) s!"*targeting {elves.id} Llanowar Elves; then {bears.id} Grizzly Bears*" &&
    !mentions (stackBlock g)
      s!"*targeting {elves.id} Llanowar Elves and {bears.id} Grizzly Bears*" &&
    (changedZones quarrelSourceChosen g).contains .stack
#guard mentions (header gazeProposed) "choose targets of this \"target\" word together (CR 601.2c"
#guard mentions (header proposedMeagerMeal) "first \"target\" word"
#guard mentions (header proposedMeagerMeal) "up to one target creature"
#guard mentions (header meagerMealCreatureChosen) "next \"target\" word"
#guard mentions (header meagerMealCreatureChosen) "target player"
#guard mentions (header meagerMealDeclinedCreature) "next \"target\" word"
#guard mentions (header meagerMealDeclinedCreature) "target player"
#guard
  let g := gazeOneTarget
  let bears := namedPermanent g "Grizzly Bears"
  mentions (stackBlock g) s!"*targeting {bears.id} Grizzly Bears*" &&
    !mentions (stackBlock g) "; then"
#guard
  let g := gazeTwoTargets
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  mentions (stackBlock g) s!"*targeting {bears.id} Grizzly Bears and {ogre.id} Gray Ogre*" &&
    !mentions (stackBlock g) "; then"
#guard
  let g := passageResolved
  mentions (objectLine g (namedPermanent g "Gray Ogre")) "can't be blocked"
#guard
  let g := afterPassageCleanup
  !mentions (objectLine g (namedPermanent g "Gray Ogre")) "can't be blocked"

#guard mentions smiteTheDeathless.summary "loses indestructible"
#guard mentions smiteTheDeathless.summary "exile it instead"
#guard
  let g := addPermanent started indestructibleBeast ⟨0⟩ ⟨0⟩
  mentions (objectLine g (lastPermanent g)) "indestructible"
#guard mentions (zoneBlock resolvedSmiteOnBears .exile) "Grizzly Bears"
#guard mentions (zoneBlock resolvedSmiteOnBears .exile) "{1}{G}"
#guard mentions (zoneBlock resolvedSmiteOnBears .exile) "Creature — Bear"
#guard mentions (zoneBlock resolvedSmiteOnBears .exile) "2/2"
#guard
  let g := resolvedSmiteOnWurm
  let w := namedPermanent g "Craw Wurm"
  mentions (objectLine g w) "dmg:3" &&
    mentions (objectLine g w) "exile if dies"
#guard
  let g := resolvedSmiteOnIndestructibleFlyer
  let o := namedPermanent g "Indestructible Flyer"
  mentions (objectLine g o) "flying" &&
    !mentions (objectLine g o) "indestructible" &&
    mentions (objectLine g o) "exile if dies" &&
    mentions (objectLine g o) "dmg:3"

#guard mentions (stackBlock wargFerociousDeclared) "Ravening Warg's ability"
#guard mentions (stackBlock wargFerociousDeclared) "power 4 or greater"
#guard mentions (stackBlock wargFerociousDeclared) "you gain 2 life"
#guard
  let g := wargFerociousDeclared
  let src := namedPermanent g "Ravening Warg"
  mentions (stackBlock g) s!"*source {src.id} Ravening Warg*" &&
    mentions (objectLine g src) "deathtouch" &&
    mentions (objectLine g src) "2/2"
#guard mentions (lifeLine (wargFerociousResolved.player ⟨0⟩)) "life 22"
#guard mentions (objectLine twoBearsBlockGollum
  (namedPermanent twoBearsBlockGollum "Gollum, Silent Slinker")) "menace"
#guard mentions (objectLine twoBearsBlockGollum
  (namedPermanent twoBearsBlockGollum "Gollum, Silent Slinker")) "blocked"

#guard mentions (stackBlock paidBilbosDeadlySlice) "Bilbo's Deadly Slice"
#guard mentions (stackBlock paidBilbosDeadlySlice) "Destroy target creature."
#guard
  let g := paidBilbosDeadlySlice
  let bears := namedPermanent g "Grizzly Bears"
  mentions (stackBlock g) s!"*targeting {bears.id} Grizzly Bears*"
#guard resolvedBilbosDeadlySlice.log.any (fun s =>
  mentions s "Grizzly Bears is destroyed")
#guard mentions (zoneBlock resolvedBilbosDeadlySlice (.graveyard ⟨1⟩)) "Grizzly Bears"

#guard mentions (stackBlock paidNightsWhisper) "Night's Whisper"
#guard mentions (stackBlock paidNightsWhisper) "draw 2 cards"
#guard mentions (stackBlock paidNightsWhisper) "lose 2 life"
#guard mentions (zoneBlock resolvedNightsWhisper (.hand ⟨0⟩)) "Swamp"
#guard mentions (zoneBlock resolvedNightsWhisper (.hand ⟨0⟩)) "Forest"
#guard mentions (lifeLine (resolvedNightsWhisper.player ⟨0⟩)) "life 18"
#guard resolvedNightsWhisper.log.any (fun s => mentions s "draws Swamp")
#guard resolvedNightsWhisper.log.any (fun s => mentions s "draws Forest")
#guard resolvedNightsWhisper.log.any (fun s => mentions s "loses 2 life (18 life)")

#guard mentions (header stirChooseAdditional) "choose an additional cost (CR 601.2b"
#guard mentions (header proposedTitania) "choose an additional cost (CR 601.2b"
#guard mentions (header titaniaPaidDiscard) "discard a card as an additional cost"
#guard mentions (header bladeMustSac) "sacrifice a creature"
#guard mentions (header stonyDiscarding) "discard a card"
#guard mentions (header gollumDeclareBlockers) "declare blockers"
#guard mentions (objectLine howlLifelink (namedPermanent howlLifelink "Raging Goblin"))
  "lifelink"

/-- Grant a “cast without paying its mana cost” exile permission (Thranduil's Decree). -/
def withFreeExileCast (g : Game) (name : String) (p : PlayerId) : Game :=
  match g.objects.find? (fun o => o.zone == .exile && o.name == name) with
  | none => g
  | some o =>
    g.createEffect (.playPermission o.id {
      player := p
      whileExiled := true
      withoutManaCost := true } 0)

def freeExileOgre : Game :=
  withFreeExileCast (insertObject started grayOgre ⟨1⟩ .exile) "Gray Ogre" ⟨0⟩

#guard
  match freeExileOgre.objects.find? (fun o => o.zone == .exile && o.name == "Gray Ogre") with
  | none => false
  | some o =>
    let line := exileLine freeExileOgre o
    mentions line "may be played by Chandra without paying its mana cost" &&
      mentions line "{2}{R}" &&
      exilePlayManaCost freeExileOgre o == "{0}" &&
      zoneLine freeExileOgre .exile o.id == line &&
      mentions (zoneBlock freeExileOgre .exile) "without paying its mana cost" &&
      mentions (snapshot freeExileOgre) "without paying its mana cost" &&
      freeExileOgre.playsWithoutPayingManaCost o

/-- A creature whose only ability costs `{2}` less (to `{0}`) if you control a
legendary creature. -/
def freeKnight : CardDef :=
  creature "Free Knight" (ManaCost.ofColor .white) #[.human, .knight] 1 1
    (oracleText :=
      "{2}: This creature gets +1/+1 until end of turn. This ability costs {2} less to activate if you control a legendary creature.")
    (activatedAbilities := #[
      activated (Effect.sourceGets 1 1) (ManaCost.ofGeneric 2)
        (costReductions := #[ActivationCostReduction.ifControlLegendary 2])])

def testLegend : CardDef :=
  legendaryCreature "Test Legend" (ManaCost.ofColor .white) #[.human] 1 1

def freeKnightAlone : Game :=
  addPermanent afterDraw freeKnight ⟨0⟩ ⟨0⟩

def freeKnightWithLegend : Game :=
  addPermanent freeKnightAlone testLegend ⟨0⟩ ⟨0⟩

#guard
  let o := namedPermanent freeKnightAlone "Free Knight"
  !freeKnightAlone.activatesWithoutPayingManaCost ⟨0⟩ o.printed.activatedAbilities[0]! &&
    !mentions (objectLine freeKnightAlone o) "without paying its mana cost"

#guard
  let o := namedPermanent freeKnightWithLegend "Free Knight"
  freeKnightWithLegend.activatesWithoutPayingManaCost ⟨0⟩ o.printed.activatedAbilities[0]! &&
    mentions (objectLine freeKnightWithLegend o) "may be activated without paying its mana cost" &&
    mentions (battlefieldBlock freeKnightWithLegend) "without paying its mana cost" &&
    mentions (snapshot freeKnightWithLegend) "without paying its mana cost"

#guard !mentions (objectLine prowlerReady (namedPermanent prowlerReady "Desolation Prowler"))
  "without paying its mana cost"

def freeKnightActivating : Game :=
  mustApply (readyMain freeKnightWithLegend) ⟨0⟩
    (.activate (namedPermanent freeKnightWithLegend "Free Knight").id 0)

#guard freeKnightActivating.pending == .none
#guard freeKnightActivating.stack.size == 1
#guard pendingCostNotation freeKnightActivating == none

def freeSacKnight : CardDef :=
  { freeKnight with
    name := "Free Sac Knight"
    activatedAbilities := #[
      activated (Effect.sourceGets 1 1) (ManaCost.ofGeneric 2)
        (sacrificeAnotherCreatureOrArtifact := true)
        (costReductions := #[ActivationCostReduction.ifControlLegendary 2])] }

def freeSacKnightWithLegend : Game :=
  addPermanent (addPermanent afterDraw freeSacKnight ⟨0⟩ ⟨0⟩) testLegend ⟨0⟩ ⟨0⟩

def freeSacKnightActivating : Game :=
  mustApply (readyMain freeSacKnightWithLegend) ⟨0⟩
    (.activate (namedPermanent freeSacKnightWithLegend "Free Sac Knight").id 0)

#guard pendingCostNotation freeSacKnightActivating == some "{0}, Sacrifice another creature or artifact"
#guard pendingCostLine freeSacKnightActivating == some "Cost: {0}, Sacrifice another creature or artifact"
#guard mentions (header freeSacKnightActivating) "cost {0}"
#guard mentions (snapshot freeSacKnightActivating) "Cost: {0}"

/-- A spell whose entire generic mana cost is waived if a creature died. -/
def freeCloud : CardDef :=
  creature "Free Cloud" (ManaCost.ofGeneric 3) #[.bat] 1 1
    (staticAbilities := #[.costReductionIfCreatureDied 3])

def freeCloudInHand : Game :=
  addToHand (readyMain (emptyHand afterDraw ⟨0⟩)) freeCloud ⟨0⟩

def freeCloudAfterDeath : Game :=
  freeCloudInHand.record (GameEvent.moved freeCloudInHand.turnNumber
    { id := some ⟨73⟩, controller := some ⟨1⟩, owner := ⟨1⟩, types := #[.creature] }
    .battlefield (.graveyard ⟨1⟩) (cause := .stateBased .lethalDamage))

#guard
  let o := handCardNamed freeCloudInHand ⟨0⟩ "Free Cloud"
  !freeCloudInHand.playsWithoutPayingManaCost o &&
    !mentions (handLine freeCloudInHand o.id) "without paying its mana cost"

#guard
  let o := handCardNamed freeCloudAfterDeath ⟨0⟩ "Free Cloud"
  freeCloudAfterDeath.playsWithoutPayingManaCost o &&
    mentions (handLine freeCloudAfterDeath o.id) "may be cast without paying its mana cost" &&
    mentions (playerBlock freeCloudAfterDeath (freeCloudAfterDeath.player ⟨0⟩))
      "without paying its mana cost" &&
    mentions (snapshot freeCloudAfterDeath) "without paying its mana cost"

-- Cosmic Cube's look is a controller choice: the header and looked-at
-- faces are shown to that player, not auto-cast.
#guard
  let g := cosmicCubePending
  mentions (header g) "may cast a looked-at spell" &&
    mentions (header g) "mana value ≤ 2" &&
    mentions (snapshot g) "Looking at (may cast, mana value ≤ 2, top last):" &&
    mentions (snapshot g) "Lightning Bolt" &&
    mentions (snapshot g (some ⟨1⟩)) "Looking at (may cast): (hidden)" &&
    !mentions (snapshot g (some ⟨1⟩)) "Lightning Bolt" &&
    (match scryLookBlock g (some ⟨1⟩) with
     | some s => mentions s "looking at cards"
     | none => false) &&
    !g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack)

-- Phase 3 (`TargetSpec`): `chooseTargetsPending` renders canonical `announcedPosNoun`
-- for multi-slot specs (Meager Meal: slot 0 -> slot 1) and the together-prompt for
-- single-slot multi-target specs (`twoNonlandsSharingType`).
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := readyMain (emptyHand afterDraw p0)
  let mealDef : CardDef := {
    name := "Render Meal"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := Effect.plusOneUpToOneAndPlayerGainsLife 2 }
  }
  let g1 := addToHand (addPermanent g0 grizzlyBears p0 p0) mealDef p0
  let mealId := (handCardNamed g1 p0 "Render Meal").id
  let bearId := (namedPermanent g1 "Grizzly Bears").id
  let gSlot0 := mustApply g1 p0 (.cast mealId)
  let gSlot1 := mustApply gSlot0 p0 (.target (.permanent bearId))
  let shareDef : CardDef := {
    name := "Render Twin Share"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        targets := .twoNonlandsSharingType
        body := .installEffect (.applyContinuous .indefinite (.target 0) (.exchangeControl (.target 1))) } }
  }
  let gSh0 := addToHand (addPermanent (addPermanent g0 grizzlyBears p0 p0) grayOgre ⟨1⟩ ⟨1⟩) shareDef p0
  let gShProp := mustApply gSh0 p0 (.cast (handCardNamed gSh0 p0 "Render Twin Share").id)
  mentions (chooseTargetsPending gSlot0 p0) "choose the first \"target\" word (up to one target creature" &&
    mentions (chooseTargetsPending gSlot1 p0) "choose the next \"target\" word (target player" &&
    mentions (chooseTargetsPending gShProp p0) "choose targets of this \"target\" word together"

-- Library search rendering (CR 701.23a / 400.2 / 724.5):
-- 1. Mandatory search displays the entire library (both eligible cards marked `*`
--    and non-matching cards) to the searching player and omniscient view, while
--    hiding library cards and eligible counts from opponents.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0) forest p0
  let gSearch := g0.beginLibrarySearch p0 isForestCard "a Forest card" (.battlefield false)
  let forestId := (gSearch.player p0).library[1]!
  let goblinId := (gSearch.player p0).library[0]!
  let selfBlock := (librarySearchBlock gSearch (some p0)).getD ""
  let oppBlock := (librarySearchBlock gSearch (some p1)).getD ""
  let selfSnap := snapshot gSearch (some p0)
  let oppSnap := snapshot gSearch (some p1)
  mentions selfBlock "CR 701.23a" &&
    mentions selfBlock "library will be shuffled" &&
    mentions selfBlock s!"* {forestId} Forest" &&
    mentions selfBlock s!"  {goblinId} Raging Goblin" &&
    !mentions selfBlock s!"* {goblinId}" &&
    mentions selfSnap s!"* {forestId} Forest" &&
    mentions selfSnap s!"  {goblinId} Raging Goblin" &&
    mentions oppBlock "(hidden)" &&
    !mentions oppBlock (toString forestId) &&
    !mentions oppBlock "Basic Land" &&
    !mentions oppBlock "Raging Goblin" &&
    !mentions oppSnap "Raging Goblin" &&
    mentions (header gSearch (some p1)) "searching library for a Forest card" &&
    !mentions (header gSearch (some p1)) "1 card(s)"

-- 2. A 0-match mandatory search on a non-empty library still displays every
--    card in the library and instructs `decline` to finish and shuffle.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) mountain p0) ragingGoblin p0
  let gSearch := g0.beginLibrarySearch p0 isForestCard "a Forest card" (.battlefield false)
  let block := (librarySearchBlock gSearch (some p0)).getD ""
  mentions block "no matching cards" &&
    mentions block "decline  finish searching" &&
    mentions block "Mountain" &&
    mentions block "Raging Goblin" &&
    mentions (header gSearch (some p0)) "no matching cards"

-- 3. Optional search prompts `accept` / `decline` WITHOUT revealing any library
--    cards; declining does not shuffle; accepting reveals the entire library.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0) forest p0
  let gOffer := g0.offerMaySearchBasics p0 1
  let offerBlock := (librarySearchBlock gOffer (some p0)).getD ""
  let offerSnap := snapshot gOffer (some p0)
  let gAccept := mustApply gOffer p0 .accept
  let acceptBlock := (librarySearchBlock gAccept (some p0)).getD ""
  mentions offerBlock "accept" &&
    mentions offerBlock "decline" &&
    mentions offerBlock "library is not shuffled" &&
    !mentions offerBlock "Forest" &&
    !mentions offerBlock "Raging Goblin" &&
    !mentions offerSnap "Raging Goblin" &&
    mentions acceptBlock "Forest" &&
    mentions acceptBlock "Raging Goblin" &&
    mentions acceptBlock "library will be shuffled"

-- 4. Multi-zone hand-and/or-library search hides the library until accepted;
--    declining shows only hand matches without the library; accepting shows both.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToHand (addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0) grizzlyBears p0
  let gOffer := g0.beginLibrarySearch p0 (·.isCreature) "a creature card"
    (.battlefield false) (alsoHand := true)
  let offerBlock := (librarySearchBlock gOffer (some p0)).getD ""
  let gHandOnly := mustApply gOffer p0 .decline
  let handBlock := (librarySearchBlock gHandOnly (some p0)).getD ""
  let gBoth := mustApply gOffer p0 .accept
  let bothBlock := (librarySearchBlock gBoth (some p0)).getD ""
  mentions offerBlock "search only your hand (library is not shuffled)" &&
    !mentions offerBlock "Raging Goblin" &&
    mentions handBlock "Grizzly Bears" &&
    mentions handBlock "library is not shuffled" &&
    !mentions handBlock "Raging Goblin" &&
    mentions bothBlock "Eligible in hand:" &&
    mentions bothBlock "Grizzly Bears" &&
    mentions bothBlock "Raging Goblin" &&
    mentions bothBlock "library will be shuffled"

-- 5. CR 724.5: a player controlling the searching player can see their library.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := addToLibraryTop (emptyLibrary afterDraw p0) forest p0
  let gCtrl := g0.setPlayerControl p1 p0
  let gSearch := gCtrl.beginLibrarySearch p0 isForestCard "a Forest card" (.battlefield false)
  canSeeSearch gSearch (some p1) p0 &&
    mentions ((librarySearchBlock gSearch (some p1)).getD "") "Forest"

-- 6. Graveyard-or-library search with 0 matching cards still prompts
--    `maySearchLibrary` without revealing the library; accepting shows the full unstarred library.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0
  let gOffer := g0.beginLibrarySearch p0
    (fun c => c.isArtifact && c.isCreature && c.manaValue ≤ 2)
    "an artifact creature card" (.battlefield false #[(.plusOnePlusOne, 2)])
    (alsoGraveyard := true)
  let offerBlock := (librarySearchBlock gOffer (some p0)).getD ""
  let gAccept := mustApply gOffer p0 .accept
  let acceptBlock := (librarySearchBlock gAccept (some p0)).getD ""
  mentions offerBlock "search only your graveyard (library is not shuffled)" &&
    !mentions offerBlock "Raging Goblin" &&
    mentions acceptBlock "no matching cards" &&
    mentions acceptBlock "Raging Goblin" &&
    !mentions acceptBlock "* " &&
    mentions (header gAccept (some p0)) "no matching cards"

-- 7. Warp Core ("you may search your library for a basic land card, reveal it,
--    put it into your hand, then shuffle") prompts accept/decline before
--    showing any library cards, whereas Loyal Tutor ("Search your library for a
--    planeswalker card, reveal it, then shuffle and put that card on top") is
--    mandatory and immediately displays the full library.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0) forest p0
  let gWarp := g0.applyTriggeredAbility p0 warpCore.triggeredAbilities[0]! none #[]
  let warpOffer := (librarySearchBlock gWarp (some p0)).getD ""
  let gWarpAcc := mustApply gWarp p0 .accept
  let warpSearch := (librarySearchBlock gWarpAcc (some p0)).getD ""
  let gTutor := g0.applyAbilityEffect p0 loyalTutor.spellEffect.get! #[]
  let tutorSearch := (librarySearchBlock gTutor (some p0)).getD ""
  (match gWarp.pending with | .resolutionChoice _ (.chooseBool _ _ _ _ (.maySearch { action := .finishSearch .hand .., .. } ..) ..) => true | _ => false) &&
    mentions warpOffer "do not search (library is not shuffled)" &&
    !mentions warpOffer "Forest" &&
    !mentions warpOffer "Raging Goblin" &&
    mentions warpSearch "Forest" &&
    mentions warpSearch "Raging Goblin" &&
    (match gTutor.pending with | .resolutionChoice _ (.chooseObjects { policy := .range _ 1 _ _, action := .finishSearch .topAfterShuffle .., .. }) => true | _ => false) &&
    mentions tutorSearch "Raging Goblin" &&
    mentions tutorSearch "Forest"

-- 8. Fblthp, Knows the Way uses the full-library choice with distinct-name
--    hinting instead of auto-resolving.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (emptyHand (emptyLibrary afterDraw p0) p0) ragingGoblin p0) forest p0) island p0
  let g0 := addPermanent g0 fblthpKnowsTheWay p0 p0
  let srcId := (namedPermanent g0 "Fblthp, Knows the Way").id
  let g0 := g0.record (GameEvent.announced g0.turnNumber srcId (x := some 2))
  let gSearch := g0.applyAbilityEffect p0 fblthpKnowsTheWay.triggeredAbilities[0]!.effect #[] (some srcId)
  let block := (librarySearchBlock gSearch (some p0)).getD ""
  (match gSearch.pending with | .resolutionChoice _ (.chooseObjects { policy := .range _ 2 _ true, action := .finishSearch .hand .., .. }) => true | _ => false) &&
    mentions block "with different names" &&
    mentions block "Forest" &&
    mentions block "Island" &&
    mentions block "Raging Goblin" &&
    mentions (header gSearch (some p0)) "with different names"

-- Permanent counter rendering (CR 122.1):
-- 1. `countersClause` omits zero-count entries, sums duplicates in canonical
--    `CounterKind.all` order, and every `CounterKind` renders on a permanent.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addPermanent started grizzlyBears p0 p0
  let bears0 := namedPermanent g0 "Grizzly Bears"
  let onlyZero : GameObject :=
    { bears0 with status := { counters := #[(.stun, 0), (.charge, 0)] } }
  let dupes : GameObject :=
    { bears0 with status := { counters := #[(.stun, 1), (.plusOnePlusOne, 2), (.stun, 2), (.shield, 0)] } }
  countersClause bears0 == "" &&
    countersClause onlyZero == "" &&
    countersClause dupes == " +1/+1×2, stun×3" &&
    CounterKind.all.all fun k =>
      let g := g0.recordPutCounters bears0.id k 2 (byPlayer := some p0)
      let o := namedPermanent g "Grizzly Bears"
      let expected := s!"{k.oracleName}×2"
      countersClause o == s!" {expected}" &&
        mentions (objectLine g o) expected

-- 2. A permanent with several counter kinds (including multi-word names like
--    `first strike` and `double strike`) shows every counter in canonical order
--    across `objectLine`, `zoneLine`, `zoneBlock`, `battlefieldBlock`, and `snapshot`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g := addPermanent started grizzlyBears p0 p0
  let bid := (namedPermanent g "Grizzly Bears").id
  let g := g.recordPutCounters bid .doubleStrike 1 (byPlayer := some p0)
  let g := g.recordPutCounters bid .stun 2 (byPlayer := some p0)
  let g := g.recordPutCounters bid .plusOnePlusOne 3 (byPlayer := some p0)
  let g := g.recordPutCounters bid .firstStrike 1 (byPlayer := some p0)
  let g := g.recordPutCounters bid .shield 1 (byPlayer := some p0)
  let bears := namedPermanent g "Grizzly Bears"
  let expected := "+1/+1×3, stun×2, shield×1, first strike×1, double strike×1"
  countersClause bears == s!" {expected}" &&
    mentions (objectLine g bears) expected &&
    mentions (objectLine g bears) "5/5" &&
    mentions (objectLine g bears) "first strike, double strike" &&
    mentions (zoneLine g .battlefield bears.id) expected &&
    mentions (zoneBlock g .battlefield) expected &&
    mentions (battlefieldBlock g) expected &&
    mentions (snapshot g) expected

-- 3. Planeswalkers show loyalty counters; adding or removing loyalty counters
--    without changing battlefield occupants updates `battlefieldView` and marks
--    `.battlefield` in `changedZones`.
#guard
  let jace2 := namedPermanent empoweredJace "Jace"
  let jace5 := namedPermanent empoweredJaceAgain "Jace"
  let g4 := empoweredJaceAgain.recordRemoveCounters jace5.id .loyalty 1 (byPlayer := some ⟨0⟩)
  let jace4 := namedPermanent g4 "Jace"
  mentions (objectLine empoweredJace jace2) "loyalty×2" &&
    mentions (battlefieldBlock empoweredJace) "loyalty×2" &&
    mentions (snapshot empoweredJace) "loyalty×2" &&
    mentions (objectLine empoweredJaceAgain jace5) "loyalty×5" &&
    mentions (zoneBlock empoweredJaceAgain .battlefield) "loyalty×5" &&
    (zoneObjectIds empoweredJace .battlefield) == (zoneObjectIds empoweredJaceAgain .battlefield) &&
    battlefieldView empoweredJace != battlefieldView empoweredJaceAgain &&
    (changedZones empoweredJace empoweredJaceAgain).contains .battlefield &&
    mentions (objectLine g4 jace4) "loyalty×4" &&
    (changedZones empoweredJaceAgain g4).contains .battlefield

-- 4. Sagas show lore counters on entry and as chapters advance, and non-creature
--    artifacts/enchantments show all counters on them.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g1 := enterSaga (readyMain afterDraw) burnBurnTreeAndFern
  let saga1 := namedPermanent g1 "Burn, Burn, Tree and Fern"
  let g2 := g1.recordPutCounters saga1.id .lore 1 (byPlayer := some p0)
  let saga2 := namedPermanent g2 "Burn, Burn, Tree and Fern"
  let gArt := addPermanent started wayfarersBauble p0 p0
  let artId := (namedPermanent gArt "Wayfarer's Bauble").id
  let gArt := gArt.recordPutCounters artId .charge 3 (byPlayer := some p0)
  let gArt := gArt.recordPutCounters artId .time 2 (byPlayer := some p0)
  let art := namedPermanent gArt "Wayfarer's Bauble"
  mentions (objectLine g1 saga1) "lore×1" &&
    mentions (battlefieldBlock g1) "lore×1" &&
    mentions (objectLine g2 saga2) "lore×2" &&
    (changedZones g1 g2).contains .battlefield &&
    mentions (objectLine gArt art) "charge×3, time×2" &&
    mentions (battlefieldBlock gArt) "charge×3, time×2" &&
    mentions (snapshot gArt) "charge×3, time×2"

-- 5. Attached permanents (Equipment/Auras) show their counters when listed
--    under their host, and changing counters on them marks `.battlefield` changed.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := spearEquipped
  let spearId := (namedPermanent g0 "Ragged Short Spear").id
  let g1 := g0.recordPutCounters spearId .charge 2 (byPlayer := some p0)
  let g1 := g1.recordPutCounters spearId .hope 1 (byPlayer := some p0)
  let spear1 := namedPermanent g1 "Ragged Short Spear"
  mentions (objectLine g1 spear1) "hope×1, charge×2" &&
    mentions (zoneBlock g1 .battlefield) "hope×1, charge×2" &&
    mentions (battlefieldBlock g1) "hope×1, charge×2" &&
    mentions (snapshot g1) "hope×1, charge×2" &&
    (changedZones g0 g1).contains .battlefield

-- 6. Reducing a keyword counter from 2 to 1 (while the creature keeps the
--    keyword) still marks `.battlefield` changed, removing the last counter
--    clears the clause, and losing an ability in Layer 6 still displays the
--    counter physically on the permanent (CR 122.1b / 613.1f).
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addPermanent started grizzlyBears p0 p0
  let bid := (namedPermanent g0 "Grizzly Bears").id
  let g2 := g0.recordPutCounters bid .flying 2 (byPlayer := some p0)
  let g1 := g2.recordRemoveCounters bid .flying 1 (byPlayer := some p0)
  let g0' := g1.recordRemoveCounters bid .flying 1 (byPlayer := some p0)
  let gInd := g0.recordPutCounters bid .indestructible 1 (byPlayer := some p0)
  let gLost := gInd.createEffect (.loseIndestructibleUntilEot bid)
  let lostBears := namedPermanent gLost "Grizzly Bears"
  mentions (objectLine g2 (namedPermanent g2 "Grizzly Bears")) "flying×2" &&
    mentions (objectLine g1 (namedPermanent g1 "Grizzly Bears")) "flying×1" &&
    (changedZones g2 g1).contains .battlefield &&
    !mentions (objectLine g0' (namedPermanent g0' "Grizzly Bears")) "flying×" &&
    (changedZones g1 g0').contains .battlefield &&
    mentions (objectLine gInd (namedPermanent gInd "Grizzly Bears")) "indestructible×1 indestructible" &&
    mentions (objectLine gLost lostBears) "indestructible×1" &&
    !mentions (objectLine gLost lostBears) "indestructible×1 indestructible"

-- Library top-or-bottom placement rendering (`Pending.chooseLibraryPlacement`):
-- 1. Standard top-or-bottom choice shows `mode 1` / `mode 2` in `header`,
--    `libraryPlacementBlock`, and `snapshot`.
#guard
  let bear := namedPermanent ownerLibraryChoice "Grizzly Bears"
  let hdr := header ownerLibraryChoice
  let block := (libraryPlacementBlock ownerLibraryChoice).getD ""
  let snap := snapshot ownerLibraryChoice
  libraryPlacementTopLabel? ownerLibraryChoice == some "top" &&
    mentions hdr "[choose top (mode 1) or bottom (mode 2) (Nissa)]" &&
    mentions block s!"Nissa puts {bear.id} Grizzly Bears on top or bottom of their library:" &&
    mentions block "mode 1  put on top of your library" &&
    mentions block "mode 2  put on the bottom of your library" &&
    mentions snap "[choose top (mode 1) or bottom (mode 2) (Nissa)]" &&
    mentions snap "mode 1  put on top of your library" &&
    mentions snap "mode 2  put on the bottom of your library"

-- 2. A `chooseBranch` with `.fromTop (.const 1)` describes `mode 1` as
--    "second from the top", while a direct non-branch placement still prompts
--    `mode 1` (top) / `mode 2` (bottom), and a non-library branch omits the
--    library placement block and keeps `[choose one ...]`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := addPermanent afterDraw grizzlyBears p0 p0
  let bear := namedPermanent g0 "Grizzly Bears"
  let gSecond := g0.applyEffect p0
    (Effect.mkSpell .anyTarget
      (.moveZone (.target 0) (.library .owner (.fromTop (.const 1)) true) .put {}))
    #[Target.permanent bear.id]
  let gDirect := g0.change (.pending (.resolutionChoice p0 (.chooseOption (.mode (.interp true "top" (some bear.id)) #[0, 1] "put on top or bottom of library"))))
  let gGeneric := g0.changes #[
    .pushTask (.interp {
      ctx := { controller := p0 }, queue := #[],
      stack := #[.chooseBranch #[Instruction.drawFixed 1, Instruction.noop] false] }),
    .pending (.resolutionChoice p0 (.chooseOption (.mode (.interp false "top" none) #[0, 1] "choose one")))]
  let secondBlock := (libraryPlacementBlock gSecond).getD ""
  libraryPlacementTopLabel? gSecond == some "second from the top" &&
    mentions (header gSecond) "[choose second from the top (mode 1) or bottom (mode 2) (Chandra)]" &&
    mentions secondBlock s!"Chandra puts {bear.id} Grizzly Bears second from the top or on the bottom of their library:" &&
    mentions secondBlock "mode 1  put second from the top of your library" &&
    mentions secondBlock "mode 2  put on the bottom of your library" &&
    libraryPlacementTopLabel? gDirect == some "top" &&
    mentions (header gDirect) "[choose top (mode 1) or bottom (mode 2) (Chandra)]" &&
    (libraryPlacementBlock gDirect).isSome &&
    (libraryPlacementTopLabel? gGeneric).isNone &&
    (libraryPlacementBlock gGeneric).isNone &&
    mentions (header gGeneric) "[choose one (Chandra)]" &&
    !mentions (header gGeneric) "mode 1"

-- Phase 8: `changedZones` short-circuits cleanly across inert priority passes
-- (no battlefield/stack diff) while still detecting permanent tap changes.
#guard
  let g0 := addPermanent afterDraw mountain ⟨0⟩ ⟨0⟩
  let land := namedPermanent g0 "Mountain"
  let gPass := mustApply g0 ⟨0⟩ .pass
  let gTap := mustApply g0 ⟨0⟩ (.tapForMana land.id (.colored .red))
  changedZones g0 gPass == #[] &&
    changedZones g0 gTap == #[.battlefield]

-- Phase 22 (1): `soleLegalTarget?` respects optional target slots (CR 115.1c).
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := addPermanent afterDraw grizzlyBears p1 p1
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  -- 1a. Optional single-slot `"up to one target creature"` with 1 legal target -> `soleLegalTarget? == none`.
  let optSpell : CardDef := {
    name := "P22 OptTarget"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .creature, count := .upTo 1 }] }
        body := Instruction.destroy (.target 0)
      }
    }
  }
  let gOpt0 := insertObject g0 optSpell p0 (.hand p0)
  let gOptPrompt := mustApply gOpt0 p0 (.cast (gOpt0.player p0).hand.back!)
  -- 1b. Mandatory single-target spell with 1 legal target -> `soleLegalTarget? == some (.permanent bearId)`.
  let mandSpell : CardDef := {
    name := "P22 MandTarget"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .creature }] }
        body := Instruction.destroy (.target 0)
      }
    }
  }
  let gMand0 := insertObject g0 mandSpell p0 (.hand p0)
  let gMandPrompt := mustApply gMand0 p0 (.cast (gMand0.player p0).hand.back!)
  -- 1c. Live `cloakAndDaggerEntwined` slot 1 (`"up to one target creature they control"`)
  --     with 1 creature controlled by `p1` -> `soleLegalTarget? == none`.
  let gCd0 := insertObject g0 cloakAndDaggerEntwined p0 (.hand p0)
  let (gCdEnt, _) := gCd0.putOntoBattlefield (gCd0.player p0).hand.back! p0
  let gCdSlot0 := gCdEnt.receivePriority p0
  let gCdSlot1 := mustApply gCdSlot0 p0 (.target (.player p1))
  soleLegalTarget? gOptPrompt == none &&
    soleLegalTarget? gMandPrompt == some (.permanent bearId) &&
    soleLegalTarget? gCdSlot1 == none

-- Phase 22 (2): Multiplayer `hasLegalBlock` filters attackers by `currentBlockersPlayer`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let atkDef : CardDef := creature "P22 Attacker" ManaCost.empty #[.soldier] 2 2
  let blkDef : CardDef := creature "P22 Blocker" ManaCost.empty #[.soldier] 2 2
  let gMpBase :=
    addPermanent
      (addPermanent
        (afterDraw.change (.addPlayer { id := p2, name := "Liliana" }))
        atkDef p0 p0)
      blkDef p2 p2
  let atkId := (namedPermanent gMpBase "P22 Attacker").id
  let gAtkP1 :=
    let gComb := gMpBase.beginStep .declareAttackers
    let gDec := mustApply gComb p0 (.declareAttackers #[atkId] (some p1))
    mustApply (mustApply (mustApply gDec p0 .pass) p1 .pass) p2 .pass
  let gAtkP2 :=
    let gComb := gMpBase.beginStep .declareAttackers
    let gDec := mustApply gComb p0 (.declareAttackers #[atkId] (some p2))
    mustApply (mustApply (mustApply gDec p0 .pass) p1 .pass) p2 .pass
  gAtkP1.step == .declareBlockers &&
    gAtkP1.currentBlockersPlayer == p1 &&
    !hasLegalBlock gAtkP1 &&
    gAtkP2.step == .declareBlockers &&
    gAtkP2.currentBlockersPlayer == p2 &&
    hasLegalBlock gAtkP2

-- Phase 22 (3): `ProposalCostKind.beholdQuality` header rendering.
#guard
  let p0 : PlayerId := ⟨0⟩
  let gBeholdHdr :=
    afterDraw.change (.pending (.resolutionChoice p0
      (.payProposalCost ⟨1⟩ (.beholdQuality .jace true))))
  mentions (header gBeholdHdr) "behold a Jace"

-- CR 702.143a: Face-down foretold exile visibility keys off `foretoldBy`, not `owner`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let ftDef : CardDef :=
    { name := "Secret Foretold Spell"
      manaCost := ManaCost.ofGeneric 4
      types := #[.sorcery]
      keywords := #[.foretell (CostSpec.ofGeneric 2)] }
  let g0 := addToHand afterDraw ftDef p0
  let card := handCardNamed g0 p0 "Secret Foretold Spell"
  let g1 : Game := { g0 with objects := g0.objects.map fun o =>
    if o.id == card.id then { o with owner := p1 } else o }
  let g1 := g1.record (GameEvent.manaAdded g1.turnNumber p0 (Array.replicate 2 { mana := .colorless }))
  let g2 := mustApply g1 p0 (.foretell card.id)
  let snapP0 := snapshot g2 (viewer := some p0)
  let snapP1 := snapshot g2 (viewer := some p1)
  let zoneP0 := zoneBlock g2 .exile (viewer := some p0)
  let zoneP1 := zoneBlock g2 .exile (viewer := some p1)
  mentions snapP0 "Secret Foretold Spell" &&
    !mentions snapP1 "Secret Foretold Spell" &&
    mentions snapP1 "face-down exiled card" &&
    mentions zoneP0 "Secret Foretold Spell" &&
    !mentions zoneP1 "Secret Foretold Spell" &&
    mentions zoneP1 "face-down exiled card"

-- CR 702.155a: Read ahead prompt labels each mode with its actual starting chapter number (not 0-based chapter index).
#guard
  let gReadAhead : Game := afterDraw.change (.pending (.chooseReplacement ⟨0⟩ #[
    { kind := .entersWithSagaLoreChoice 1, object := some ⟨99⟩ },
    { kind := .entersWithSagaLoreChoice 2, object := some ⟨99⟩ },
    { kind := .entersWithSagaLoreChoice 3, object := some ⟨99⟩ }]))
  mentions (header gReadAhead) "read ahead: choose starting chapter: chapter 1 (0), chapter 2 (1), chapter 3 (2)"

end Mtg.Demo.RenderTestsB
