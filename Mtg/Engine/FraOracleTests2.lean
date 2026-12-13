import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures

-- Merged from FraOracleTests4.lean
/-!
# Engine behavior for Reality Fracture (FRA) judge rulings (part 4)

Loyalty-activation triggers (Way of the Mind Sculptor, Ajani Unrelenting),
cast triggers (Plan for All Outcomes, Vraska, Soul of Stone, Danitha),
Draconic Visitor, Lyra, Tetsuko, Koth, and Hall of Echoes.
-/

namespace Mtg.Engine.FraRulingTests.Part1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-!
## Loyalty-activation triggers (rulings 847 / 853)
-/

/-- Ruling 847: removing two or more loyalty counters triggers Way of the
Mind Sculptor, and its draw resolves before the loyalty ability. -/
def mindSculptorMinusThree : Game :=
  let g := addPermanent (afterDraw.empowerJace ⟨0⟩ 5) wayOfTheMindSculptor ⟨0⟩ ⟨0⟩
  mustApply g ⟨0⟩ (.activate (jaceTokenOf g).id 1)

#guard mindSculptorMinusThree.stack.size == 2
#guard mentions (topOfStack mindSculptorMinusThree) "Way of the Mind Sculptor"
#guard
  let hand := (mindSculptorMinusThree.player ⟨0⟩).hand.size
  let g := passBoth mindSculptorMinusThree
  (g.player ⟨0⟩).hand.size == hand + 1 && g.stack.size == 1
#guard (fraRuling 847).comment.contains "draw the card before the loyalty ability"

/- Removing one counter doesn't trigger it (intervening “if”). -/
#guard
  let g := addPermanent (afterDraw.empowerJace ⟨0⟩ 5) wayOfTheMindSculptor ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩ (.activate (jaceTokenOf g).id 0)
  g.stack.size == 1

/-- Ruling 853: Ajani Unrelenting's Cadet enters before his +1 resolves, so
the Cadet gets +1/+0 and haste. -/
def ajaniPlusOne : Game :=
  let g := enterPermanent afterDraw ajaniUnrelenting ⟨0⟩
  let ajani := namedPermanent g "Ajani Unrelenting"
  resolveStack (mustApply g ⟨0⟩ (.activate ajani.id 0)) 20

#guard (namedPermanent ajaniPlusOne "Ajani Unrelenting").status.loyaltyCounters == 6
#guard
  let cadet := namedPermanent ajaniPlusOne "Cadet"
  ajaniPlusOne.power cadet == 3 && ajaniPlusOne.hasHaste cadet
#guard (fraRuling 853).comment.contains "will get +1/+0 and gain haste"

/-!
## Draconic Visitor (rulings 780–782)
-/

def withVisitor : Game := addPermanent afterDraw draconicVisitor ⟨0⟩ ⟨0⟩

/-- Ruling 780: a Treasure is replaced by a 5/5 red Dragon with flying. It
has none of the Treasure's abilities, but “tapped” still applies. -/
def visitorTreasure : Game := withVisitor.createTreasureTokens ⟨0⟩ 1 (tapped := true)

#guard !visitorTreasure.battlefield.any (fun o => o.name == "Treasure")
#guard
  let d := namedPermanent visitorTreasure "Dragon"
  d.printed.isToken && d.status.tapped && visitorTreasure.power d == 5 &&
    visitorTreasure.hasFlying d && d.printed.colors == ColorSet.singleton .red &&
    !d.printed.activatedAbilities.contains ActivatedAbility.manaTapSacrificeAnyColor && !d.printed.isArtifact
#guard (fraRuling 780).comment.contains "entirely replaced by 5/5 red Dragon"

/- Ruling 781: only tokens created under your control are replaced. -/
#guard
  let g := withVisitor.createTreasureTokens ⟨1⟩ 1
  g.battlefield.any (fun o => o.name == "Treasure" && g.controlledBy o ⟨1⟩)
#guard (fraRuling 781).comment.contains "under whose control a token would be created"

/- Ruling 782: the token's own characteristics as created decide; a Cadet
isn't an artifact token, so it isn't replaced. -/
#guard
  let g := withVisitor.createKindTokens ⟨0⟩ .cadet 1
  g.battlefield.any (fun o => o.name == "Cadet")
#guard (fraRuling 782).comment.contains "Draconic Visitor's effect doesn't apply"

/-!
## Cast triggers (rulings 767 / 768 / 848 / 849 / 887)
-/

/-- Ruling 768: Plan for All Outcomes triggers on the first noncreature
spell and resolves before it. -/
def planShock : Game := castShockAtNissa (addPermanent afterDraw planForAllOutcomes ⟨0⟩ ⟨0⟩)

#guard planShock.stack.size == 2
#guard mentions (topOfStack planShock) "Plan for All Outcomes"
#guard
  let g := passBoth planShock
  (g.jacePlaneswalkerTokens ⟨0⟩).size == 1 && topOfStack g == "Shock"
#guard (fraRuling 768).comment.contains "resolves before the spell that caused it to trigger"

/-- Ruling 767: casting Plan itself is the first noncreature spell, so a
second one that turn doesn't trigger it. -/
def planCastThenShock : Game :=
  let g := withBlueMana (addToHand afterDraw planForAllOutcomes ⟨0⟩) ⟨0⟩ 4
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Plan for All Outcomes").id)
  let g := resolveStack (mustApply g ⟨0⟩ .pay) 20
  castShockAtNissa g

#guard planCastThenShock.battlefield.any (fun o => o.name == "Plan for All Outcomes")
#guard planCastThenShock.stack.size == 1
#guard (fraRuling 767).comment.contains "its second ability won't trigger"

/-- Ruling 887: Vraska, Soul of Stone's Sculpture is created before the spell
resolves. The Sculpture is a 1/1 artifact creature with a Treasure's mana
ability. -/
def vraskaShock : Game := castShockAtNissa (addPermanent afterDraw vraskaSoulOfStone ⟨0⟩ ⟨0⟩)

#guard vraskaShock.stack.size == 2
#guard
  let g := passBoth vraskaShock
  topOfStack g == "Shock" &&
    (let s := namedPermanent g "Sculpture"
     s.printed.isArtifact && g.isCreature s &&
       s.printed.activatedAbilities.any (fun a =>
         a.cost == ActivatedAbility.manaTapSacrificeAnyColor.cost &&
         a.effect == ActivatedAbility.manaTapSacrificeAnyColor.effect) &&
       g.hasSubtype s .treasure)
#guard (fraRuling 887).comment.contains "resolves before the spell that caused it to trigger"

/-- Ruling 848: Danitha's counter arrives before the spell resolves. -/
def danithaShock : Game := castShockAtNissa (addPermanent afterDraw danithaSpearOfAgony ⟨0⟩ ⟨0⟩)

#guard danithaShock.stack.size == 2
#guard
  let g := passBoth danithaShock
  (namedPermanent g "Danitha, Spear of Agony").status.plusOnePlusOne == 1 && topOfStack g == "Shock"
#guard (fraRuling 848).comment.contains "resolves before the spell that caused it to trigger"

/- Ruling 849: one trigger per spell, however many targets. A spell that
targets Nissa and her creature triggers Danitha once. -/
#guard
  let g := addPermanent afterDraw danithaSpearOfAgony ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let (g, spell) := g.allocObject lightningBolt ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.putStackEntry ⟨0⟩ spell.id
  let g := g.setStackEntryTargets spell.id
    #[.player ⟨1⟩, .permanent (namedPermanent g "Grizzly Bears").id]
  let g := g.putCastTriggersOnStack ⟨0⟩ (g.object! spell.id)
  (g.waitingTriggers.filter (fun w => w.source.name == "Danitha, Spear of Agony")).size == 1
#guard (fraRuling 849).comment.contains "triggers only once per spell"

/-!
## Lyra, Archangel of Dawn (rulings 831 / 832)
-/

/-- Ruling 832: two lifelink creatures dealing combat damage trigger Lyra
twice; each puts a +1/+1 counter on each Angel you control. -/
def lyraTwoLifelinkers : Game :=
  let g := addPermanent afterDraw lyraArchangelOfDawn ⟨0⟩ ⟨0⟩
  let g := addPermanent g blossomBlessedAngel ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := withLifelink (withLifelink g "Grizzly Bears") "Gray Ogre"
  resolveStack (attackWith g #["Grizzly Bears", "Gray Ogre"]) 20

#guard (namedPermanent lyraTwoLifelinkers "Lyra, Archangel of Dawn").status.plusOnePlusOne == 2
#guard (namedPermanent lyraTwoLifelinkers "Blossom-Blessed Angel").status.plusOnePlusOne == 2
#guard (namedPermanent lyraTwoLifelinkers "Grizzly Bears").status.plusOnePlusOne == 0
#guard (fraRuling 832).comment.contains "Lyra's last ability will trigger once for each"

/-- A 2/1 Angel without flying, so Grizzly Bears can block it. -/
def testAngel : CardDef := creature "Test Angel" ManaCost.empty #[.angel] 2 1

/- Ruling 831: an Angel dealt lethal damage as you gain life dies before its
counter arrives. -/
#guard
  let g := addPermanent afterDraw lyraArchangelOfDawn ⟨0⟩ ⟨0⟩
  let g := addPermanent g testAngel ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withLifelink g "Test Angel"
  let g := attackWith g #["Test Angel"] #[("Grizzly Bears", "Test Angel")]
  let g := resolveStack g 20
  !g.battlefield.any (fun o => o.name == "Test Angel") &&
    (namedPermanent g "Lyra, Archangel of Dawn").status.plusOnePlusOne == 1
#guard (fraRuling 831).comment.contains "it won't receive a counter from Lyra's ability in time"

/-!
## Tetsuko Umezawa, Fugitive (ruling 842)
-/

/-- Creatures you control with power or toughness 1 or less can't be
blocked. Ruling 842: once Grizzly Bears is blocked, lowering its power to 1
doesn't make it unblocked. -/
def tetsukoBoard : Game :=
  let g := addPermanent afterDraw tetsukoUmezawaFugitive ⟨0⟩ ⟨0⟩
  addPermanent (addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨1⟩ ⟨1⟩

#guard tetsukoBoard.hasCantBeBlocked (namedPermanent tetsukoBoard "Tetsuko Umezawa, Fugitive")
#guard !tetsukoBoard.hasCantBeBlocked (namedPermanent tetsukoBoard "Grizzly Bears")
#guard !tetsukoBoard.hasCantBeBlocked (namedPermanent tetsukoBoard "Gray Ogre")
#guard
  let g := passBoth (skipTo tetsukoBoard .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[((namedPermanent g "Gray Ogre").id,
    (namedPermanent g "Grizzly Bears").id)])
  let g := g.createEffect (.pump (namedPermanent g "Grizzly Bears").id (-1) 0)
  (namedPermanent g "Grizzly Bears").status.blocked
#guard (fraRuling 842).comment.contains "won't cause it to become unblocked"

/-!
## Koth of the Homestead (ruling 830)
-/

/- A Plains entering triggers both of Koth's abilities, and Koth's controller
orders them. -/
#guard
  let g := addPermanent afterDraw kothOfTheHomestead ⟨0⟩ ⟨0⟩
  let g := playLandNamed g plains
  g.pending == .chooseTriggerToStack ⟨0⟩ || g.stack.size == 2
#guard
  let g := addPermanent afterDraw kothOfTheHomestead ⟨0⟩ ⟨0⟩
  let g := playLandNamed g plains
  let g := resolveStack g 30
  (g.player ⟨0⟩).life == 21 &&
    (namedPermanent g "Koth of the Homestead").status.plusOnePlusOne == 1
#guard (fraRuling 830).comment.contains "both of Koth's abilities will trigger"

/-!
## Hall of Echoes (rulings 810–817)
-/

/-- Activate Hall of Echoes targeting `target` and resolve it. -/
def hallCopies (g : Game) (target : String) : Game :=
  let g := addPermanent g hallOfEchoes ⟨0⟩ ⟨0⟩
  let g := withMana g ⟨0⟩ .green 5
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Hall of Echoes").id 1)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g target).id))
  resolveStack (mustApply g ⟨0⟩ .pay) 20

/-- Lyra with two +1/+1 counters, tapped. -/
def lyraWithCounters : Game :=
  let g := addPermanent afterDraw lyraArchangelOfDawn ⟨0⟩ ⟨0⟩
  let lyra := namedPermanent g "Lyra, Archangel of Dawn"
  setTapped (g.recordPutCounters lyra.id .plusOnePlusOne 2) lyra.id true

def hallAsLyra : Game := hallCopies lyraWithCounters "Lyra, Archangel of Dawn"

/- Rulings 811 / 813: Hall of Echoes becomes a copy of a legendary creature,
and the legend rule doesn't apply this turn, so both stay. -/
#guard (hallAsLyra.battlefield.filter (fun o => hallAsLyra.name o == "Lyra, Archangel of Dawn")).size == 2
#guard hallAsLyra.checkSBA.pending == .none
#guard (fraRuling 811).comment.contains "both permanents will remain on the battlefield"
#guard (fraRuling 813).comment.contains "none of them will be put into the graveyard"

/- Ruling 816: the copy doesn't copy counters or tapped status. -/
#guard
  let copy := (hallAsLyra.battlefield.filter (fun o =>
    hallAsLyra.name o == "Lyra, Archangel of Dawn" && (hallAsLyra.copyRestore o).isSome))[0]!
  copy.status.plusOnePlusOne == 0 && !copy.status.tapped && hallAsLyra.isCreature copy
#guard (fraRuling 816).comment.contains "It doesn't copy whether that creature is tapped"

/- Ruling 812: becoming a copy isn't entering, so Mindseeker Oculus's
enters ability doesn't trigger. -/
#guard
  let g := hallCopies (addPermanent afterDraw mindseekerOculus ⟨0⟩ ⟨0⟩) "Mindseeker Oculus"
  (g.battlefield.filter (fun o => g.name o == "Mindseeker Oculus")).size == 2 &&
    (g.jacePlaneswalkerTokens ⟨0⟩).isEmpty
#guard (fraRuling 812).comment.contains "isn't entering the battlefield"

/- Ruling 815: copying a token copy of Lyra makes Hall of Echoes a Lyra. -/
#guard
  let (g, _) := afterDraw.createToken ⟨0⟩
    { lyraArchangelOfDawn with name := "Lyra, Archangel of Dawn" }
  let g := hallCopies g "Lyra, Archangel of Dawn"
  (g.battlefield.filter (fun o => g.name o == "Lyra, Archangel of Dawn")).size == 2
#guard (fraRuling 815).comment.contains "becomes a copy of whatever that creature copied"

/-- Rulings 814 / 817: in cleanup the copy ends and the legend rule applies
again at the same time. A second real Lyra that entered this turn must then
go, and Hall of Echoes is a land again. -/
def hallTwoLyrasAfterCleanup : Game :=
  let g := addPermanent hallAsLyra lyraArchangelOfDawn ⟨0⟩ ⟨0⟩
  passBoth (skipTo g .end 80)

#guard hallTwoLyrasAfterCleanup.battlefield.any (fun o =>
  hallTwoLyrasAfterCleanup.name o == "Hall of Echoes" &&
    hallTwoLyrasAfterCleanup.isLand o && !hallTwoLyrasAfterCleanup.isCreature o)
#guard
  let g := skipTo hallTwoLyrasAfterCleanup .upkeep 80
  (g.battlefield.filter (fun o => g.name o == "Lyra, Archangel of Dawn")).size == 1
#guard (fraRuling 814).comment.contains "begins applying again"
#guard (fraRuling 817).comment.contains "wear off at exactly the same time"

/- Ruling 810: the legend rule is a state-based action that uses no stack. -/
#guard
  let g := addPermanent (addPermanent afterDraw lyraArchangelOfDawn ⟨0⟩ ⟨0⟩)
    lyraArchangelOfDawn ⟨0⟩ ⟨0⟩
  let g := g.checkSBA
  g.stack.isEmpty && match g.pending with
    | .chooseLegend .. => true
    | _ => false
#guard (fraRuling 810).comment.contains "doesn't use the stack"

end Mtg.Engine.FraRulingTests.Part1

-- Merged from FraOracleTests5.lean
/-
# Engine behavior for Reality Fracture (FRA) judge rulings (part 5)

Ajani Resolute, Ghalta's and Loot's combat damage, Sphinx's Approach,
Proft, Verdant Kraken, Eardrum Rattler, Teyo, Vraska, the Cutting Glare,
Desperate Futurescribe, The Theorist, Omnipresence, and Face Yourself.
-/

namespace Mtg.Engine.FraRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-!
## Ajani Resolute (rulings 821 / 822)
-/

/-- Ruling 821: two lifelink creatures dealing combat damage are two life
gains, so Ajani's first ability and the Pridemate token each trigger twice. -/
def ajaniResoluteTwoLifelinkers : Game :=
  let g := enterPermanent afterDraw ajaniResolute ⟨0⟩
  let g := readyControlledForTurn (g.createKindTokens ⟨0⟩ .pridemate 1) ⟨0⟩
  let g := addPermanent (addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩
  let g := withLifelink (withLifelink g "Grizzly Bears") "Gray Ogre"
  resolveStack (attackWith g #["Grizzly Bears", "Gray Ogre"]) 30

#guard (namedPermanent ajaniResoluteTwoLifelinkers "Ajani Resolute").status.loyaltyCounters == 4
#guard (namedPermanent ajaniResoluteTwoLifelinkers "Ajani's Pridemate").status.plusOnePlusOne == 2
#guard (fraRuling 821).comment.contains "trigger that many times"

/- Ruling 822: a Pridemate dealt lethal damage as you gain life dies before
its counter arrives. -/
#guard
  let g := readyControlledForTurn (afterDraw.createKindTokens ⟨0⟩ .pridemate 1) ⟨0⟩
  let g := addPermanent g crawWurm ⟨1⟩ ⟨1⟩
  let g := withLifelink g "Ajani's Pridemate"
  let g := attackWith g #["Ajani's Pridemate"] #[("Craw Wurm", "Ajani's Pridemate")]
  (g.player ⟨0⟩).life == 22 && !g.battlefield.any (fun o => o.name == "Ajani's Pridemate")
#guard (fraRuling 822).comment.contains "won't receive a counter from its ability in time"

/- Ajani's −4 creates the Pridemate token. -/
#guard
  let g := enterPermanent afterDraw ajaniResolute ⟨0⟩
  let g := g.recordPutCounters (namedPermanent g "Ajani Resolute").id .loyalty 4
  let g := resolveStack (mustApply g ⟨0⟩ (.activate (namedPermanent g "Ajani Resolute").id 1)) 20
  g.battlefield.any (fun o => o.name == "Ajani's Pridemate" && o.printed.isToken)

/-!
## Ghalta, the Immovable and Loot, the Anomaly (rulings 825 / 850 / 851)
-/

/-- A 1/4 creature, so toughness exceeds power. -/
def testTallCreature : CardDef := creature "Test Tower" ManaCost.empty #[.wall] 1 4

/- Ruling 825: with Ghalta, the 1/4 assigns 4 combat damage, but its power
is still 1. -/
#guard
  let g := addPermanent (addPermanent afterDraw ghaltaTheImmovable ⟨0⟩ ⟨0⟩) testTallCreature ⟨0⟩ ⟨0⟩
  let g := attackWith g #["Test Tower"]
  (g.player ⟨1⟩).life == 16 && g.power (namedPermanent g "Test Tower") == 1
#guard (fraRuling 825).comment.contains "doesn't actually change any creature's power"

/- Ruling 850: Loot (−2/4) assigns 2 combat damage, and his power stays −2. -/
#guard
  let g := attackWith (addPermanent afterDraw lootTheAnomaly ⟨0⟩ ⟨0⟩) #["Loot, the Anomaly"]
  (g.player ⟨1⟩).life == 18 && g.power (namedPermanent g "Loot, the Anomaly") == -2
#guard (fraRuling 850).comment.contains "Loot's first ability doesn't change his power"

/- Ruling 851: with Ghalta, Loot assigns damage equal to his toughness. -/
#guard
  let g := addPermanent (addPermanent afterDraw ghaltaTheImmovable ⟨0⟩ ⟨0⟩) lootTheAnomaly ⟨0⟩ ⟨0⟩
  let g := attackWith g #["Loot, the Anomaly"]
  (g.player ⟨1⟩).life == 16
#guard (fraRuling 851).comment.contains "use his toughness"

/-!
## Sphinx's Approach and Proft, Sinister Mastermind (rulings 769 / 852)
-/

/- Ruling 769: a constructed deck may hold any number of Sphinx's Approach,
but other cards are still limited to four. -/
#guard (validateDeck .constructed
  ((Array.replicate 5 sphinxsApproach) ++ Array.replicate 55 island)).isOk
#guard !(validateDeck .constructed
  ((Array.replicate 5 shock) ++ Array.replicate 55 island)).isOk
#guard (fraRuling 769).comment.contains "lets you ignore the \"four-of\" rule"

/-- Ruling 852: casting Proft from a graveyard needs seven other cards there.
A flashback cost stands in for the permission to cast it from the graveyard. -/
def proftFromGraveyard (others : Nat) : Game :=
  let proft := { proftSinisterMastermind with keywords := #[.flashback (CostSpec.ofMana (ManaCost.ofColor .black))] }
  let g := (List.range others).foldl (fun g _ => addToGraveyard g grizzlyBears ⟨0⟩) afterDraw
  withBlackMana (addToGraveyard g proft ⟨0⟩) ⟨0⟩ 1

#guard rejects (proftFromGraveyard 6) ⟨0⟩
  (.cast (graveyardCard (proftFromGraveyard 6) ⟨0⟩ "Proft, Sinister Mastermind").id)
  "7 or more other cards"
#guard ((proftFromGraveyard 7).apply ⟨0⟩
  (.cast (graveyardCard (proftFromGraveyard 7) ⟨0⟩ "Proft, Sinister Mastermind").id)).isOk
#guard (fraRuling 852).comment.contains "seven other cards in your graveyard"

/-!
## Verdant Kraken (ruling 802)
-/

/-- At Nissa's upkeep, Chandra's Kraken creates a Forest Tentacle. It's a
Forest land creature, but not basic. -/
def krakenAtNissaUpkeep : Game :=
  let g := addPermanent afterDraw verdantKraken ⟨0⟩ ⟨0⟩
  resolveStack (skipTo (passBoth (skipTo g .end 80)) .draw 80) 20

#guard
  let g := krakenAtNissaUpkeep
  let t := namedPermanent g "Forest Tentacle"
  g.controlledBy t ⟨0⟩ && t.printed.isLand && g.isCreature t && g.hasSubtype t .forest &&
    !t.printed.hasSupertype .basic && g.power t == 3
#guard (fraRuling 802).comment.contains "isn't a basic land"

/-!
## Eardrum Rattler (ruling 783)
-/

def rattlerBoard : Game :=
  addPermanent (addPermanent afterDraw eardrumRattler ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩

def rattlerActivated : Game :=
  let g := withRedMana rattlerBoard ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Eardrum Rattler").id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
  mustApply g ⟨0⟩ .pay

/- Once the ability resolves, raising the power doesn't matter. -/
#guard
  let g := passBoth rattlerActivated
  let g := g.createEffect (.pump (namedPermanent g "Grizzly Bears").id 3 0)
  g.hasCantBeBlocked (namedPermanent g "Grizzly Bears")

/- If the target's power rises above 2 first, the ability does nothing. -/
#guard
  let g := rattlerActivated.createEffect (.pump (namedPermanent rattlerActivated "Grizzly Bears").id 1 0)
  let g := passBoth g
  !g.hasCantBeBlocked (namedPermanent g "Grizzly Bears")
#guard (fraRuling 783).comment.contains "the ability does nothing because the target is no longer legal"

/-!
## Teyo (ruling 833)
-/

/-- A permanent that is both a creature and a planeswalker. -/
def testCreatureWalker : CardDef :=
  { creature "Test Walker" ManaCost.empty #[.jace] 2 2 with
    types := #[.creature, .planeswalker], loyalty := some 3 }

/- A target that is both a creature and a planeswalker gets both counters. -/
#guard
  let g := enterPermanent afterDraw testCreatureWalker ⟨0⟩
  let g := (enterPermanent g teyoLightshieldExpert ⟨0⟩).receivePriority ⟨0⟩
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Test Walker").id))
  let g := resolveStack g 20
  let w := namedPermanent g "Test Walker"
  w.status.plusOnePlusOne == 1 && w.status.loyaltyCounters == 4 && g.hasHexproof w
#guard (fraRuling 833).comment.contains "it will get both kinds of counters"

/-!
## Vraska, the Cutting Glare (ruling 889)
-/

def withLands (g : Game) (n : Nat) : Game :=
  (List.range n).foldl (fun g _ => addPermanent g swamp ⟨0⟩ ⟨0⟩) g

def vraskaEnters (lands : Nat) : Game :=
  let g := addPermanent (withLands afterDraw lands) grizzlyBears ⟨1⟩ ⟨1⟩
  (enterPermanent g vraskaTheCuttingGlare ⟨0⟩).receivePriority ⟨0⟩

/- With five lands the ability doesn't trigger. -/
#guard (vraskaEnters 5).stack.isEmpty && (vraskaEnters 5).pending == .none
/- With six, it destroys the target and its controller creates a Treasure. -/
#guard
  let g := resolveStack (vraskaEnters 6) 20
  !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    g.battlefield.any (fun o => o.name == "Treasure" && g.controlledBy o ⟨1⟩)
/- Indestructible stays, and its controller still creates a Treasure. -/
#guard
  let g := vraskaEnters 6
  let g := g.grantUntilEotLogged (namedPermanent g "Grizzly Bears") #[Keyword.indestructible]
  let g := resolveStack g 20
  g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    g.battlefield.any (fun o => o.name == "Treasure" && g.controlledBy o ⟨1⟩)
/- Destroying a token still has that token's controller create a Treasure. -/
#guard
  let g := withLands (afterDraw.createTreasureTokens ⟨1⟩ 1) 6
  let before := (g.permanentsOf ⟨1⟩).filter (fun o => o.name == "Treasure") |>.size
  let g := resolveStack ((enterPermanent g vraskaTheCuttingGlare ⟨0⟩).receivePriority ⟨0⟩) 20
  before == 1 &&
    ((g.permanentsOf ⟨1⟩).filter (fun o => o.name == "Treasure")).size == 1 &&
    g.log.any (fun s => mentions s "is destroyed")
/- If a land leaves before it resolves, it does nothing. -/
#guard
  let g := vraskaEnters 6
  let g := match g.pending with
    | .chooseTargets _ => mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
    | _ => g
  let (g, _) := g.move (namedPermanent g "Swamp").id (.graveyard ⟨0⟩) none
  let g := resolveStack g 20
  g.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard (fraRuling 889).comment.contains "will check again as it tries to resolve"

/-!
## Desperate Futurescribe (ruling 804)
-/

def futurescribeCombat (scried surveilled : Bool) : Game :=
  let g := addPermanent (addPermanent afterDraw desperateFuturescribe ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g := if scried then g.record (GameEvent.looked g.turnNumber ⟨0⟩ 1) else g
  let g := if surveilled then g.record (GameEvent.looked g.turnNumber ⟨0⟩ 1 true) else g
  resolveStack (skipTo g .beginningOfCombat 80) 20

/- Having scried and surveilled still gives only one counter. -/
#guard
  let g := futurescribeCombat true true
  let o := namedPermanent g "Grizzly Bears"
  o.status.plusOnePlusOne == 1 && g.pumpOf o == (0, 0)
#guard
  let g := futurescribeCombat false false
  let o := namedPermanent g "Grizzly Bears"
  o.status.plusOnePlusOne == 0 && g.pumpOf o == (1, 1)
#guard (fraRuling 804).comment.contains "only one +1/+1 counter"

/- Scrying records only a scry. Surveilling records only a surveil. Scry 0 records neither. -/
#guard (applyIdle (afterDraw.beginSurveil ⟨0⟩ 1)).loggedSurveilled ⟨0⟩
#guard !((applyIdle (afterDraw.beginSurveil ⟨0⟩ 1)).loggedScried ⟨0⟩)
#guard (applyIdle (afterDraw.beginScry ⟨0⟩ 1)).loggedScried ⟨0⟩
#guard !((applyIdle (afterDraw.beginScry ⟨0⟩ 1)).loggedSurveilled ⟨0⟩)
#guard !((afterDraw.beginScry ⟨0⟩ 0).loggedScried ⟨0⟩)
#guard !((afterDraw.beginScry ⟨0⟩ 0).loggedSurveilled ⟨0⟩)

/-!
## The Theorist, Jace Beleren (ruling 770)
-/

/-- Nissa draws for her draw step before The Theorist's trigger lets Chandra
draw. -/
def theoristAtNissaDraw : Game :=
  let g := enterPermanent afterDraw theTheoristJaceBeleren ⟨0⟩
  skipTo (passBoth (skipTo g .end 80)) .draw 80

#guard
  let g := theoristAtNissaDraw
  let hand0 := (g.player ⟨0⟩).hand.size
  let g' := resolveStack g 20
  (g'.player ⟨0⟩).hand.size == hand0 + 1
#guard theoristAtNissaDraw.activePlayer == ⟨1⟩ && theoristAtNissaDraw.stack.size == 1
#guard (fraRuling 770).comment.contains "before you draw a card from Jace's first ability"

/-!
## Omnipresence (rulings 794–796)
-/

def omniBoard : Game :=
  let g := addPermanent afterDraw omnipresence ⟨0⟩ ⟨0⟩
  addPermanent (addPermanent g grayOgre ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩

/- Mana value 2 or less: cast without paying its mana cost. -/
#guard
  let g := addToHand omniBoard grizzlyBears ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Grizzly Bears").id)
  g.stack.size == 1 && g.pending == .none
/- Mana value 3 is more than the two creatures: pay normally. -/
#guard
  let g := addToHand omniBoard hillGiant ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Hill Giant").id)
  g.pending == .activateManaAbilities ⟨0⟩
/- Ruling 794: normal timing applies; a creature can't be cast at combat. -/
#guard
  let g := skipTo (addToHand omniBoard grizzlyBears ⟨0⟩) .beginningOfCombat 80
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Grizzly Bears")
#guard (fraRuling 794).comment.contains "normal timing permissions"

/- Ruling 795: additional costs are still paid. Countersculpt costs nothing
but its {1} if Chandra doesn't behold a Jace. -/
#guard
  let g := withRedMana (addToHand (addToHand omniBoard shock ⟨0⟩) countersculpt ⟨0⟩) ⟨0⟩ 1
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Shock").id (.player ⟨1⟩)
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Countersculpt").id)
  let g := mustApply g ⟨0⟩ (.chooseAdditionalCost true)
  match g.proposedSpell with
  | some prop => prop.cost.manaValue == 1
  | none => false
#guard (fraRuling 795).comment.contains "You can, however, pay additional costs"

/- Ruling 796: after Omnipresence resolves on your turn, you get priority. -/
#guard
  let g := withMana (addToHand afterDraw omnipresence ⟨0⟩) ⟨0⟩ .green 8
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Omnipresence").id)
  let g := passBoth (mustApply g ⟨0⟩ .pay)
  g.battlefield.any (fun o => o.name == "Omnipresence") && g.hasPriority ⟨0⟩
#guard (fraRuling 796).comment.contains "you'll have priority immediately after it resolves"

/-!
## Face Yourself (rulings 784–789)
-/

/-- Chandra casts Face Yourself targeting Nissa. -/
def faceYourselfAt (g : Game) : Game :=
  let g := withRedMana (addToHand g faceYourself ⟨0⟩) ⟨0⟩ 7
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Face Yourself").id (.player ⟨1⟩)
  resolveStack (mustApply g ⟨0⟩ .pay) 30

/-- Tokens Chandra controls named `name`. -/
def chandraTokens (g : Game) (name : String) : Array GameObject :=
  g.battlefield.filter (fun o => o.name == name && o.printed.isToken && g.controlledBy o ⟨0⟩)

/-- Ruling 784: an enters ability of the copied creature triggers. Ruling
787: counters and tapped status aren't copied. -/
def facedOculus : Game :=
  let g := addPermanent afterDraw mindseekerOculus ⟨1⟩ ⟨1⟩
  let oc := namedPermanent g "Mindseeker Oculus"
  let g := setTapped (g.recordPutCounters oc.id .plusOnePlusOne 2) oc.id true
  faceYourselfAt g

#guard (chandraTokens facedOculus "Mindseeker Oculus").size == 1
#guard (jaceTokenOf facedOculus).status.loyaltyCounters == 4
#guard (chandraTokens facedOculus "Mindseeker Oculus").all (fun o =>
  o.status.plusOnePlusOne == 0 && !o.status.tapped && facedOculus.hasHaste o)
#guard (fraRuling 784).comment.contains "Any enters abilities of the copied creature will trigger"
#guard (fraRuling 787).comment.contains "It doesn't copy whether that creature is tapped"

/- Ruling 785: a copy of Guiding Hydra has X = 0, so it enters with no
counters and dies as a 1/0. -/
#guard
  let g := addPermanent afterDraw guidingHydra ⟨1⟩ ⟨1⟩
  let g := g.recordPutCounters (namedPermanent g "Guiding Hydra").id .plusOnePlusOne 3
  let g := faceYourselfAt g
  (chandraTokens g "Guiding Hydra").isEmpty && g.battlefield.any (fun o => o.name == "Guiding Hydra")
#guard (fraRuling 785).comment.contains "X is considered to be 0"

/- Rulings 786 / 789: a token, or a creature copying something, is copied as
what it is: a Cadet copy is a 2/2 Cadet. -/
#guard
  let g := faceYourselfAt (afterDraw.createKindTokens ⟨1⟩ .cadet 1)
  (chandraTokens g "Cadet").size == 1 &&
    (chandraTokens g "Cadet").all (fun o => g.power o == 2 && g.hasSubtype o .wizard)
#guard (fraRuling 786).comment.contains "copies the original characteristics of that token"
#guard (fraRuling 789).comment.contains "enters the battlefield as whatever that creature copied"

/- Ruling 788: the tokens see each other enter. The Mentor of the Meek copy
sees the Grizzly Bears copy enter. -/
#guard
  let g := addPermanent (addPermanent afterDraw mentorOfTheMeek ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withRedMana (addToHand g faceYourself ⟨0⟩) ⟨0⟩ 7
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Face Yourself").id (.player ⟨1⟩)
  let g := passBoth (mustApply g ⟨0⟩ .pay)
  g.stack.any (fun e =>
    e.controller == ⟨0⟩ && mentions (g.object! e.objectId).name "Mentor of the Meek")
#guard (fraRuling 788).comment.contains "The tokens see each other enter the battlefield"

/- At the end step, the copies are sacrificed unless Chandra controls a
planeswalker. -/
#guard
  let g := faceYourselfAt (addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩)
  let g := resolveStack (skipTo g .end 80) 20
  (chandraTokens g "Grizzly Bears").isEmpty
#guard
  let g := faceYourselfAt (addPermanent (afterDraw.empowerJace ⟨0⟩ 2) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g := resolveStack (skipTo g .end 80) 20
  (chandraTokens g "Grizzly Bears").size == 1

end Mtg.Engine.FraRulingTests.Part2

-- Merged from FraOracleTests6.lean
/-
# Engine behavior for Reality Fracture (FRA) judge rulings (part 6)

Tam, the Possibility: proliferating X times (CR 701.34). Winter, Team
Player: convoke (CR 702.51) and its cast trigger. Loyalty abilities granted
to planeswalkers, and Way of the Cryomancer's copy.
-/

namespace Mtg.Engine.FraRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- Chandra controls Tam, a Jace token, and Ajani Resolute (two planeswalker
types). Nissa controls Grizzly Bears with a +1/+1 counter and a shield
counter, and has one poison counter. -/
def tamBoard : Game :=
  let g := addPermanent (afterDraw.empowerJace ⟨0⟩ 2) tamThePossibility ⟨0⟩ ⟨0⟩
  let g := enterPermanent g ajaniResolute ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := (g.recordPutCounters bears.id .plusOnePlusOne 1).recordPutCounters bears.id .shield 1
  let g := g.addPlayerCounters ⟨1⟩ .poison 1
  [Color.white, .blue, .black, .red, .green].foldl (fun g c => withMana g ⟨0⟩ c 1) g

def tamActivated : Game :=
  let g := mustApply tamBoard ⟨0⟩ (.activate (namedPermanent tamBoard "Tam, the Possibility").id 0)
  mustApply g ⟨0⟩ .pay

/- Ruling 883: players may respond while the ability is on the stack. -/
#guard tamActivated.stack.size == 1
#guard (mustApply tamActivated ⟨0⟩ .pass).hasPriority ⟨1⟩
#guard (fraRuling 883).comment.contains "Players can respond to a spell or ability"

/-- Ruling 878: X is determined as the ability resolves: two types. -/
def tamResolving : Game := passBoth tamActivated

#guard tamResolving.pending == .chooseProliferate ⟨0⟩ 2
#guard (fraRuling 878).comment.contains "determined only once"

/- Ruling 880: no player can act between proliferations. -/
#guard !tamResolving.hasPriority ⟨0⟩ && !tamResolving.hasPriority ⟨1⟩
#guard (fraRuling 880).comment.contains "players can't respond between proliferating"

/-- Ruling 881: an opponent's permanent and an opponent can be chosen.
Ruling 879: each kind of counter already there gets another. -/
def tamFirst : Game :=
  mustApply tamResolving ⟨0⟩ (.targets #[
    .permanent (namedPermanent tamResolving "Grizzly Bears").id,
    .permanent (jaceTokenOf tamResolving).id,
    .player ⟨1⟩])

#guard (namedPermanent tamFirst "Grizzly Bears").status.plusOnePlusOne == 2
#guard (namedPermanent tamFirst "Grizzly Bears").status.shield == 2
#guard (jaceTokenOf tamFirst).status.loyaltyCounters == 3
#guard (tamFirst.player ⟨1⟩).poison == 2
#guard tamFirst.pending == .chooseProliferate ⟨0⟩ 1
#guard (fraRuling 879).comment.contains "it must get one of each kind of counter it already has"
#guard (fraRuling 881).comment.contains "including ones controlled by opponents"

/- Ruling 881: cards in other zones, and permanents without counters,
can't be chosen. -/
#guard
  let g := addToGraveyard tamFirst grizzlyBears ⟨0⟩
  let card := graveyardCard g ⟨0⟩ "Grizzly Bears"
  !(g.apply ⟨0⟩ (.targets #[.permanent card.id])).isOk &&
    !(g.apply ⟨0⟩ (.targets #[.card card.id])).isOk
#guard !(tamFirst.apply ⟨0⟩
  (.targets #[.permanent (namedPermanent tamFirst "Tam, the Possibility").id])).isOk
#guard (fraRuling 881).comment.contains "You can't choose cards in any zone other than the battlefield"

/-- Ruling 878: X stays 2 even if a planeswalker leaves before the second
proliferation. Rulings 882 / 886: the second time may choose nothing. -/
def tamSecond : Game :=
  let ajani := namedPermanent tamFirst "Ajani Resolute"
  let (g, _) := tamFirst.move ajani.id (.graveyard ⟨0⟩) none
  mustApply g ⟨0⟩ (.targets #[])

#guard tamSecond.pending == .none
#guard (namedPermanent tamSecond "Grizzly Bears").status.plusOnePlusOne == 2
#guard (jaceTokenOf tamSecond).status.loyaltyCounters == 3
#guard (fraRuling 882).comment.contains "you don't have to choose any permanents at all"
#guard (fraRuling 886).comment.contains "you don't have to choose the same set"

/-!
## Winter, Team Player and convoke (rulings 863–869)
-/

/-- Chandra holds Winter and two red mana, and controls three Cadets that
entered this turn. -/
def winterInHand : Game :=
  let g := (emptyHand afterDraw ⟨0⟩).createKindTokens ⟨0⟩ .cadet 3
  withRedMana (addToHand g winterTeamPlayer ⟨0⟩) ⟨0⟩ 2

def winterProposed : Game :=
  mustApply winterInHand ⟨0⟩ (.cast (handCardNamed winterInHand ⟨0⟩ "Winter, Team Player").id)

def cadetIds (g : Game) : Array ObjectId :=
  (g.battlefield.filter (fun o => o.name == "Cadet")).map (·.id)

/-- Ruling 867: creatures that entered this turn can convoke. Ruling 869:
convoke pays part of the total cost; Winter's mana value is still 5. -/
def winterConvoked : Game := mustApply winterProposed ⟨0⟩ (.choosePermanents (cadetIds winterProposed))

#guard winterConvoked.battlefield.all (fun o => o.name != "Cadet" || o.status.tapped)
#guard
  match winterConvoked.proposedSpell with
  | some prop => prop.cost.manaValue == 2 && prop.cost.coloredCount .red == 1
  | none => false
#guard
  let g := passBoth (mustApply winterConvoked ⟨0⟩ .pay)
  g.battlefield.any (fun o => o.name == "Winter, Team Player") &&
    g.objectManaValue (namedPermanent g "Winter, Team Player") == 5
#guard (fraRuling 867).comment.contains "even one you haven't controlled continuously"
#guard (fraRuling 869).comment.contains "Convoke doesn't change a spell's mana cost or mana value"

/- A reversed cast untaps the convoking creatures (CR 734.1). -/
#guard
  let p := winterConvoked.proposedSpell.get!
  let g := winterConvoked.changeProposal (.cost (p.cost.addGeneric 9))
  let g := mustApply g ⟨0⟩ .pay
  g.battlefield.all (fun o => o.name != "Cadet" || !o.status.tapped)

/-- Ruling 865: a multicolored creature pays {1} or one mana of its colors. -/
def testRedGreenBear : CardDef :=
  creature "Test Gruul Bear" (ManaCost.ofColors [.red, .green]) #[.bear] 2 2

#guard
  let g := addPermanent winterInHand testRedGreenBear ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Winter, Team Player").id)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "Test Gruul Bear").id])
  match g.proposedSpell with
  | some prop => prop.cost.coloredCount .red == 0 && prop.cost.manaValue == 4
  | none => false
#guard (fraRuling 865).comment.contains "one mana of your choice of any of that creature's colors"

/- Ruling 863: a creature tapped for mana can't also convoke. -/
#guard
  let g := addPermanent winterInHand llanowarElves ⟨0⟩ ⟨0⟩
  let elves := namedPermanent g "Llanowar Elves"
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Winter, Team Player").id)
  let g := mustApply g ⟨0⟩ (.tapForMana elves.id (.colored .green))
  rejects g ⟨0⟩ (.choosePermanents #[elves.id]) "already tapped"
#guard (fraRuling 863).comment.contains "You won't be able to tap it again for convoke"

/- Ruling 864: convoke works with an alternative cost. A Bestial Incursion
with convoke cast with flashback has its {5}{G} paid by convoke. -/
#guard
  let card := { bestialIncursion with keywords := KeywordAbility.add bestialIncursion.keywords Keyword.convoke }
  let g := addToGraveyard ((emptyHand afterDraw ⟨0⟩).createKindTokens ⟨0⟩ .cadet 5) card ⟨0⟩
  let g := withGreenMana g ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (graveyardCard g ⟨0⟩ "Bestial Incursion").id)
  let g := mustApply g ⟨0⟩ (.choosePermanents (cadetIds g))
  match g.proposedSpell with
  | some prop => prop.cost.manaValue == 1 && prop.cost.coloredCount .green == 1
  | none => false
#guard (fraRuling 864).comment.contains "it can be used in conjunction with alternative costs"

/- Ruling 866: an attacking creature tapped to convoke stays attacking.
Blossom-Blessed Angel has vigilance, so it is untapped while attacking. -/
#guard
  let shockConvoke := { shock with manaCost := ManaCost.ofGeneric 1, keywords := #[Keyword.convoke] }
  let g := addPermanent (emptyHand afterDraw ⟨0⟩) blossomBlessedAngel ⟨0⟩ ⟨0⟩
  let g := addToHand g shockConvoke ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Blossom-Blessed Angel").id])
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Shock").id (.player ⟨1⟩)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "Blossom-Blessed Angel").id])
  let g := mustApply g ⟨0⟩ .pay
  let angel := namedPermanent g "Blossom-Blessed Angel"
  angel.status.tapped && angel.status.attacking
#guard (fraRuling 866).comment.contains "won't cause that creature to stop attacking or blocking"

/- Ruling 868: Winter's trigger resolves before the spell. -/
#guard
  let g := castShockAtNissa (addPermanent afterDraw winterTeamPlayer ⟨0⟩ ⟨0⟩)
  let g := passBoth g
  topOfStack g == "Shock" &&
    g.power (namedPermanent g "Winter, Team Player") == 4
#guard (fraRuling 868).comment.contains "resolves before the spell that caused it to trigger"

/-!
## Granted loyalty abilities and Way of the Cryomancer (rulings 779 / 843–846)
-/

/-- Chandra's Jace token has five loyalty and the abilities Way of the
Cryomancer and Way of the Healer grant: own [−1] and [−3], then the granted
[−3] copy and [−2] Cadet. -/
def grantedJace : Game :=
  let g := afterDraw.empowerJace ⟨0⟩ 5
  addPermanent (addPermanent g wayOfTheCryomancer ⟨0⟩ ⟨0⟩) wayOfTheHealer ⟨0⟩ ⟨0⟩

#guard (grantedJace.activatedAbilitiesOf (jaceTokenOf grantedJace)).map (·.cost.loyalty) ==
  #[some (.minus 1), some (.minus 3), some (.minus 3), some (.minus 2)]

/- Ruling 779: with granted abilities, still one loyalty ability per turn. -/
#guard
  let g := mustApply grantedJace ⟨0⟩ (.activate (jaceTokenOf grantedJace).id 3)
  let g := resolveStack g 20
  g.battlefield.any (fun o => o.name == "Cadet") &&
    rejects g ⟨0⟩ (.activate (jaceTokenOf g).id 0) "already been activated"

/-- Activate the granted [−3] and resolve it. -/
def cryomancerReady : Game :=
  resolveStack (mustApply grantedJace ⟨0⟩ (.activate (jaceTokenOf grantedJace).id 2)) 20

#guard (cryomancerReady.delayedTriggers.filter (fun dt =>
  dt.controller == ⟨0⟩ && dt.kind == .copyNextInstantSorceryThisTurn)).size == 1

/- Ruling 844: the copy has the same targets. Shock and its copy each deal
2 damage to Nissa. Only the next instant or sorcery is copied. -/
#guard
  let g := castShockAtNissa cryomancerReady
  g.stack.size == 2 && (resolveStack g 20 |>.player ⟨1⟩).life == 16 &&
    !(g.delayedTriggers.any (fun dt =>
      dt.controller == ⟨0⟩ && dt.kind == .copyNextInstantSorceryThisTurn))
#guard (fraRuling 844).comment.contains "The copy will have the same targets"

/-- Ruling 845: the copy has the same value of X. -/
def testXSorcery : CardDef :=
  { name := "Test X Sorcery", manaCost := { symbols := #[.x, .colored .white] }
    types := #[.sorcery], spellAbility := some { effect := Effect.createTokens .cadet 1 } }

#guard
  let g := withWhiteMana (addToHand cryomancerReady testXSorcery ⟨0⟩) ⟨0⟩ 3
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Test X Sorcery").id)
  let g := passBoth (mustApply (mustApply g ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay)
  g.stack.size == 2 && g.stack.all (fun e => (g.object! e.objectId).chosenX == some 2)
#guard (fraRuling 845).comment.contains "the copy has the same value of X"

/-- Ruling 846: choices made on resolution are made separately for the copy.
Each resolution of a create-and-surveil spell surveils on its own. -/
def testPeerReview : CardDef :=
  { name := "Test Peer Review", manaCost := ManaCost.ofColor .blue
    types := #[.sorcery], spellAbility := some { effect := Effect.createTokensThenSurveil .cadet 1 1 } }

#guard
  let g := withBlueMana (addToHand cryomancerReady testPeerReview ⟨0⟩) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Test Peer Review").id)
  let g := resolveStack (mustApply g ⟨0⟩ .pay) 30
  (g.log.filter (fun s => mentions s "surveils 1")).size == 2
#guard (fraRuling 846).comment.contains "made separately when the copy resolves"

/- Ruling 843: no costs are paid for the copy, but a paid kicker still
counts for it. -/
#guard
  let kicked := { shock with keywords := #[.kicker (CostSpec.ofGeneric 1)] }
  let g := withRedMana (addToHand (emptyHand cryomancerReady ⟨0⟩) kicked ⟨0⟩) ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Shock").id)
  let g := mustApply g ⟨0⟩ (.announceKicker true)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply (passBoth (mustApply g ⟨0⟩ .pay)) ⟨0⟩ .decline
  g.stack.size == 2 && g.pending == .none &&
    g.stack.all (fun e => g.wasKicked e.objectId)
#guard (fraRuling 843).comment.contains "You can't choose to pay any additional costs for a copied spell"

end Mtg.Engine.FraRulingTests.Part3

-- Merged from FraOracleTests7.lean
/-
# Engine behavior for Reality Fracture (FRA) judge rulings (part 7)

Chandra, Torch of Defiance: casting the exiled card as her ability resolves,
her mana ability that uses the stack, and her emblem. Graft Surgeon,
Gardenize, Loot, the Nexus, Proft, Consulting Detective, Fblthp,
Roiling Canopy, Grim Repriser, Enlightened Confidant, Cryotheory Adept,
Campus Crier, and Compel Brutality.
-/

namespace Mtg.Engine.FraRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- Chandra enters with four loyalty and `top` on top of her library. -/
def chandraBoard (g : Game) (top : CardDef) : Game :=
  let g := addToLibraryTop (emptyHand g ⟨0⟩) top ⟨0⟩
  enterPermanent g chandraTorchOfDefiance ⟨0⟩

/-- Apply idle actions until `done` holds. -/
def stepUntil (g : Game) (done : Game → Bool) : Nat → Game
  | 0 => g
  | n + 1 => if done g then g else stepUntil (applyIdle g) done n

/-- Activate Chandra's first +1 and let it resolve. -/
def chandraExileTop (g : Game) : Game :=
  let chandra := namedPermanent g "Chandra, Torch of Defiance"
  passBoth (mustApply g ⟨0⟩ (.activate chandra.id 0))

def exiledNamed (g : Game) (name : String) : GameObject :=
  match g.objects.find? (fun o => o.zone == .exile && o.name == name) with
  | some o => o
  | none => panic! s!"expected {name} in exile"

/- Ruling 855: a land can't be cast, so Chandra deals 2 damage to each
opponent. -/
#guard
  let g := chandraExileTop (chandraBoard afterDraw forest)
  (g.player ⟨1⟩).life == 18 && g.pending == .none &&
    g.objects.any (fun o => o.zone == .exile && o.name == "Forest")
#guard (fraRuling 855).comment.contains "doesn't allow you to play lands"

/- Declining to cast also deals the damage. -/
#guard
  let g := chandraExileTop (chandraBoard afterDraw grizzlyBears)
  let g := mustApply g ⟨0⟩ .decline
  (g.player ⟨1⟩).life == 18

/-- Rulings 857 / 859: the card is cast as the ability resolves, ignoring the
creature's sorcery timing, and Chandra pays its costs. -/
def chandraCastsGiant : Game :=
  let g := withRedMana (chandraExileTop (chandraBoard afterDraw hillGiant)) ⟨0⟩ 4
  let g := mustApply g ⟨0⟩ (.cast (exiledNamed g "Hill Giant").id)
  mustApply g ⟨0⟩ .pay

#guard topOfStack chandraCastsGiant == "Hill Giant"
#guard (chandraCastsGiant.player ⟨0⟩).manaPool.total == 0
#guard (chandraCastsGiant.player ⟨1⟩).life == 20
#guard (passBoth chandraCastsGiant).battlefield.any (fun o => o.name == "Hill Giant")
#guard
  let g := chandraExileTop (chandraBoard afterDraw hillGiant)
  let giantId := (exiledNamed g "Hill Giant").id
  let g := mustApply g ⟨0⟩ (.cast giantId)
  let g := mustApply g ⟨0⟩ .pay
  g.stack.size == 1 && topOfStack g != "Hill Giant" && (g.object! giantId).zone == .exile &&
    (match g.pending with
     | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) => spec.eligible == #[giantId]
     | _ => false)
#guard (fraRuling 857).comment.contains "You pay the costs for the exiled card"
#guard (fraRuling 859).comment.contains "Timing permissions based on the card's type are ignored"

/- A cast spell with a target still announces it. -/
#guard
  let g := withRedMana (chandraExileTop (chandraBoard afterDraw shock)) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (exiledNamed g "Shock").id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  (passBoth g |>.player ⟨1⟩).life == 18

/- Ruling 856: Chandra's “+1: Add {R}{R}.” isn't a mana ability; it uses
the stack. -/
#guard
  let g := chandraBoard afterDraw forest
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Chandra, Torch of Defiance").id 1)
  g.stack.size == 1 && (passBoth g |>.player ⟨0⟩).manaPool.total == 2

/- Ruling 854: with two opponents, each is dealt 2 damage, 4 in total (as
the opposing team would be in Two-Headed Giant). -/
#guard
  let g := chandraBoard (skipTo threeStarted .precombatMain 80) forest
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Chandra, Torch of Defiance").id 0)
  let g := resolveStack g 20
  (g.player ⟨1⟩).life == 18 && (g.player ⟨2⟩).life == 18
#guard (fraRuling 854).comment.contains "4 damage total"

/-- Chandra with seven loyalty uses her −7 for the emblem. -/
def chandraEmblem : Game :=
  let g := chandraBoard afterDraw forest
  let chandra := namedPermanent g "Chandra, Torch of Defiance"
  let g := g.recordPutCounters chandra.id .loyalty 3
  passBoth (mustApply g ⟨0⟩ (.activate chandra.id 3))

/- Ruling 858: the emblem is colorless. -/
#guard chandraEmblem.objects.any (fun o =>
  o.zone == .command && o.controller == some ⟨0⟩ && o.printed.colors.isColorless)
#guard (fraRuling 858).comment.contains "The emblem created by Chandra's last ability is colorless"

/- Ruling 860: the emblem's trigger resolves before the spell. -/
#guard
  let g := castShockAtNissa chandraEmblem
  let g := stepUntil g (fun g => g.stack.size == 1) 20
  topOfStack g == "Shock" && (g.player ⟨1⟩).life == 15
#guard (fraRuling 860).comment.contains "resolves before the spell that caused it to trigger"

/-!
## Graft Surgeon (rulings 756 / 758)
-/

/-- Graft Surgeon enters with a +1/+1 counter; give it a shield counter too,
then it dies. Its trigger puts the same number of each kind of counter on
Grizzly Bears, not only its +1/+1 counters. -/
def graftSurgeonDied : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := enterPermanent g graftSurgeon ⟨0⟩
  let surgeon := namedPermanent g "Graft Surgeon"
  let g := g.recordPutCounters surgeon.id .shield 1
  let g := g.moveToOwnerGraveyard (g.object! surgeon.id) "Graft Surgeon dies"
  resolveStack (g.receivePriority ⟨0⟩) 20

#guard (namedPermanent (enterPermanent afterDraw graftSurgeon ⟨0⟩) "Graft Surgeon").status.plusOnePlusOne == 1
#guard (namedPermanent graftSurgeonDied "Grizzly Bears").status.plusOnePlusOne == 1
#guard (namedPermanent graftSurgeonDied "Grizzly Bears").status.shield == 1
#guard (fraRuling 756).comment.contains "not just its +1/+1 counters"
#guard (fraRuling 758).comment.contains "you put the same number of each kind of counter"

/-!
## Gardenize (ruling 792)
-/

/-- A creature Chandra controls dies, so Gardenize gets a charge counter. At
her next first main phase, Gardenize is destroyed with its trigger on the
stack, and its last-known counter still adds {G}. -/
def gardenizeNextMain : Game :=
  let g := addPermanent (addPermanent afterDraw gardenize ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.moveToOwnerGraveyard (namedPermanent g "Grizzly Bears") "Grizzly Bears dies"
  let g := resolveStack (g.receivePriority ⟨0⟩) 20
  let g := passBoth (skipTo g .end 80)
  let g := passBoth (skipTo g .end 80)
  skipTo g .precombatMain 80

#guard (namedPermanent gardenizeNextMain "Gardenize").status.charge == 1
#guard
  let g := gardenizeNextMain
  let (g, _) := g.move (namedPermanent g "Gardenize").id (.graveyard ⟨0⟩) none
  let g := resolveStack g 20
  g.activePlayer == ⟨0⟩ && (g.player ⟨0⟩).manaPool.total == 1
#guard (fraRuling 792).comment.contains "use the number of counters it had on it the last time"

/-!
## Loot, the Nexus (ruling 875)
-/

/- A 1/1 and two creatures with power 2 are two different powers. -/
#guard
  let g := addPermanent afterDraw lootTheNexus ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g llanowarElves ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩ (.tapForMana (namedPermanent g "Loot, the Nexus").id (.colored .blue))
  (g.player ⟨0⟩).manaPool.total == 2
#guard (fraRuling 875).comment.contains "A creature has different power from another"

/-!
## Proft, Consulting Detective (ruling 836)
-/

/-- Proft's ability waits until the scry is finished, then Chandra may pay
{2} to put a +1/+1 counter on Proft and draw. -/
def proftScrying : Game :=
  let g := addPermanent afterDraw proftConsultingDetective ⟨0⟩ ⟨0⟩
  withMana (g.beginScry ⟨0⟩ 1) ⟨0⟩ .blue 2

#guard proftScrying.pending == .scry ⟨0⟩ 1 && proftScrying.stack.isEmpty
#guard rejects proftScrying ⟨0⟩
  (.surveil (proftScrying.scryLookedIds ⟨0⟩ 1) #[]) "use scry"
#guard
  let g := mustApply proftScrying ⟨0⟩ (.scry (proftScrying.scryLookedIds ⟨0⟩ 1) #[])
  let hand := (g.player ⟨0⟩).hand.size
  let g := passBoth g
  let g := mustApply g ⟨0⟩ .payGeneric
  (namedPermanent g "Proft, Consulting Detective").status.plusOnePlusOne == 1 &&
    (g.player ⟨0⟩).hand.size == hand + 1
#guard (fraRuling 836).comment.contains "Proft's ability goes on the stack after you finish scrying or surveilling"

/-!
## Fblthp, Impossibly Lost (ruling 835)
-/

/-- Fblthp's combat damage triggers its ability. With one card left, the
second draw is from an empty library, but Chandra wins as it resolves,
before that state-based action. -/
def fblthpWins : Game :=
  let g := emptyLibrary afterDraw ⟨0⟩
  let g := addToLibraryTop g forest ⟨0⟩
  let g := addPermanent g fblthpImpossiblyLost ⟨0⟩ ⟨0⟩
  resolveStack (attackWith g #["Fblthp, Impossibly Lost"]) 20

#guard fblthpWins.result == some (.won ⟨0⟩)
#guard (fraRuling 835).comment.contains "this happens before those state-based actions"

/- With cards left, Chandra draws two and Fblthp is shuffled into her
library. -/
#guard
  let g := addPermanent afterDraw fblthpImpossiblyLost ⟨0⟩ ⟨0⟩
  let lib := (g.player ⟨0⟩).library.size
  let g := resolveStack (attackWith g #["Fblthp, Impossibly Lost"]) 20
  g.result.isNone && !g.battlefield.any (fun o => o.name == "Fblthp, Impossibly Lost") &&
    (g.player ⟨0⟩).library.size == lib - 2 + 1

/-!
## Roiling Canopy (rulings 818–820)
-/

def withForests (g : Game) (n : Nat) : Game :=
  (List.range n).foldl (fun g _ => addPermanent g forest ⟨0⟩ ⟨0⟩) g

def canopyBoard (forests : Nat) : Game :=
  let g := addPermanent afterDraw roilingCanopy ⟨0⟩ ⟨0⟩
  withForests (addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩) forests

/- Ruling 818: with five other Forests, a Forest entering triggers it; with
four, it doesn't trigger. -/
#guard
  let g := resolveStack (playLandNamed (canopyBoard 5) forest) 20
  g.power (namedPermanent g "Grizzly Bears") == 5
#guard
  let g := playLandNamed (canopyBoard 4) forest
  g.stack.isEmpty && g.waitingTriggers.isEmpty
#guard (fraRuling 818).comment.contains "intervening 'if' clause"

/-- Ruling 819: if the Forest that caused it leaves, the count is the same;
if another Forest leaves, the count drops and the ability does nothing. -/
def canopyTriggered : Game :=
  let g := playLandNamed (canopyBoard 5) forest
  match g.pending with
  | .chooseTargets _ => mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
  | _ => g

#guard
  let newest := (canopyTriggered.battlefield.filter (fun o => o.name == "Forest")).back!
  let (g, _) := canopyTriggered.move newest.id (.graveyard ⟨0⟩) none
  let g := resolveStack g 20
  g.power (namedPermanent g "Grizzly Bears") == 5
#guard
  let oldest := (canopyTriggered.battlefield.filter (fun o => o.name == "Forest"))[0]!
  let (g, _) := canopyTriggered.move oldest.id (.graveyard ⟨0⟩) none
  let g := resolveStack g 20
  g.power (namedPermanent g "Grizzly Bears") == 2
#guard (fraRuling 819).comment.contains "Roiling Canopy's count isn't affected"

/- Ruling 820: two Forests entering together each trigger it, each counting
the other. -/
#guard
  let g := canopyBoard 4
  let (g, f1) := g.allocObject forest ⟨0⟩ (.outside ⟨0⟩) none
  let (g, f2) := g.allocObject forest ⟨0⟩ (.outside ⟨0⟩) none
  let (g, (id1, id2)) := g.withBatchReturn none fun g =>
    let (g, id1) := g.putOntoBattlefield f1.id ⟨0⟩ (summoningSick := false)
    let (g, id2) := g.putOntoBattlefield f2.id ⟨0⟩ (summoningSick := false)
    (g, (id1, id2))
  let g := g.afterLandEnters (g.object! id1)
  let g := g.afterLandEnters (g.object! id2)
  let g := resolveStack (g.receivePriority ⟨0⟩) 30
  g.power (namedPermanent g "Grizzly Bears") == 8
#guard (fraRuling 820).comment.contains "takes into consideration the other Forests that entered at the same time"

/-!
## Grim Repriser (ruling 805)
-/

def repriserInGraveyard : Game :=
  withMana (withMana (addToGraveyard afterDraw grimRepriser ⟨0⟩) ⟨0⟩ .black 1) ⟨0⟩ .red 1

/- It can't be activated until an opponent is dealt noncombat damage this
turn; it didn't need to be in the graveyard then. It returns with a
finality counter. -/
#guard rejects repriserInGraveyard ⟨0⟩
  (.activate (graveyardCard repriserInGraveyard ⟨0⟩ "Grim Repriser").id 0) "noncombat damage"
#guard
  let g := repriserInGraveyard.dealDamageToPlayer ⟨1⟩ 1
    (source := some (graveyardCard repriserInGraveyard ⟨0⟩ "Grim Repriser"))
  let g := mustApply g ⟨0⟩ (.activate (graveyardCard g ⟨0⟩ "Grim Repriser").id 0)
  let g := resolveStack (mustApply g ⟨0⟩ .pay) 20
  (namedPermanent g "Grim Repriser").status.finality == 1
#guard (fraRuling 805).comment.contains "doesn't need to have been in your graveyard"

/-!
## Cryotheory Adept and stun counters (ruling 764)
-/

/-- Nissa's Grizzly Bears is already tapped; it can still be targeted and
gets a stun counter. Cryotheory Adept is exiled from the graveyard to pay. -/
def adeptStunned : Game :=
  let g := withBlueMana (addToGraveyard afterDraw cryotheoryAdept ⟨0⟩) ⟨0⟩ 4
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := setTapped g (namedPermanent g "Grizzly Bears").id true
  let g := mustApply g ⟨0⟩ (.activate (graveyardCard g ⟨0⟩ "Cryotheory Adept").id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Grizzly Bears").id))
  resolveStack (mustApply g ⟨0⟩ .pay) 20

#guard (namedPermanent adeptStunned "Grizzly Bears").status.stun == 1
#guard adeptStunned.objects.any (fun o => o.zone == .exile && o.name == "Cryotheory Adept")
#guard (fraRuling 764).comment.contains "doesn't need to be untapped"

/- In Nissa's untap step the stun counter is removed instead (CR 122.1d). -/
#guard
  let g := skipTo (passBoth (skipTo adeptStunned .end 80)) .upkeep 80
  let bears := namedPermanent g "Grizzly Bears"
  g.activePlayer == ⟨1⟩ && bears.status.tapped && bears.status.stun == 0

/- Campus Crier empowers Jace from the graveyard, exiling itself. -/
#guard
  let g := withMana (addToGraveyard afterDraw campusCrier ⟨0⟩) ⟨0⟩ .white 1
  let g := mustApply g ⟨0⟩ (.activate (graveyardCard g ⟨0⟩ "Campus Crier").id 0)
  let g := resolveStack (mustApply g ⟨0⟩ .pay) 20
  (jaceTokenOf g).status.loyaltyCounters == 2 &&
    g.objects.any (fun o => o.zone == .exile && o.name == "Campus Crier")

/-!
## Enlightened Confidant (ruling 750)
-/

/-- Chandra controls Enlightened Confidant with `top` on top of her library,
having gained `life`, and moves to her end step. -/
def confidantEndStep (life : Nat) (top : CardDef) : Game :=
  let g := addPermanent afterDraw enlightenedConfidant ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g top ⟨0⟩
  skipTo (g.gainLife ⟨0⟩ life) .end 80

/- Without life gained this turn, it doesn't trigger. -/
#guard (confidantEndStep 0 grizzlyBears).stack.isEmpty
/- Gaining 3 life: Grizzly Bears (mana value 2) surveiled into the graveyard
goes to Chandra's hand. -/
#guard
  let g := passBoth (confidantEndStep 3 grizzlyBears)
  let g := mustApply g ⟨0⟩ (.surveil #[] (g.scryLookedIds ⟨0⟩ 1))
  (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Grizzly Bears")
/- The life gained is checked as it resolves: gaining 1 more with the
ability on the stack lets Hill Giant (mana value 4) come back. -/
#guard
  let g := confidantEndStep 3 hillGiant
  let g := passBoth (g.gainLife ⟨0⟩ 1)
  let g := mustApply g ⟨0⟩ (.surveil #[] (g.scryLookedIds ⟨0⟩ 1))
  (g.player ⟨0⟩).hand.any (fun id => (g.object! id).name == "Hill Giant")
#guard
  let g := passBoth (confidantEndStep 3 hillGiant)
  let g := mustApply g ⟨0⟩ (.surveil #[] (g.scryLookedIds ⟨0⟩ 1))
  (g.player ⟨0⟩).graveyard.any (fun id => (g.object! id).name == "Hill Giant")
#guard (fraRuling 750).comment.contains "the last part of the ability will check how much life you've gained as the ability resolves"

/-!
## Compel Brutality (ruling 791)
-/

/-- Chandra's Grizzly Bears targets Nissa's Hill Giant with the first mode. -/
def compelCast (mode : Nat) (src dst : String) (g : Game) : Game :=
  let g := withGreenMana (addToHand (emptyHand g ⟨0⟩) compelBrutality ⟨0⟩) ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Compel Brutality").id)
  let g := mustApply g ⟨0⟩ (.chooseMode mode)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g src).id))
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g dst).id))
  mustApply g ⟨0⟩ .pay

def bearsVsGiant : Game :=
  addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩

/- The power is checked as the spell resolves: pumped to 4, the Bears kill
the Giant. -/
#guard
  let g := compelCast 0 "Grizzly Bears" "Hill Giant" bearsVsGiant
  let g := g.createEffect (.pump (namedPermanent g "Grizzly Bears").id 2 0)
  let g := passBoth g
  !g.battlefield.any (fun o => o.name == "Hill Giant")
/- If the Bears leave first, no damage is dealt. -/
#guard
  let g := compelCast 0 "Grizzly Bears" "Hill Giant" bearsVsGiant
  let (g, _) := g.move (namedPermanent g "Grizzly Bears").id (.graveyard ⟨0⟩) none
  let g := passBoth g
  (namedPermanent g "Hill Giant").status.damage == 0
/- The second mode uses a planeswalker's loyalty. -/
#guard
  let g := addPermanent (afterDraw.empowerJace ⟨0⟩ 3) hillGiant ⟨1⟩ ⟨1⟩
  let g := compelCast 1 "Jace" "Hill Giant" g
  let g := passBoth g
  !g.battlefield.any (fun o => o.name == "Hill Giant")
#guard (fraRuling 791).comment.contains "checked as the spell resolves"

end Mtg.Engine.FraRulingTests.Part4

-- Merged from FraOracleTests8.lean
/-
# Engine behavior for Reality Fracture (FRA) judge rulings (part 8)

Rulings whose situation needs a card from another set. Each such card is
parsed here from its Oracle text, so the catalog stays limited to its sets:

- Meddling Mage (Alara Reborn) names a prepare spell (ruling 745).
- The Ozolith (Ikoria: Lair of Behemoths) collects Graft Surgeon's counters
  alongside its dies trigger (ruling 757).
- Ezuri, Stalker of Spheres (Phyrexia: All Will Be One) triggers when Tam,
  the Possibility proliferates choosing nothing (ruling 884).
-/

namespace Mtg.Engine.FraRulingTests8.Part5
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

def meddlingMage : CardDef :=
  fromOracle [
    "Meddling Mage",
    "{W}{U}",
    "Creature — Human Wizard",
    "2/2",
    "As Meddling Mage enters, choose a nonland card name.",
    "Spells with the chosen name can't be cast."
  ]

def theOzolith : CardDef :=
  fromOracle [
    "The Ozolith",
    "{1}",
    "Legendary Artifact",
    "Whenever a creature you control leaves the battlefield, if it had counters on it, put those counters on The Ozolith.",
    "At the beginning of combat on your turn, if The Ozolith has counters on it, you may move all counters from The Ozolith onto target creature."
  ]

def ezuriStalkerOfSpheres : CardDef :=
  fromOracle [
    "Ezuri, Stalker of Spheres",
    "{2}{G}{U}",
    "Legendary Creature — Phyrexian Elf Warrior",
    "3/3",
    "When Ezuri enters, you may pay {3}. If you do, proliferate twice.",
    "Whenever you proliferate, draw a card."
  ]

/- Each card is fully parsed. -/
#guard [meddlingMage, theOzolith, ezuriStalkerOfSpheres].all (!keepsPrintedText ·)

/-! ## Ruling 745: naming a prepare spell -/

#guard (fraRuling 745).comment.contains "alternative prepare spell's name"

/-- The opponent's Meddling Mage enters while Vigorbloom Vanguard (prepare
spell Seed Suture) and Hexhaven Dueling Arena are in the game. -/
def mageEntered : Game :=
  let g := enterPermanent afterDraw vigorbloomVanguard me
  let g := addToHand (addToHand g vigorbloomVanguard me) hexhavenDuelingArena me
  enterPermanent g meddlingMage opp

def mageNamed (name : String) : Game := mustApply mageEntered opp (.chooseName name)

def seedSutureCopy (g : Game) : GameObject :=
  (g.objects.find? (fun o => o.zone == .exile && o.name == "Seed Suture")).get!

/- The Mage's controller names a card as it enters. -/
#guard
  match mageEntered.pending with
  | .chooseReplacement q choices =>
    q == opp && choices.any (·.kind == .asEntersChooseCardNamePrompt)
  | _ => false

/- The prepare spell's name may be chosen. It is judged by the prepare
spell's characteristics: Seed Suture is a sorcery, so it is a nonland name,
while the land Hexhaven Dueling Arena isn't one. -/
#guard (namedPermanent (mageNamed "Seed Suture") "Meddling Mage").status.chosenName == some "Seed Suture"
#guard (mageEntered.apply opp (.chooseName "Hexhaven Dueling Arena")).toOption.isNone
#guard (mageEntered.apply opp (.chooseName "Not A Card")).toOption.isNone

/- Naming Seed Suture stops the prepared copy from being cast, but not
Vigorbloom Vanguard itself. -/
#guard
  let g := everyColor (mageNamed "Seed Suture") me
  !g.canCast me (seedSutureCopy g) &&
    (g.apply me (.cast (seedSutureCopy g).id)).toOption.isNone &&
    g.canCast me (handObj g me "Vigorbloom Vanguard")

/- Naming the creature stops the creature spell, but the prepared copy is a
spell named Seed Suture and can still be cast. -/
#guard
  let g := everyColor (mageNamed "Vigorbloom Vanguard") me
  g.canCast me (seedSutureCopy g) && !g.canCast me (handObj g me "Vigorbloom Vanguard")

/-! ## Ruling 757: The Ozolith and Graft Surgeon -/

#guard (fraRuling 757).comment.contains "both The Ozolith and the target creature"

/-- Graft Surgeon (with the +1/+1 counter it entered with), Grizzly Bears,
and The Ozolith; Graft Surgeon then dies. -/
def surgeonDied : Game :=
  let g := enterPermanent afterDraw graftSurgeon me
  let g := addPermanent (addPermanent g grizzlyBears me me) theOzolith me me
  let surgeon := namedPermanent g "Graft Surgeon"
  settle (g.sacrificeToGraveyard surgeon "Chandra sacrifices Graft Surgeon")

#guard counters (enterPermanent afterDraw graftSurgeon me) "Graft Surgeon" == 1
#guard counters surgeonDied "The Ozolith" == 1 && counters surgeonDied "Grizzly Bears" == 1

/- A creature that leaves without counters doesn't trigger The Ozolith. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) theOzolith me me
  let g := stackTriggers (g.sacrificeToGraveyard (namedPermanent g "Grizzly Bears") "sacrificed")
  g.stack.isEmpty && counters g "The Ozolith" == 0

/- At the beginning of combat on your turn, The Ozolith may move its counters
onto a target creature. -/
#guard
  let g := passBoth (skipTo surgeonDied .beginningOfCombat 80)
  let g := settle g
  counters g "The Ozolith" == 0 && counters g "Grizzly Bears" == 2

/-! ## Ruling 884: “whenever you proliferate” -/

#guard (fraRuling 884).comment.contains "even if you chose no permanents or players"

/- Tam proliferates once (one planeswalker type), choosing nothing; Ezuri
still draws a card. -/
#guard
  let g := addPermanent (addPermanent afterDraw tamThePossibility me me) ezuriStalkerOfSpheres me me
  let g := pw ajaniResolute 2 g
  let before := handSize g me
  let g := activateNamed g "Tam, the Possibility" "Proliferate"
  let g := resolveTop g
  let g := mustApply g me (.targets #[])
  let g := settle g
  handSize g me == before + 1

/- Ezuri's enters ability: pay {3} to proliferate twice, drawing twice. -/
#guard
  let g := withMana (addPermanent afterDraw grizzlyBears me me) me .green 3
  let g := plusOnes g "Grizzly Bears" 1
  let before := handSize g me
  let g := resolveTop (stackTriggers (enterPermanent g ezuriStalkerOfSpheres me))
  let g := mustApply g me .accept
  let bears := (namedPermanent g "Grizzly Bears").id
  let g := mustApply g me (.targets #[.permanent bears])
  let g := mustApply g me (.targets #[.permanent bears])
  let g := settle g
  handSize g me == before + 2 && counters g "Grizzly Bears" == 3

end Mtg.Engine.FraRulingTests8.Part5
