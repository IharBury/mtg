import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RealityFractureFixtures
import Mtg.Engine.Tests.RulingLookup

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
#guard (fraRuling 778).comment.contains "it will not be put into its owner's graveyard"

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
#guard (fraRuling 732).comment.contains "create a blue Jace planeswalker token with 0 loyalty"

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
#guard (fraRuling 779).comment.contains "Only one loyalty ability of each planeswalker"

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
#guard (fraRuling 766).comment.contains "only one loyalty ability of each permanent"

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
#guard (fraRuling 856).comment.contains "Loyalty abilities can't be mana abilities"
#guard (fraRuling 862).comment.contains "Loyalty abilities can't be mana abilities"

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
#guard (fraRuling 731).comment.contains "you'll choose one of those tokens"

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
#guard (fraRuling 733).comment.contains "nontoken Jace planeswalkers"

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
#guard (fraRuling 734).comment.contains "You won't empower Jace"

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
#guard (fraRuling 735).comment.contains "only with their base characteristics"

/- Ruling 736: the copy of a prepare spell in exile doesn't cease to exist
when state-based actions are checked. -/
#guard (exiledCopies preparedAngel.checkSBA "Seed Suture").size == 1
#guard (fraRuling 736).comment.contains "this does not apply to copies of prepare spells"

/-- Ruling 737: unpreparing removes the copy; unpreparing an unprepared
creature does nothing. -/
def angelUnprepared : Game :=
  preparedAngel.unprepare (namedPermanent preparedAngel "Blossom-Blessed Angel")

#guard !(namedPermanent angelUnprepared "Blossom-Blessed Angel").status.prepared
#guard (exiledCopies angelUnprepared "Seed Suture").isEmpty
#guard
  let g := angelUnprepared.unprepare (namedPermanent angelUnprepared "Blossom-Blessed Angel")
  g.objects.size == angelUnprepared.objects.size && g.log.size == angelUnprepared.log.size
#guard (fraRuling 737).comment.contains "associated copy of its prepare spell in exile ceases to exist"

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
#guard (fraRuling 738).comment.contains "creature card in every zone"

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
#guard (fraRuling 739).comment.contains "Being prepared isn't a copiable value"

/-- Ruling 740: a prepared creature that stops being a creature stays
prepared, and its controller may still cast the copy. -/
def angelNoLongerCreature : Game :=
  let o := namedPermanent preparedAngel "Blossom-Blessed Angel"
  preparedAngel.createEffect (.returnedAsArtifact o.id)

#guard !angelNoLongerCreature.isCreature (namedPermanent angelNoLongerCreature "Blossom-Blessed Angel")
#guard (namedPermanent angelNoLongerCreature "Blossom-Blessed Angel").status.prepared
#guard angelNoLongerCreature.mayPlayFromExile ⟨0⟩ (seedSutureCopy angelNoLongerCreature)
#guard (fraRuling 740).comment.contains "it will still be prepared"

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
#guard (fraRuling 741).comment.contains "ignores copy exceptions"

/- Ruling 742: the copy stays only while its permanent is on the
battlefield and prepared. -/
#guard
  let o := namedPermanent preparedAngel "Blossom-Blessed Angel"
  let (g, _) := preparedAngel.move o.id (.graveyard ⟨0⟩) none
  (exiledCopies g "Seed Suture").isEmpty
#guard (fraRuling 742).comment.contains "That copy remains in exile"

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
#guard (fraRuling 743).comment.contains "won't cause it to become prepared a second time"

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
#guard (fraRuling 744).comment.contains "Only the current controller"

/- Ruling 746: losing all abilities doesn't unprepare the creature. -/
#guard
  let o := namedPermanent preparedAngel "Blossom-Blessed Angel"
  let g := preparedAngel.createEffect (.losesAbilitiesWhileSource o.id o.id)
  (namedPermanent g "Blossom-Blessed Angel").status.prepared &&
    (exiledCopies g "Seed Suture").size == 1
#guard (fraRuling 746).comment.contains "it won't stop being prepared"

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
#guard (fraRuling 747).comment.contains "A creature without a prepare spell can't become prepared"

/- Ruling 748: the copy is cast for its own mana cost, not an alternative
cost. -/
#guard preparedAngel.playManaCost (seedSutureCopy preparedAngel)
    (seedSutureCopy preparedAngel).printed ==
  (blossomBlessedAngel.prepareFace.map (·.manaCost)).getD ManaCost.empty
#guard (fraRuling 748).comment.contains "isn't casting it for an alternative cost"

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
#guard (fraRuling 749).comment.contains "the associated permanent will still not be prepared"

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
#guard (fraRuling 754).comment.contains "without having been cast"
#guard (fraRuling 33).comment.contains "before any other player can take any actions"

/- Rulings 752 / 753: the flashback cost replaces the mana cost; the mana
value is still that of the mana cost. -/
#guard
  let card := graveyardCard incursionInGraveyard ⟨0⟩ "Bestial Incursion"
  incursionInGraveyard.playManaCost card card.printed == bestialIncursion.flashback.get! &&
    incursionInGraveyard.objectManaValue card == 4
#guard (fraRuling 753).comment.contains "mana value of the spell is determined only by its mana cost"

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
#guard (fraRuling 32).comment.contains "will always be exiled afterward"
#guard (fraRuling 752).comment.contains "exile this card instead of putting it anywhere else"

/- Ruling 37: flashback follows the card's timing; a sorcery can't be cast
at the beginning of combat. -/
#guard
  let g := skipTo incursionInGraveyard .beginningOfCombat 80
  !g.canCast ⟨0⟩ (graveyardCard g ⟨0⟩ "Bestial Incursion")
#guard (fraRuling 37).comment.contains "you can cast a sorcery using flashback only when"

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
#guard (fraRuling 761).comment.contains "trigger once for each of those creatures"

/-- Ruling 762: if Hortimancer is dealt lethal damage as you gain life, it
dies before its counter arrives. -/
def hortimancerTradesWithBears : Game :=
  let g := addPermanent afterDraw unflinchingHortimancer ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withLifelink g "Unflinching Hortimancer"
  attackWith g #["Unflinching Hortimancer"] #[("Grizzly Bears", "Unflinching Hortimancer")]

#guard (hortimancerTradesWithBears.player ⟨0⟩).life == 22
#guard !hortimancerTradesWithBears.battlefield.any (fun o => o.name == "Unflinching Hortimancer")
#guard (fraRuling 762).comment.contains "won't receive a counter from its ability in time"

/-- Rulings 876 / 877: Titanbones triggers once per lifelink creature and
puts two +1/+1 counters on itself each time. -/
def titanbonesTwoLifelinkers : Game :=
  let g := addPermanent afterDraw titanbonesToweringHeart ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := withLifelink (withLifelink g "Grizzly Bears") "Gray Ogre"
  resolveStack (attackWith g #["Grizzly Bears", "Gray Ogre"]) 20

#guard (namedPermanent titanbonesTwoLifelinkers "Titanbones, Towering Heart").status.plusOnePlusOne == 4
#guard (fraRuling 877).comment.contains "trigger once for each of those creatures"

def titanbonesTradesWithWurm : Game :=
  let g := addPermanent afterDraw titanbonesToweringHeart ⟨0⟩ ⟨0⟩
  let g := addPermanent g crawWurm ⟨1⟩ ⟨1⟩
  let g := withLifelink g "Titanbones, Towering Heart"
  attackWith g #["Titanbones, Towering Heart"] #[("Craw Wurm", "Titanbones, Towering Heart")]

#guard !titanbonesTradesWithWurm.battlefield.any (fun o => o.name == "Titanbones, Towering Heart")
#guard (fraRuling 876).comment.contains "won't receive a counter from his ability in time"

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
#guard (fraRuling 755).comment.contains "without taking into account any life you lost"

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
#guard (fraRuling 771).comment.contains "as one group"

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
#guard (fraRuling 772).comment.contains "determined as Break Under Pressure resolves"
#guard (fraRuling 773).comment.contains "targets only the opponent"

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
#guard (fraRuling 797).comment.contains "counts card types, not cards"

/- Ruling 800: legendary and basic are supertypes; a basic land card adds
only the land type. Kindred and battle are card types. -/
#guard
  let g := addToGraveyard (addToGraveyard goyfOnBattlefield forest ⟨0⟩) testArtifactCreature ⟨0⟩
  g.graveyardCardTypeCount == 3
#guard (fraRuling 800).comment.contains "Legendary, basic, and snow are supertypes"
#guard (fraRuling 801).comment.contains "kindred"

/- Ruling 799: the ability works in every zone. In a graveyard alone,
Tarmogoyf counts itself and is 1/2. -/
#guard
  let g := addToGraveyard afterDraw tarmogoyf ⟨0⟩
  let o := graveyardCard g ⟨0⟩ "Tarmogoyf"
  g.power o == 1 && g.toughness o == 2
#guard (fraRuling 799).comment.contains "works in all zones"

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
#guard (fraRuling 798).comment.contains "put into its owner's graveyard before state-based actions"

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
#guard (fraRuling 776).comment.contains "overrides any other effect that sets a creature's base power"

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
#guard (fraRuling 121).comment.contains "damage already marked on the creature is taken into account"

/- Ruling 790: for a planeswalker, excess is damage beyond its loyalty.
Jace, Reality Sculptor has 5, so 1 is excess. -/
#guard
  let g := violentEchoesAt (enterPermanent afterDraw jaceRealitySculptor ⟨1⟩)
    "Jace, Reality Sculptor"
  (jaceTokenOf g).status.loyaltyCounters == 1 &&
    !g.battlefield.any (fun o => o.name == "Jace, Reality Sculptor")
#guard (fraRuling 790).comment.contains "in excess of the planeswalker's loyalty"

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
#guard (fraRuling 793).comment.contains "artifact subtype Heartwood"

/- Ruling 823: the Ajani's Pridemate token has no mana cost. -/
#guard Game.pridemateToken.manaValue == 0
#guard (fraRuling 823).comment.contains "Its mana value is 0"

/- Ruling 888: Sculpture is a creature type and Treasure an artifact type. -/
#guard Game.sculptureToken.subtypes == #[.sculpture, .treasure]
#guard !isNoncreatureSubtype "Sculpture" && isNoncreatureSubtype "Treasure"
#guard (fraRuling 888).comment.contains "Sculpture is a creature type"

/-!
## Lands that enter tapped (rulings 808 / 809)
-/

/- Dedicated Commons enters tapped unless you control a planeswalker. -/
#guard (namedPermanent (playLandNamed afterDraw dedicatedCommons) "Dedicated Commons").status.tapped
#guard !(namedPermanent (playLandNamed (afterDraw.empowerJace ⟨0⟩ 1) dedicatedCommons)
  "Dedicated Commons").status.tapped
#guard (fraRuling 808).comment.contains "that planeswalker isn't considered"

/- Deserted Beach enters tapped unless you control two or more other lands. -/
#guard
  let g := addPermanent afterDraw plains ⟨0⟩ ⟨0⟩
  (namedPermanent (playLandNamed g desertedBeach) "Deserted Beach").status.tapped
#guard
  let g := addPermanent (addPermanent afterDraw plains ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩
  !(namedPermanent (playLandNamed g desertedBeach) "Deserted Beach").status.tapped
#guard (fraRuling 809).comment.contains "those other lands are not counted"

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
#guard (fraRuling 827).comment.contains "can't reduce the total cost to cast the spell below {W}"
#guard (fraRuling 829).comment.contains "mana value doesn't change"

/- Rulings 870 / 872: Ghalta the Unstoppable uses the greatest power and
can't go below {G}. -/
#guard
  let c := ghaltaCost (addPermanent afterDraw crawWurm ⟨0⟩ ⟨0⟩) ghaltaTheUnstoppable
  c.manaValue == 3 && c.coloredCount .green == 1
#guard ghaltaTheUnstoppable.manaValue == 9
#guard (fraRuling 870).comment.contains "below {G}"
#guard (fraRuling 872).comment.contains "mana value doesn't change"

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
#guard (fraRuling 874).comment.contains "The first step of casting a spell is to move it to the stack"
#guard (fraRuling 824).comment.contains "The first step of casting a spell is to move it to the stack"

/- Rulings 873 / 826: no player may act until the spell is paid for. -/
#guard !ghaltaProposed.hasPriority ⟨1⟩
#guard !(ghaltaProposed.apply ⟨1⟩ .pass).isOk
#guard (fraRuling 873).comment.contains "no player may take actions until the spell has been paid for"
#guard (fraRuling 826).comment.contains "no player may take actions until the spell has been paid for"

/- Rulings 871 / 828: the determined cost stays locked even if the greatest
power changes while paying. -/
#guard
  let o := namedPermanent ghaltaProposed "Test Hand Sizer"
  let g := ghaltaProposed.createEffect (.pump o.id 10 0)
  let g := withGreenMana g ⟨0⟩ 6
  let g := mustApply g ⟨0⟩ .pay
  g.stack.size == 1 && (g.player ⟨0⟩).manaPool.total == 0
#guard (fraRuling 871).comment.contains "the cost to cast Ghalta remains what you previously determined"
#guard (fraRuling 828).comment.contains "the cost to cast Ghalta remains what you previously determined"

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
#guard (fraRuling 567).comment.contains "No card will be exiled"
#guard (fraRuling 568).comment.contains "No card will be exiled"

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
#guard (fraRuling 388).comment.contains "you may play it only during your main phase"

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
#guard (fraRuling 837).comment.contains "limited to mana abilities"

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
#guard (fraRuling 838).comment.contains "Split second doesn't stop triggered abilities"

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
#guard (fraRuling 839).comment.contains "that spell can't be cast if a spell with split second is on the stack"

/-- Ruling 841: once Shock resolves, Nissa may cast spells again. -/
def samutShockResolved : Game := mustApply samutShock ⟨1⟩ .pass

#guard !samutShockResolved.splitSecondOnStack
#guard (samutShockResolved.player ⟨1⟩).life == 18
#guard
  let g := mustApply samutShockResolved ⟨0⟩ .pass
  (g.apply ⟨1⟩ (.cast (handCardNamed g ⟨1⟩ "Lightning Bolt").id)).isOk
#guard (fraRuling 841).comment.contains "players may again cast spells"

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
#guard (fraRuling 840).comment.contains "won't affect spells and abilities that are already on the stack"

/-!
## Karn, Argent Defender (rulings 890–893)
-/

def withKarn : Game := addPermanent afterDraw karnArgentDefender ⟨0⟩ ⟨0⟩

/-- Ruling 892: a creature entering doesn't cause abilities to trigger, so
Mindseeker Oculus's empower trigger never happens. -/
def oculusUnderKarn : Game :=
  passBoth ((enterPermanent withKarn mindseekerOculus ⟨0⟩).receivePriority ⟨0⟩)

#guard (oculusUnderKarn.jacePlaneswalkerTokens ⟨0⟩).isEmpty
#guard (fraRuling 892).comment.contains "Look at the permanent as it exists on the battlefield"

/- Ruling 890: replacement effects still apply. The Angel enters prepared,
and a planeswalker enters with loyalty. -/
#guard
  let g := enterPermanent withKarn blossomBlessedAngel ⟨0⟩
  (namedPermanent g "Blossom-Blessed Angel").status.prepared
#guard
  let g := enterPermanent withKarn jaceRealitySculptor ⟨0⟩
  (namedPermanent g "Jace, Reality Sculptor").status.loyaltyCounters == 5
#guard (fraRuling 890).comment.contains "Replacement effects"

/- Ruling 891: Karn entering doesn't trigger Mentor of the Meek either. -/
#guard
  let g := addPermanent afterDraw mentorOfTheMeek ⟨0⟩ ⟨0⟩
  let g := enterPermanent g karnArgentDefender ⟨0⟩
  g.waitingTriggers.isEmpty
#guard
  let g := addPermanent afterDraw mentorOfTheMeek ⟨0⟩ ⟨0⟩
  let g := enterPermanent g grizzlyBears ⟨0⟩
  !g.waitingTriggers.isEmpty
#guard (fraRuling 891).comment.contains "neither one will cause triggered abilities to trigger"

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
#guard (fraRuling 893).comment.contains "If an artifact land or creature land you control enters"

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

end Mtg.Engine.FraRulingTests.Part3
