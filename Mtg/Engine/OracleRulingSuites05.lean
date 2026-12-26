import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.MarvelUniverse

/-! ## Consolidated from `FraCardTests.lean` -/

section
/-! ## Consolidated from `FraCardTests.lean` -/

-- Merged from FraCardTests.lean
/-!
# Reality Fracture cards: spells

Game-state checks for every Reality Fracture instant and sorcery (and
prepare spell) whose rules text the parser now models. Each card is parsed
from its printed text, cast, and resolved.
-/

namespace Mtg.Engine.FraCardTests.Part1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests

/- Every FRA spell's rules text is modeled: no printed text is left over. -/
#guard [generousRevival, hexhavenBattalion, kindredJudgment, loyalTutor,
    predictivePreparations, prophesiedEnd, refuteDestiny, returnToTheLightRealms,
    surgicalPrecision, yourFateEndsHere, countersculpt, cruelCalculations,
    icyReception, preciseRedaction, sphinxsApproach, unsummon, castAwayDoubt,
    extendedAbsence, extrapolateTheImpossible, overwriteTheMultiverse, rewriteRegrets,
    riseOfTheDeathbringer, silenceTheEcho, solveForDisappointment, terminalCriticism,
    vraskasFinalMercy, artifistAcumen, awakenTheInferno, essenceBurn,
    fulminousForte, wrathOfTheBloodmane, flourishingGrapple, restoreWithEmpathy,
    somethingWorthSaving, tethermagesAdvantage, chargeTheSanctum, clashOfElements,
    entrustTheSpark, fateholdCharm, konstrariCharm, recursiveRecruitment,
    stingerquillCharm, stingingVitriol, tamsResistance, theorixCharm, twinnedVision,
    twistedFates, vigorbloomCharm, vindictiveTriumph].all (!keepsPrintedText ·)

/-! ## White -/

/- Generous Revival returns a creature card with mana value 3 or less with an
additional +1/+1 counter; Hill Giant (mana value 4) isn't a legal target. -/
#guard
  let g := addToGraveyard afterDraw grizzlyBears me
  let g := resolved (castFra g generousRevival [gyTarget g me "Grizzly Bears"])
  counters g "Grizzly Bears" == 1
#guard
  let g := addToGraveyard afterDraw hillGiant me
  castRejected g generousRevival [gyTarget g me "Hill Giant"]
#guard generousRevival.flashback.isSome

/- Hexhaven Battalion creates three Cadets and empowers Jace 2. -/
#guard
  let g := resolved (castFra afterDraw hexhavenBattalion)
  creaturesNamed g "Cadet" == 3 && (jaceTokenOf g).status.loyaltyCounters == 2

/- Kindred Judgment: the caster chooses Bear, the type of their creatures, so
only the opponent's Hill Giant and Gray Ogre are destroyed. -/
#guard
  let g := addPermanent withGiant grayOgre opp opp
  let g := addPermanent g grizzlyBears me me
  let g := resolved (castFra g kindredJudgment)
  onBattlefield g "Grizzly Bears" && !onBattlefield g "Hill Giant" && !onBattlefield g "Gray Ogre"

/- Loyal Tutor puts a planeswalker card on top of the library. -/
#guard
  let g := addToLibraryTop afterDraw jaceRealitySculptor me
  let g := addToLibraryTop g grizzlyBears me
  let g := resolved (castFra g loyalTutor)
  ((g.player me).library.back?.map (fun id => (g.object! id).name)) == some "Jace, Reality Sculptor"

/- Predictive Preparations puts a counter on each of two target creatures. -/
#guard
  let g := addPermanent withBears grizzlyBears me me
  let mine := (g.permanentsOf me).find? (·.name == "Grizzly Bears") |>.get!
  let theirs := (g.permanentsOf opp).find? (·.name == "Grizzly Bears") |>.get!
  let g := resolved (castFra g predictivePreparations
    [.targets #[.permanent mine.id, .permanent theirs.id]])
  (g.object! mine.id).status.plusOnePlusOne == 1 && (g.object! theirs.id).status.plusOnePlusOne == 1

/- Prophesied End: a creature that wasn't attacking is destroyed and its
controller draws a card. -/
#guard
  let before := handSize withBears opp
  let g := resolved (castFra withBears prophesiedEnd [tgt withBears "Grizzly Bears"])
  !onBattlefield g "Grizzly Bears" && handSize g opp == before + 1

/- Refute Destiny exiles a green or blue creature or planeswalker, then
surveils 1. A red creature isn't a legal target. -/
#guard
  let g := castFra withBears refuteDestiny [tgt withBears "Grizzly Bears"]
  let g := passBoth g
  inExile g "Grizzly Bears" && g.pending == .surveil me 1
#guard castRejected withGiant refuteDestiny [tgt withGiant "Hill Giant"]

/- Return to the Light Realms returns nonland permanent cards only. -/
#guard
  let g := addToGraveyard afterDraw grizzlyBears me
  let g := addToGraveyard g mountain me
  let g := addToGraveyard g hillGiant me
  let g := resolved (castFra g returnToTheLightRealms)
  onBattlefield g "Grizzly Bears" && onBattlefield g "Hill Giant" && inGraveyard g me "Mountain"

/- Surgical Precision: destroy a creature with toughness 4 or greater and gain
1 life, or draw a card and gain 2 life. -/
#guard
  let g := addPermanent afterDraw crawWurm opp opp
  let g := resolved (castFra g surgicalPrecision [.chooseMode 0, tgt g "Craw Wurm"])
  !onBattlefield g "Craw Wurm" && life g me == 21
#guard castRejected withBears surgicalPrecision [.chooseMode 0, tgt withBears "Grizzly Bears"]
#guard
  let g := resolved (castFra afterDraw surgicalPrecision [.chooseMode 1])
  life g me == 22 && handSize g me == handSize afterDraw me + 1

/- Your Fate Ends Here destroys a creature with mana value 3 or greater, then
surveils 1. -/
#guard
  let g := passBoth (castFra withGiant yourFateEndsHere [tgt withGiant "Hill Giant"])
  !onBattlefield g "Hill Giant" && g.pending == .surveil me 1
#guard castRejected withBears yourFateEndsHere [tgt withBears "Grizzly Bears"]

/-! ## Blue -/

/-- Cast Shock at the opponent and keep priority (it stays on the stack). -/
def shockOnStack (g : Game) : Game :=
  castFra g shock [.target (.player opp)]

def stackSpell (g : Game) (name : String) : Target :=
  match g.stack.find? (fun e => (g.object! e.objectId).name == name) with
  | some e => .card e.objectId
  | none => panic! s!"expected {name} on the stack"

/- Countersculpt counters target spell and empowers Jace 1. -/
#guard
  let g := shockOnStack afterDraw
  let g := castFra g countersculpt [.chooseAdditionalCost true, .target (stackSpell g "Shock")]
  let g := resolved g
  life g opp == 20 && inGraveyard g me "Shock" && (jaceTokenOf g).status.loyaltyCounters == 1

/- Cruel Calculations draws a card for each card milled from the target
player's library this turn. -/
#guard
  let g := afterDraw.mill opp 3
  let before := handSize g me
  let g := resolved (castFra g cruelCalculations [.target (.player opp)])
  handSize g me == before + 3

/- Icy Reception counters a creature spell unless its controller pays {3}, or
gives a creature minus five power. -/
#guard
  let g := castFra afterDraw grizzlyBears
  let g := castFra g icyReception [.chooseMode 0, .target (stackSpell g "Grizzly Bears")]
  let g := passBoth g
  match g.pending with
  | .resolutionChoice p (.chooseBool _ (some cost) _ _ (.interp true (some _)) _ _) =>
    if cost.soleGenericMana? == some 3 then
      let g := mustApply g p .decline
      inGraveyard (resolved g) me "Grizzly Bears"
    else false
  | _ => false
#guard
  let g := resolved (castFra withGiant icyReception [.chooseMode 1, tgt withGiant "Hill Giant"])
  g.power (namedPermanent g "Hill Giant") == -2

/- Precise Redaction counters only a white or black spell. -/
#guard
  let g := castFra afterDraw castAwayDoubt
  let g := resolved (castFra g preciseRedaction [.target (stackSpell g "Cast Away Doubt")])
  inGraveyard g me "Cast Away Doubt" && life g me == 20
#guard
  let g := shockOnStack afterDraw
  castRejected g preciseRedaction [.target (stackSpell g "Shock")]

/- Sphinx's Approach draws two; with four other cards named Sphinx's Approach
in the graveyard, exiling all five finds a Sphinx creature card. -/
def approachGraveyard : Game :=
  let g := addToLibraryTop afterDraw sphinxOfFalseConclusions me
  let g := addToLibraryTop (addToLibraryTop g forest me) forest me
  (List.range 4).foldl (fun g _ => addToGraveyard g sphinxsApproach me) g

#guard
  let before := handSize approachGraveyard me
  let g := passBoth (castFra approachGraveyard sphinxsApproach)
  handSize g me == before + 2 &&
    (match g.pending with
     | .resolutionChoice _ (.chooseBool _ (some cost) _ _ (.interp ..) _ _) =>
       cost.items.any (fun | .exile _ .stack .self => true | _ => false)
     | _ => false)
#guard
  let g := passBoth (castFra approachGraveyard sphinxsApproach)
  let g := mustApply g me .accept
  let g := applyIdle g
  onBattlefield g "Sphinx of False Conclusions" &&
    (g.objects.filter (fun o => o.zone == .exile && o.name == "Sphinx's Approach")).size == 5
#guard
  let g := resolved (castFra afterDraw sphinxsApproach)
  g.pending == .none

/- Unsummon returns a creature to its owner's hand. -/
#guard
  let g := resolved (castFra withBears unsummon [tgt withBears "Grizzly Bears"])
  inHand g opp "Grizzly Bears"

/- Unwind History (Diviner of Victory's prepare spell) returns a creature an
opponent controls with mana value 3 or less, then surveils 1. -/
#guard divinerOfVictory.prepareFace.any (·.spellEffect == some Effect.unwindHistory)
#guard
  let g := withBears.applyEffect me Effect.unwindHistory #[perm withBears "Grizzly Bears"]
  inHand g opp "Grizzly Bears" && g.pending == .surveil me 1

/- Arc of Fortune (Variable Chaser): each player may discard their hand and
draw seven, in turn order. -/
#guard variableChaser.prepareFace.any (·.spellEffect == some Effect.arcOfFortune)
#guard
  let g := afterDraw.applyEffect me Effect.arcOfFortune #[]
  let g := mustApply g me .accept
  let g := mustApply g opp .decline
  handSize g me == 7 && handSize g opp == handSize afterDraw opp &&
    (g.player me).graveyard.size == handSize afterDraw me

/-! ## Black -/

#guard
  let g := resolved (castFra afterDraw castAwayDoubt)
  life g me == 18 && life g opp == 18 && handSize g me == handSize afterDraw me + 2

#guard
  let g := resolved (castFra withBears extendedAbsence [tgt withBears "Grizzly Bears"])
  inExile g "Grizzly Bears" && life g opp == 19 && life g me == 21

/- Extrapolate the Impossible: reveal two cards with different names from
outside the game; an opponent chooses one for your hand. -/
def withSideboard : Game :=
  let g := insertObject afterDraw hillGiant me (.outside me)
  insertObject g crawWurm me (.outside me)

#guard
  let g := passBoth (castFra withSideboard extrapolateTheImpossible)
  let outside := (g.objects.filter (·.zone == .outside me)).map (·.id)
  let g := mustApply g me (.choosePermanents outside)
  match g.pending with
  | .resolutionChoice q (.chooseObjects { candidates := ids, action := .extrapolatePick _, .. }) =>
    q == opp &&
      let g := mustApply g opp (.choosePermanents (ids.extract 0 1))
      inHand g me "Hill Giant" && (g.objects.any (fun o => o.zone == .outside me && o.name == "Craw Wurm"))
  | _ => false
#guard
  let g := resolved (castFra afterDraw extrapolateTheImpossible)
  handSize g me == handSize afterDraw me
/- Ruling 774: the card that isn't chosen stays outside the game (checked
above: Craw Wurm is still outside). Ruling 775: cards outside the game are
the deck list's sideboard, which a game puts outside the game. -/
#guard
  let a : Seat := { name := "A", deck := Array.replicate 60 forest, sideboard := #[hillGiant, crawWurm] }
  let b : Seat := { name := "B", deck := Array.replicate 60 forest }
  match Start.start { seats := #[a, b], startingPlayer := some 0 } with
  | .ok g =>
    (g.player ⟨0⟩).sideboard.size == 2 &&
      ((g.materializeSideboard ⟨0⟩).objects.filter (·.zone == .outside ⟨0⟩)).size == 2
  | .error _ => false

#guard
  let g := addPermanent withBears grizzlyBears me me
  let g := addPermanent g hillGiant opp opp
  let g := resolved (castFra g overwriteTheMultiverse)
  !g.battlefield.any (g.isCreature ·) && (jaceTokenOf g).status.loyaltyCounters == 3

#guard
  let g := addToGraveyard afterDraw jaceRealitySculptor me
  let g := resolved (castFra g rewriteRegrets [gyTarget g me "Jace, Reality Sculptor"])
  (namedPermanent g "Jace, Reality Sculptor").status.loyaltyCounters == 5 &&
    (jaceTokenOf g).status.loyaltyCounters == 2

/- Rise of the Deathbringer: draw cards equal to the greatest power among your
creatures and lose that much life, or all creatures get minus three. -/
#guard
  let g := addPermanent afterDraw crawWurm me me
  let before := handSize g me
  let g := resolved (castFra g riseOfTheDeathbringer [.chooseMode 0])
  handSize g me == before + 6 && life g me == 14
#guard
  let g := addPermanent withGiant crawWurm me me
  let g := resolved (castFra g riseOfTheDeathbringer [.chooseMode 1])
  !onBattlefield g "Hill Giant" && g.toughness (namedPermanent g "Craw Wurm") == 1

/- Silence the Echo: the additional cost is sacrificing a creature or
planeswalker or paying {3}. -/
#guard silenceTheEcho.additionalCosts ==
  #[AdditionalCostSpec.mandatory (CostSpec.sacrificeCreatureOrPlaneswalkerOrPayGeneric 3)]
#guard
  let g := (withBears.empowerJace me 2)
  let g := castFra g silenceTheEcho [.chooseAdditionalCost false, tgt g "Grizzly Bears"]
  let g := mustApply g me (.sacrifice (jaceTokenOf g).id)
  let g := resolved g
  !onBattlefield g "Grizzly Bears" && (g.jacePlaneswalkerTokens me).isEmpty

/- Solve for Disappointment: you choose a nonland permanent card from the
target opponent's revealed hand. -/
#guard
  let g := addToHand afterDraw grizzlyBears opp
  let g := passBoth (castFra g solveForDisappointment [.target (.player opp)])
  let bears := handCardNamed g opp "Grizzly Bears"
  let g := mustApply g me (.choosePermanents #[bears.id])
  inGraveyard g opp "Grizzly Bears" && (jaceTokenOf g).status.loyaltyCounters == 1

#guard
  let g := resolved (castFra withGiant terminalCriticism [tgt withGiant "Hill Giant"])
  !onBattlefield g "Hill Giant" && life g me == 21
#guard castRejected withBears terminalCriticism [tgt withBears "Grizzly Bears"]

/- Vraska's Final Mercy: each mode keeps its own wording; only the second
mode empowers Jace. -/
#guard vraskasFinalMercy.modes.size == 2 &&
  vraskasFinalMercy.modes[0]!.body != Instruction.empowerJace 6
#guard
  let g := resolved (castFra withBears vraskasFinalMercy [.chooseMode 0, tgt withBears "Grizzly Bears"])
  !onBattlefield g "Grizzly Bears" && life g me == 18 && (g.jacePlaneswalkerTokens me).isEmpty
#guard
  let g := resolved (castFra afterDraw vraskasFinalMercy [.chooseMode 1])
  life g me == 18 && (jaceTokenOf g).status.loyaltyCounters == 6

/-! ## Red -/

#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := resolved (castFra g artifistAcumen)
  g.hasFirstStrike (namedPermanent g "Grizzly Bears") && handSize g me == handSize afterDraw me + 1

/- Awaken the Inferno: 6 damage to a creature or planeswalker an opponent
controls, and a +1/+1 counter on up to one creature you control. -/
#guard
  let g := addPermanent afterDraw crawWurm opp opp
  let g := addPermanent g grizzlyBears me me
  let g := resolved (castFra g awakenTheInferno [tgt g "Craw Wurm", tgt g "Grizzly Bears"])
  !onBattlefield g "Craw Wurm" && counters g "Grizzly Bears" == 1
#guard
  let g := addPermanent afterDraw crawWurm opp opp
  let g := resolved (castFra g awakenTheInferno [tgt g "Craw Wurm", .decline])
  !onBattlefield g "Craw Wurm"

/- Command the Stage creates a Cadet, then puts a counter on each other Wizard
token. -/
#guard
  let g := afterDraw.createKindTokens me .cadet 1
  let g := resolved (castFra g commandTheStage)
  creaturesNamed g "Cadet" == 2 &&
    (g.battlefield.filter (fun o => o.name == "Cadet" && o.status.plusOnePlusOne == 1)).size == 1

/- Essence Burn exiles the creature if it would die this turn. -/
#guard
  let g := resolved (castFra withBears essenceBurn [tgt withBears "Grizzly Bears"])
  inExile g "Grizzly Bears" && !inGraveyard g opp "Grizzly Bears"
#guard castRejected withGiant essenceBurn [tgt withGiant "Hill Giant"]

/- Fulminous Forte: 1 damage to each creature and planeswalker your opponents
control, or 5 damage to a creature or planeswalker. -/
#guard
  let g := addPermanent (enterPermanent afterDraw jaceRealitySculptor opp) ragingGoblin opp opp
  let g := addPermanent g ragingGoblin me me
  let g := resolved (castFra g fulminousForte [.chooseMode 0])
  (namedPermanent g "Jace, Reality Sculptor").status.loyaltyCounters == 4 &&
    (g.permanentsOf opp).all (·.name != "Raging Goblin") && onBattlefield g "Raging Goblin"
#guard
  let g := resolved (castFra withGiant fulminousForte [.chooseMode 1, tgt withGiant "Hill Giant"])
  !onBattlefield g "Hill Giant"

/- Wrath of the Bloodmane costs {1} less with a legendary creature. -/
#guard
  let g := addToHand withGiant wrathOfTheBloodmane me
  let card := handCardNamed g me "Wrath of the Bloodmane"
  let plain := g.playManaCost card card.printed
  let g := addPermanent g yurikoHopeFromTheShadows me me
  let card := handCardNamed g me "Wrath of the Bloodmane"
  (g.playManaCost card card.printed).manaValue + 1 == plain.manaValue
#guard
  let g := resolved (castFra withGiant wrathOfTheBloodmane [tgt withGiant "Hill Giant"])
  !onBattlefield g "Hill Giant"

/- Molten Tide (Pyre Rhymer): until end of turn, a Mountain tapped for mana
adds an additional {R}. -/
#guard pyreRhymer.prepareFace.any (·.spellEffect == some Effect.moltenTide)
#guard
  let g := addPermanent afterDraw mountain me me
  let g := g.applyEffect me Effect.moltenTide #[]
  let g := mustApply g me (.tapForMana (namedPermanent g "Mountain").id (.colored .red))
  (g.player me).manaPool.get (.colored .red) == 2

/-! ## Green -/

#guard carnivorousCultivator.prepareFace.any (·.spellEffect == some Effect.enroot)
#guard
  let g := applyIdle (afterDraw.applyEffect me Effect.enroot #[])
  (g.player me).graveyard.any (fun id => (g.object! id).printed.isLand)

/- Flourishing Grapple: a red or white creature or planeswalker an opponent
controls loses all abilities; your creature deals damage equal to its power
to it. -/
#guard
  let g := addPermanent withGiant crawWurm me me
  let g := resolved (castFra g flourishingGrapple [tgt g "Hill Giant", tgt g "Craw Wurm"])
  !onBattlefield g "Hill Giant" && (namedPermanent g "Craw Wurm").status.damage == 0
#guard
  let g := addPermanent withBears crawWurm me me
  castRejected g flourishingGrapple [tgt g "Grizzly Bears"]

#guard
  let g := addToGraveyard afterDraw hillGiant me
  let g := resolved (castFra g restoreWithEmpathy [gyTarget g me "Hill Giant"])
  inHand g me "Hill Giant" && life g me == 24

#guard
  let g := addToLibraryTop afterDraw grizzlyBears me
  let g := passBoth (castFra g somethingWorthSaving)
  match g.pending with
  | .resolutionChoice _ (.chooseObjects { candidates := ids, policy := .range 0 1 true _, action := .toHand, .. }) =>
    let bears := ids.find? (fun id => (g.object! id).name == "Grizzly Bears")
    let g := mustApply g me (.choosePermanents #[bears.get!])
    inHand g me "Grizzly Bears" && life g me == 21
  | _ => false

#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := setTapped g (namedPermanent g "Grizzly Bears").id true
  let g := resolved (castFra g tethermagesAdvantage [tgt g "Grizzly Bears"])
  let o := namedPermanent g "Grizzly Bears"
  g.power o == 4 && g.toughness o == 4 && !o.status.tapped && KeywordAbility.hasReach (g.currentKeywords o)

/-! ## Multicolor -/

#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := resolved (castFra g chargeTheSanctum [.chooseMode 0])
  g.power (namedPermanent g "Grizzly Bears") == 4
#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := resolved (castFra g chargeTheSanctum [.chooseMode 1, tgt g "Grizzly Bears"])
  let o := namedPermanent g "Grizzly Bears"
  g.power o == 5 && o.status.plusOnePlusOne == 1 && g.hasFirstStrike o

/- Clash of Elements: the owner puts the permanent on top of their library
and is dealt 2 damage, or puts it on the bottom. -/
#guard
  let g := passBoth (castFra withGiant clashOfElements [tgt withGiant "Hill Giant"])
  let g := mustApply g opp .chooseTop
  life g opp == 18 &&
    ((g.player opp).library.back?.map (fun id => (g.object! id).name)) == some "Hill Giant"
#guard
  let g := passBoth (castFra withGiant clashOfElements [tgt withGiant "Hill Giant"])
  let g := mustApply g opp .chooseBottom
  life g opp == 20 &&
    ((g.player opp).library[0]?.map (fun id => (g.object! id).name)) == some "Hill Giant"

/- Entrust the Spark: sacrifice a planeswalker to search for one. -/
#guard
  let g := addToLibraryTop (afterDraw.empowerJace me 1) jaceRealitySculptor me
  let g := passBoth (castFra g entrustTheSpark)
  let g := mustApply g me (.choosePermanents #[(jaceTokenOf g).id])
  let g := applyIdle g
  onBattlefield g "Jace, Reality Sculptor" && (g.jacePlaneswalkerTokens me).isEmpty

/- Fatehold Charm: draw and empower Jace 2 (only that mode empowers), bounce a
spell or creature, or creatures you control get +1/+2. -/
#guard fateholdCharm.modes.size == 3 &&
  fateholdCharm.modes[1]!.body != Instruction.empowerJace 2
#guard
  let g := resolved (castFra afterDraw fateholdCharm [.chooseMode 0])
  (jaceTokenOf g).status.loyaltyCounters == 2 && handSize g me == handSize afterDraw me + 1
#guard
  let g := shockOnStack afterDraw
  let g := resolved (castFra g fateholdCharm [.chooseMode 1, .target (stackSpell g "Shock")])
  inHand g me "Shock" && life g opp == 20
#guard
  let g := resolved (castFra withBears fateholdCharm [.chooseMode 1, tgt withBears "Grizzly Bears"])
  inHand g opp "Grizzly Bears"

/- Konstrari Charm: 6 damage to a creature with flying, two counters and
trample, or add {C}{C}{C}. -/
#guard
  let g := addPermanent afterDraw sphinxOfFalseConclusions opp opp
  let g := resolved (castFra g konstrariCharm [.chooseMode 0, tgt g "Sphinx of False Conclusions"])
  inGraveyard g opp "Sphinx of False Conclusions"
#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := resolved (castFra g konstrariCharm [.chooseMode 1, tgt g "Grizzly Bears"])
  counters g "Grizzly Bears" == 2 && g.hasTrample (namedPermanent g "Grizzly Bears")
#guard
  let g := passBoth (castFra afterDraw konstrariCharm [.chooseMode 2])
  (g.player me).manaPool.get .colorless == 3

/- Recursive Recruitment: two Cadets; cast from a graveyard, each gets a
counter for every three cards in your graveyard. -/
#guard
  let g := resolved (castFra afterDraw recursiveRecruitment)
  creaturesNamed g "Cadet" == 2 && g.battlefield.all (·.status.plusOnePlusOne == 0)
#guard
  let g := (List.range 6).foldl (fun g _ => addToGraveyard g grizzlyBears me) afterDraw
  let g := everyColor (addToGraveyard g recursiveRecruitment me) me 8
  let g := mustApply g me (.cast (graveyardCard g me "Recursive Recruitment").id)
  let g := resolved (mustApply g me .pay)
  (g.battlefield.filter (fun o => o.name == "Cadet" && o.status.plusOnePlusOne == 2)).size == 2

#guard
  let g := resolved (castFra afterDraw stingerquillCharm [.chooseMode 0, .target (.player opp)])
  life g opp == 17
#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := resolved (castFra g stingerquillCharm [.chooseMode 1, tgt g "Grizzly Bears"])
  g.hasFirstStrike (namedPermanent g "Grizzly Bears") &&
    g.hasDeathtouch (namedPermanent g "Grizzly Bears")
#guard
  let g := resolved (castFra afterDraw stingerquillCharm [.chooseMode 2])
  g.hasHaste (namedPermanent g "Cadet")

#guard
  let g := addToHand (addToHand afterDraw grizzlyBears opp) mountain opp
  let g := passBoth (castFra g stingingVitriol [.target (.player opp)])
  let g := mustApply g me (.choosePermanents #[(handCardNamed g opp "Grizzly Bears").id])
  life g opp == 18 && inGraveyard g opp "Grizzly Bears" && inHand g opp "Mountain"

#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := resolved (castFra g tamsResistance [tgt g "Grizzly Bears"])
  counters g "Grizzly Bears" == 1 && g.hasVigilance (namedPermanent g "Grizzly Bears") &&
    (jaceTokenOf g).status.loyaltyCounters == 4

#guard
  let g := castFra afterDraw hexhavenBattalion
  let g := castFra g theorixCharm [.chooseMode 0, .target (stackSpell g "Hexhaven Battalion")]
  let g := passBoth g
  match g.pending with
  | .resolutionChoice p (.chooseBool _ (some cost) _ _ (.interp true (some _)) _ _) =>
    cost.soleGenericMana? == some 2 && inGraveyard (resolved (mustApply g p .decline)) me "Hexhaven Battalion"
  | _ => false
#guard
  let g := resolved (castFra withBears theorixCharm [.chooseMode 1, tgt withBears "Grizzly Bears"])
  !onBattlefield g "Grizzly Bears"
#guard
  let g := resolved (castFra afterDraw theorixCharm [.chooseMode 2])
  (g.player me).graveyard.size == 4 && handSize g me == handSize afterDraw me + 1

/- Twinned Vision draws one from hand, two with flashback (which also
requires discarding a card). -/
#guard twinnedVision.flashbackDiscard
#guard
  let g := resolved (castFra afterDraw twinnedVision)
  handSize g me == handSize afterDraw me + 1
#guard
  let g := everyColor (addToGraveyard afterDraw twinnedVision me) me
  let before := handSize g me
  let g := mustApply g me (.cast (graveyardCard g me "Twinned Vision").id)
  let g := mustApply g me .pay
  match g.pending with
  | .resolutionChoice _ (.payProposalCost _ .discardCard) =>
    let g := mustApply g me (.discard (firstHandCard g me).id)
    let g := resolved g
    handSize g me == before - 1 + 2 && inExile g "Twinned Vision"
  | _ => false

#guard
  let g := addPermanent withBears grizzlyBears me me
  let theirs := (g.permanentsOf opp).find? (·.name == "Grizzly Bears") |>.get!
  let mine := (g.permanentsOf me).find? (·.name == "Grizzly Bears") |>.get!
  let g := resolved (castFra g twistedFates [.target (.permanent theirs.id), .target (.player me)])
  (g.findObject? theirs.id).isNone && (g.object! mine.id).status.plusOnePlusOne == 1

#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := resolved (castFra g vigorbloomCharm [.chooseMode 0, tgt g "Grizzly Bears"])
  g.hasHexproof (namedPermanent g "Grizzly Bears") &&
    g.hasIndestructible (namedPermanent g "Grizzly Bears")
#guard
  let g := resolved (castFra afterDraw vigorbloomCharm [.chooseMode 1])
  life g me == 23 && handSize g me == handSize afterDraw me + 1
#guard
  let g := addPermanent withBears hillGiant me me
  let g := resolved (castFra g vigorbloomCharm [.chooseMode 2, tgt g "Hill Giant", tgt g "Grizzly Bears"])
  counters g "Hill Giant" == 1 && !onBattlefield g "Grizzly Bears"

/- Vindictive Triumph: a permanent with mana value 3 or less comes back tapped
under your control and is exiled at the next end step. -/
#guard
  let g := resolved (castFra withBears vindictiveTriumph [tgt withBears "Grizzly Bears"])
  let o := namedPermanent g "Grizzly Bears"
  g.controlledBy o me && o.status.tapped &&
    let g := passBoth (skipTo g .end 80)
    inExile g "Grizzly Bears"
#guard
  let g := resolved (castFra withGiant vindictiveTriumph [tgt withGiant "Hill Giant"])
  inExile g "Hill Giant"

end Mtg.Engine.FraCardTests.Part1

-- Merged from FraCardTests2.lean
/-
# Reality Fracture cards: triggered abilities

Game-state checks for every Reality Fracture triggered ability the parser
now models, including modal “choose one” triggers, reflexive triggers, and
triggers from a graveyard.
-/

namespace Mtg.Engine.FraCardTests2.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

/- Every FRA triggered ability is modeled. -/
#guard [fateshaperAspirant, flickeringHound, guidingHydra, repurposedEnforcer,
    diviningDuelist, infiniteCoursework, planForAllOutcomes, seasonedCryomancer,
    sphinxOfFalseConclusions, apexWitchstalker, darkMatterManipulator, darklightPhoenix,
    rampartHunter, screechingSoulbreaker, chandrasEmberling, commandTheStage,
    craterclawColossus, curseMarredDemon, heartstringPuller, masterOfBarbs,
    stingcasterMage, tetherTechnician, carnivorousCultivator, greenhousePropagator,
    hexhavenInvigorator, inspiredTethermage, simulacrumShaper, vinelasherAdept,
    bloombrute, craftworkCrusher, denziloreFatehold, frostbitePyromental,
    mindMeanderer, primalWitchstalker, solariumSentry, uldarosTheorix,
    archiveArbiter, theEchoverseFulcrum, eyeOfJace, danithaSwordOfHope,
    saheeliConsulOfOversight, hapatraTheDesertFrost, lyraTolarianArchangel,
    yurikoHopeFromTheShadows, lilianaTheRepentant, mabelBitterRecluse,
    massacreGirlMostWanted, tinybonesPocketNuisance, wayOfTheNecromancer,
    winterTormentedLoner, arniRenownedChampion, jiangYangguAlone, kothTheGeomancer,
    tetsukoUmezawaPursuer, edgarMoonlitSovereign, garrukCurseBreaker,
    jiangYangguNeverAlone, piaAetherAscetic, wayOfTheParadox, yoshimaruScrappyStray,
    edgarAncientBloodlord, hapatraTheDesertFang, karnGildedGuardian, mabelValleyHero,
    saheeliJewelOfAvishkar].all (fun c =>
  c.modellingError?.isNone && !c.triggeredAbilities.isEmpty)

/-! ## Cast triggers -/

/- Emrakul: when you cast it, untap all lands you control. -/
#guard
  let g := tapped (addPermanent afterDraw forest me me) "Forest"
  let g := castFra g emrakulTheExigentDoom
  let g := resolveTop g
  !(namedPermanent g "Forest").status.tapped

/- Chandra's Emberling gets a counter for each noncreature spell. -/
#guard
  let g := addPermanent afterDraw chandrasEmberling me me
  let g := resolved (castFra g shock [.target (.player opp)])
  counters g "Chandra's Emberling" == 1

/- Danitha, Sword of Hope draws once each turn for a spell that targets your
creature. -/
#guard
  let g := addPermanent (addPermanent afterDraw danithaSwordOfHope me me) grizzlyBears me me
  let before := handSize g me
  let g := resolved (castFra g giantGrowth [tgt g "Grizzly Bears"])
  let g := resolved (castFra g giantGrowth [tgt g "Grizzly Bears"])
  handSize g me == before + 1

/- Saheeli, Jewel of Avishkar makes a Thopter for each noncreature spell. -/
#guard
  let g := addPermanent afterDraw saheeliJewelOfAvishkar me me
  let g := resolved (castFra g shock [.target (.player opp)])
  creaturesNamed g "Thopter" == 1

/- Traxos untaps when you cast an artifact or creature spell. -/
#guard
  let g := tapped (addPermanent afterDraw traxosScourgeEternal me me) "Traxos, Scourge Eternal"
  let g := resolved (castFra g grizzlyBears)
  !(namedPermanent g "Traxos, Scourge Eternal").status.tapped

/- Solarium Sentry: an opponent's spell with mana value 2 or less gains you 2. -/
#guard
  let g := addPermanent afterDraw solariumSentry me me
  let g := mustApply g me .pass
  let g := resolved (castFra g shock [.target (.player me)] opp)
  g.loggedLifeGained me == 2 && life g me == 20

/- Flickering Hound blinks another creature you control when you cast a
creature spell; it returns untapped with no counters. -/
#guard
  let g := addPermanent (addPermanent afterDraw flickeringHound me me) hillGiant me me
  let g := plusOnes (tapped g "Hill Giant") "Hill Giant" 2
  let g := castFra g grizzlyBears
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Hill Giant")
    | _ => g
  let g := resolved g
  let giant := namedPermanent g "Hill Giant"
  !giant.status.tapped && giant.status.plusOnePlusOne == 0

/- Codie copies a prepared spell when you cast it. -/
#guard
  let g := addPermanent withBears codieRavenousCodex me me
  let g := enterPermanent g divinerOfVictory me
  let copy := (exiledCopies g "Unwind History")[0]!
  let g := everyColor g me
  let g := mustApply g me (.cast copy.id)
  let g := mustApply g me (tgt g "Grizzly Bears")
  let g := mustApply g me .pay
  let g := stackTriggers g
  let g := resolveTop g
  logContains g "A copy of Unwind History is created"

/-! ## Enters triggers -/

/- Fateshaper Aspirant: modes are chosen as the trigger goes on the stack. -/
#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := stackTriggers (enterPermanent g fateshaperAspirant me)
  match pendingFra g with
  | some (.chooseOption (.mode (.stackTrigger _ 1 1 ..) ..)) =>
    let g := mustApply g me (.chooseMode 1)
    let g := match g.pending with
      | .chooseTargets _ => mustApply g me (tgt g "Grizzly Bears")
      | _ => g
    let g := resolved g
    counters g "Grizzly Bears" == 1 && g.hasVigilance (namedPermanent g "Grizzly Bears") &&
      g.hasIndestructible (namedPermanent g "Grizzly Bears")
  | _ => false
#guard
  let g := addToGraveyard afterDraw yurikoHopeFromTheShadows me
  let g := stackTriggers (enterPermanent g fateshaperAspirant me)
  let g := mustApply g me (.chooseMode 0)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (gyTarget g me "Yuriko, Hope from the Shadows")
    | _ => g
  inHand (resolved g) me "Yuriko, Hope from the Shadows"

/- Divining Duelist taps a creature. -/
#guard
  let g := stackTriggers (enterPermanent withBears diviningDuelist me)
  let g := mustApply g me (.chooseMode 0)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Grizzly Bears")
    | _ => g
  (namedPermanent (resolved g) "Grizzly Bears").status.tapped

/- Archive Arbiter: gain 4 life. -/
#guard
  let g := stackTriggers (enterPermanent afterDraw archiveArbiter me)
  life (resolved (mustApply g me (.chooseMode 1))) me == 24

/- Yuriko, Hope from the Shadows: target creature gets minus X power, X =
cards in your graveyard. -/
#guard
  let g := (List.range 2).foldl (fun g _ => addToGraveyard g forest me) withGiant
  let g := stackTriggers (enterPermanent g yurikoHopeFromTheShadows me)
  let g := mustApply g me (.chooseMode 0)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Hill Giant")
    | _ => g
  (resolved g).power (namedPermanent (resolved g) "Hill Giant") == 1

/- Craftwork Crusher chooses two modes (ruling 803: the damage mode's target
being illegal stops the whole ability). -/
#guard
  let g := withGiant
  let before := handSize g me
  let g := stackTriggers (enterPermanent g craftworkCrusher me)
  let g := mustApply g me (.chooseMode 0)
  let g := mustApply g me (.chooseMode 2)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Hill Giant")
    | _ => g
  let g := resolved g
  !onBattlefield g "Hill Giant" && handSize g me == before + 1
#guard
  let g := stackTriggers (enterPermanent withGiant craftworkCrusher me)
  let g := mustApply g me (.chooseMode 0)
  let g := mustApply g me (.chooseMode 2)
  let g := mustApply g me (tgt g "Hill Giant")
  let before := handSize g me
  let g := g.destroyPermanent (namedPermanent g "Hill Giant")
  let g := resolved g
  handSize g me == before

/- Infinite Coursework taps the enchanted creature and unprepares it. -/
#guard
  let g := enterPermanent afterDraw divinerOfVictory me
  let host := namedPermanent g "Diviner of Victory"
  let (g, aura) := g.allocObject infiniteCoursework me (.outside me) none
  let (g, newId) := g.move aura.id .battlefield (some me) (attachedTo := some host.id)
  let g := settle (g.afterPermanentEnters (g.object! newId))
  let o := namedPermanent g "Diviner of Victory"
  o.status.tapped && !o.status.prepared

/- Plan for All Outcomes: the owner chooses top or bottom. -/
#guard
  let g := stackTriggers (enterPermanent withBears planForAllOutcomes me)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Grizzly Bears")
    | _ => g
  let g := resolveTop g
  let g := mustApply g opp .chooseTop
  libraryTopName g opp == "Grizzly Bears"

/- Seasoned Cryomancer: draw two, discard two; one nonland discarded lets it
stun one creature. -/
#guard
  let g := addToHand (addToHand withGiant grizzlyBears me) forest me
  let g := resolveTop (stackTriggers (enterPermanent g seasonedCryomancer me))
  let bears := handCardNamed g me "Grizzly Bears"
  let forestCard := handCardNamed g me "Forest"
  let g := mustApply g me (.choosePermanents #[bears.id, forestCard.id])
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (.targets #[perm g "Hill Giant"])
    | _ => g
  let g := resolved g
  let giant := namedPermanent g "Hill Giant"
  giant.status.tapped && giant.status.stun == 1

/- Apex Witchstalker gains 2 when it enters and when it dies. -/
#guard
  let g := settle (enterPermanent afterDraw apexWitchstalker me)
  let g := settle (g.destroyPermanent (namedPermanent g "Apex Witchstalker"))
  life g me == 24

/- Dark Matter Manipulator mills three. -/
#guard (settle (enterPermanent afterDraw darkMatterManipulator me) |>.player me).graveyard.size == 3

/- Lich's Relic: pay {2}; when you do, destroy up to one target creature or
planeswalker each opponent controls. -/
#guard
  let g := stackTriggers (enterPermanent withBears lichsRelic me)
  let g := resolveTop g
  let g := withMana g me .black 2
  let g := mustApply g me .accept
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Grizzly Bears")
    | _ => g
  !onBattlefield (resolved g) "Grizzly Bears"

#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := stackTriggers (enterPermanent g rampartHunter me)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Grizzly Bears")
    | _ => g
  let g := resolved g
  g.power (namedPermanent g "Grizzly Bears") == 4 && g.hasDeathtouch (namedPermanent g "Grizzly Bears")

/- Ajani's Anguish deals X damage, X as cast. -/
#guard
  let g := castFra afterDraw ajanisAnguish [.chooseX 3]
  let g := resolveTop g
  let g := stackTriggers g
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (.target (.player opp))
    | _ => g
  life (resolved g) opp == 17

/- Craterclaw Colossus: creatures gain trample and +X/+0 for artifacts. -/
#guard
  let g := addPermanent (addPermanent afterDraw codieRavenousCodex me me) grizzlyBears me me
  let g := settle (enterPermanent g craterclawColossus me)
  g.power (namedPermanent g "Grizzly Bears") == 4 &&
    g.hasTrample (namedPermanent g "Grizzly Bears")

/- Curse-Marred Demon: tutor, then discard at random. -/
#guard
  let g := settle (enterPermanent afterDraw curseMarredDemon me)
  handSize g me == handSize afterDraw me && (g.player me).graveyard.size == 1

#guard creaturesNamed (settle (enterPermanent afterDraw heartstringPuller me)) "Cadet" == 1
#guard (settle (enterPermanent afterDraw hungeringPuppetbeast me)).battlefield.any (·.name == "Heartwood")

/- Stingcaster Mage gives an instant in your graveyard flashback this turn. -/
#guard
  let g := addToGraveyard afterDraw shock me
  let g := settle (enterPermanent g stingcasterMage me)
  let g := everyColor g me
  let g := mustApply g me (.cast (graveyardCard g me "Shock").id)
  let g := mustApply g me (.target (.player opp))
  let g := resolved (mustApply g me .pay)
  life g opp == 18 && inExile g "Shock"

/- Tether Technician: discard a card; when you do, 2 damage to any target. -/
#guard
  let g := addToHand afterDraw forest me
  let g := resolveTop (stackTriggers (enterPermanent g tetherTechnician me))
  let g := mustApply g me (.choosePermanents #[(handCardNamed g me "Forest").id])
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (.target (.player opp))
    | _ => g
  life (resolved g) opp == 18

/- Simulacrum Shaper may search for a basic land tapped. -/
#guard
  let g := resolveTop (stackTriggers (enterPermanent afterDraw simulacrumShaper me))
  let lands := (afterDraw.permanentsOf me).size
  let g := mustApply g me .accept
  let g := applyIdle g
  (g.permanentsOf me).size == lands + 2

#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := stackTriggers (enterPermanent g vinelasherAdept me)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Grizzly Bears")
    | _ => g
  counters (resolved g) "Grizzly Bears" == 3

/- Aerid Konstrari makes a Heartwood when it enters and when it dies. -/
#guard
  let g := settle (enterPermanent afterDraw aeridKonstrari me)
  let g := settle (g.destroyPermanent (namedPermanent g "Aerid Konstrari"))
  (g.battlefield.filter (·.name == "Heartwood")).size == 2

/- Mind Meanderer fights up to one creature an opponent controls. -/
#guard
  let g := stackTriggers (enterPermanent withBears mindMeanderer me)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Grizzly Bears")
    | _ => g
  !onBattlefield (resolved g) "Grizzly Bears"

/- Null Summoner exiles a nonland card from the opponent's hand if you cast
it; with seven or more cards in your graveyard you may cast that card with
mana of any type. -/
#guard
  let g := addToHand afterDraw hillGiant opp
  let g := castFra g nullSummoner
  let g := resolveTop g
  let g := stackTriggers g
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (.target (.player opp))
    | _ => g
  let g := resolveTop g
  let g := mustApply g me (.choosePermanents #[(handCardNamed g opp "Hill Giant").id])
  let exiled := (g.objects.find? (fun o => o.zone == .exile && o.name == "Hill Giant")).get!
  let g := (List.range 7).foldl (fun g _ => addToGraveyard g forest me) g
  g.mayPlay me exiled && !g.mayPlay opp exiled
#guard
  let g := settle (enterPermanent (addToHand afterDraw hillGiant opp) nullSummoner me)
  inHand g opp "Hill Giant"

/- Primal Witchstalker: mill four; when you do, return a land card tapped. -/
#guard
  let g := addToLibraryTop afterDraw forest me
  let lands := ((g.permanentsOf me).filter (·.printed.isLand)).size
  let g := settle (enterPermanent g primalWitchstalker me)
  ((g.permanentsOf me).filter (fun o => o.printed.isLand && o.status.tapped)).size == lands + 1

/- Proctor of Potential surveils when it or another creature enters. -/
#guard
  let g := stackTriggers (enterPermanent afterDraw proctorOfPotential me)
  let g := resolveTop g
  g.pending == .surveil me 1

/- Solitary Cell exiles a nonland permanent until it leaves. -/
#guard
  let g := stackTriggers (enterPermanent withBears solitaryCell me)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Grizzly Bears")
    | _ => g
  let g := resolved g
  inExile g "Grizzly Bears" &&
    let g := g.destroyPermanent (namedPermanent g "Solitary Cell")
    onBattlefield g "Grizzly Bears"

/- Tenured Tethermage: sacrifice a land for two tapped Heartwoods. -/
#guard
  let g := addPermanent afterDraw forest me me
  let g := resolveTop (stackTriggers (enterPermanent g tenuredTethermage me))
  let g := mustApply g me (.choosePermanents #[(namedPermanent g "Forest").id])
  (g.battlefield.filter (fun o => o.name == "Heartwood" && o.status.tapped)).size == 2

/- Uldaros Theorix: exile up to one card of each type from your graveyard,
copy them, and cast copies with total mana value 6 or less free. Ruling 806:
X is 0. -/
#guard
  let g := addToGraveyard (addToGraveyard afterDraw shock me) grizzlyBears me
  let g := castFra g uldarosTheorix
  let g := resolveTop g
  let g := stackTriggers g
  let shockCard := graveyardCard g me "Shock"
  let bearsCard := graveyardCard g me "Grizzly Bears"
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (.targets #[.card bearsCard.id, .card shockCard.id])
    | _ => g
  let g := resolveTop g
  match pendingFra g with
  | some (.castDuringResolution { eligible := ids, cleanup := .multiFreeCopies 6 _, .. }) =>
    let shockCopy := (ids.find? (fun id => (g.object! id).name == "Shock")).get!
    let g := mustApply g me (.cast shockCopy)
    let g := mustApply g me (.target (.player opp))
    let g := resolved g
    life g opp == 18 && inExile g "Shock" && inExile g "Grizzly Bears"
  | _ => false

/- Warrior's Blades deals 3 and gains 3. -/
#guard
  let g := stackTriggers (enterPermanent afterDraw warriorsBlades me)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (.target (.player opp))
    | _ => g
  let g := resolved g
  life g opp == 17 && life g me == 23

#guard
  let before := handSize afterDraw me
  let g := settle (enterPermanent afterDraw theEchoverseFulcrum me)
  handSize g me == before && (g.player me).graveyard.size == 1

/- Hapatra, the Desert Frost taps and stuns a creature each opponent controls. -/
#guard
  let g := stackTriggers (enterPermanent withGiant hapatraTheDesertFrost me)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Hill Giant")
    | _ => g
  let giant := namedPermanent (resolved g) "Hill Giant"
  giant.status.tapped && giant.status.stun == 1

/- Mabel, Bitter Recluse removes up to three counters. -/
#guard
  let g := plusOnes withGiant "Hill Giant" 4
  let g := stackTriggers (enterPermanent g mabelBitterRecluse me)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Hill Giant")
    | _ => g
  let g := resolveTop g
  let g := mustApply (mustApply (mustApply g me (.chooseMode 0)) me (.chooseMode 0)) me (.chooseMode 0)
  counters g "Hill Giant" == 1

/- Winter: sacrifice a creature; reflexive trigger makes each opponent sacrifice one. -/
#guard
  let g := addPermanent withBears grizzlyBears me me
  let g := resolveTop (stackTriggers (enterPermanent g winterTormentedLoner me))
  let g := mustApply g me (.choosePermanents #[(mine g "Grizzly Bears").id])
  let g := resolveTop g
  let g := match g.pending with
    | .resolutionChoice q (.chooseObjects { acceptSacrificeAlias := true, .. }) =>
      mustApply g q (.sacrifice (theirs g "Grizzly Bears").id)
    | _ => g
  !(g.permanentsOf opp).any (·.name == "Grizzly Bears")

#guard creaturesNamed (settle (enterPermanent afterDraw kioraOfFireAndAshes me)) "Dragon" == 1
#guard creaturesNamed (settle (enterPermanent afterDraw piaDeterminedRebuilder me)) "Thopter" == 1
#guard creaturesNamed (settle (enterPermanent afterDraw jiangYangguNeverAlone me)) "Mowu" == 1

/- Fblthp, Knows the Way finds up to X basic lands with different names. -/
#guard
  let g := addToLibraryTop (addToLibraryTop (addToLibraryTop afterDraw forest me) forest me) island me
  let g := castFra g fblthpKnowsTheWay [.chooseX 2]
  let before := handSize g me
  let g := resolved g
  handSize g me == before + 2

/- Pia, Aether Ascetic: discard a card to find an enchantment. -/
#guard
  let g := addToLibraryTop (addToHand afterDraw forest me) solitaryCell me
  let g := addToLibraryTop g ajanisAnguish me
  let g := resolveTop (stackTriggers (enterPermanent g piaAetherAscetic me))
  let g := mustApply g me (.choosePermanents #[(handCardNamed g me "Forest").id])
  let g := applyIdle g
  inHand g me "Ajani's Anguish"

/- Yoshimaru, Scrappy Stray: another creature you control fights. -/
#guard
  let g := addPermanent withBears hillGiant me me
  let g := stackTriggers (enterPermanent g yoshimaruScrappyStray me)
  let g := match g.pending with
    | .chooseTargets _ =>
      let g := mustApply g me (tgt g "Hill Giant")
      mustApply g me (tgt g "Grizzly Bears")
    | _ => g
  !onBattlefield (resolved g) "Grizzly Bears"

/- Hapatra, the Desert Fang: minus-one counters equal to the greatest mana
value in your graveyard; they annihilate with +1/+1 counters (ruling 885). -/
#guard
  let g := plusOnes (addToGraveyard withGiant shock me) "Hill Giant" 1
  let g := addToGraveyard g grizzlyBears me
  let g := stackTriggers (enterPermanent g hapatraTheDesertFang me)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Hill Giant")
    | _ => g
  let giant := namedPermanent (resolved g) "Hill Giant"
  giant.status.plusOnePlusOne == 0 && giant.status.minusOneMinusOne == 1

/- Graft Surgeon counts minus-one counters too (rulings 759 / 760). -/
#guard
  let g := addPermanent withBears graftSurgeon me me
  let g := g.recordPutCounters (namedPermanent g "Graft Surgeon").id .minusOneMinusOne 2
  let g := addPermanent g hillGiant me me
  let g := setMarkedDamage g (namedPermanent g "Graft Surgeon").id 5
  let g := stackTriggers g.checkSBA
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Hill Giant")
    | _ => g
  (namedPermanent (resolved g) "Hill Giant").status.minusOneMinusOne == 2

/- Karn, Gilded Guardian draws for each color among other artifacts. -/
#guard
  let g := addPermanent afterDraw codieRavenousCodex me me
  let before := handSize g me
  handSize (settle (enterPermanent g karnGildedGuardian me)) me == before

/-! ## Other creatures entering -/

#guard
  let g := addPermanent afterDraw greenhousePropagator me me
  life (settle (enterPermanent g grizzlyBears me)) me == 21
#guard
  let g := addPermanent afterDraw lilianaTheFaultless me me
  life (settle (enterPermanent g grizzlyBears me)) me == 21
#guard
  let g := addPermanent afterDraw lilianaTheRepentant me me
  ((settle (enterPermanent g grizzlyBears me)).player me).graveyard.size == 2
#guard
  let g := tapped (addPermanent afterDraw arniHumbleScribe me me) "Arni, Humble Scribe"
  !(namedPermanent (settle (enterPermanent g grizzlyBears me)) "Arni, Humble Scribe").status.tapped
#guard
  let g := addPermanent afterDraw arniRenownedChampion me me
  let g := settle (enterPermanent g hillGiant me)
  g.power (namedPermanent g "Arni, Renowned Champion") ==
    (arniRenownedChampion.powerValue.getD 0) + 3
#guard
  let g := addPermanent afterDraw garrukCurseBreaker me me
  let before := handSize g me
  handSize (settle (enterPermanent g crawWurm me)) me == before + 1 &&
    handSize (settle (enterPermanent g grizzlyBears me)) me == before
#guard
  let g := addPermanent afterDraw mabelValleyHero me me
  let g := stackTriggers (enterPermanent g grizzlyBears me)
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Grizzly Bears")
    | _ => g
  counters (resolved g) "Grizzly Bears" == 1
/- Gideon the Oathless: an opponent's creature entering deals 1 to them. -/
#guard
  let g := addPermanent afterDraw gideonTheOathless me me
  life (settle (enterPermanent g grizzlyBears opp)) opp == 19

/-! ## Dies triggers -/

/- Sphinx of False Conclusions: a nontoken one dying makes a token copy. -/
#guard
  let g := addPermanent afterDraw sphinxOfFalseConclusions me me
  let g := settle (g.destroyPermanent (namedPermanent g "Sphinx of False Conclusions"))
  g.battlefield.any (fun o => o.name == "Sphinx of False Conclusions" && o.printed.isToken)

/- Ferocity of the Hunt returns the enchanted creature tapped. -/
#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let host := namedPermanent g "Grizzly Bears"
  let (g, _) := g.allocObject ferocityOfTheHunt me .battlefield (some me) (attachedTo := some host.id)
  let g := settle (g.destroyPermanent (namedPermanent g "Grizzly Bears"))
  (namedPermanent g "Grizzly Bears").status.tapped

/- Massacre Girl, Edgar, and Way of the Necromancer see creatures die. -/
#guard
  let g := addPermanent (addPermanent afterDraw massacreGirlMostWanted me me) grizzlyBears me me
  let g := settle (g.destroyPermanent (namedPermanent g "Grizzly Bears"))
  life g opp == 19 && life g me == 21
#guard
  let g := addPermanent (addPermanent afterDraw edgarAncientBloodlord me me) grizzlyBears me me
  life (settle (g.destroyPermanent (namedPermanent g "Grizzly Bears"))) me == 21
#guard
  let g := addPermanent (afterDraw.empowerJace me 1) wayOfTheNecromancer me me
  let g := addPermanent g grizzlyBears me me
  let g := settle (g.destroyPermanent (namedPermanent g "Grizzly Bears"))
  (jaceTokenOf g).status.loyaltyCounters == 2

/- Massacre Girl gets a counter when an opponent is dealt noncombat damage;
Master of Barbs pumps your team. -/
#guard
  let g := addPermanent afterDraw massacreGirlMostWanted me me
  let src := namedPermanent g "Massacre Girl, Most Wanted"
  counters (settle (g.dealDamageToPlayer opp 1 (source := some src))) "Massacre Girl, Most Wanted" == 1
#guard
  let g := addPermanent (addPermanent afterDraw masterOfBarbs me me) grizzlyBears me me
  let src := namedPermanent g "Master of Barbs"
  let g := settle (g.dealDamageToPlayer opp 1 (source := some src))
  g.power (namedPermanent g "Grizzly Bears") == 3

/-! ## Life, scry, discard, and loyalty triggers -/

#guard
  let g := addPermanent afterDraw bloombrute me me
  let before := handSize g me
  let g := settle ((settle (g.gainLife me 1)).gainLife me 1)
  handSize g me == before + 1
#guard
  let g := addPermanent afterDraw kwiaVigorbloom me me
  let g := settle ((settle (g.gainLife me 1)).gainLife me 1)
  (g.battlefield.filter (·.name == "Lotus")).size == 1
#guard
  let g := addPermanent (afterDraw.empowerJace me 1) wayOfTheMentor me me
  (jaceTokenOf (settle (g.gainLife me 1))).status.loyaltyCounters == 2
#guard
  let g := addPermanent (addPermanent afterDraw denziloreFatehold me me) grizzlyBears me me
  let g := settle (g.beginScry me 1)
  counters g "Grizzly Bears" == 1
#guard
  let g := addPermanent afterDraw saheeliConsulOfOversight me me
  let g := settle (settle (g.beginScry me 1) |>.beginScry me 1)
  creaturesNamed g "Thopter" == 1
#guard
  let g := addPermanent afterDraw inspiredTethermage me me
  counters (settle (g.empowerJace me 2)) "Inspired Tethermage" == 1
#guard
  let g := addPermanent afterDraw tinybonesPocketNuisance me me
  let g := addToHand g forest opp
  let g := g.discardFromHand opp (handCardNamed g opp "Forest").id
  life (settle g) opp == 19
#guard
  let g := addToHand afterDraw titanbonesToweringHeart me
  let g := g.discardFromHand me (handCardNamed g me "Titanbones, Towering Heart").id
  life (settle g) me == 23
/- Way of the Paradox and Gideon see loyalty abilities. -/
#guard
  let g := addPermanent (afterDraw.empowerJace me 2) wayOfTheParadox me me
  let g := mustApply g me (.activate (jaceTokenOf g).id 0)
  let g := resolved g
  life g me == 21 && g.additionalLandsThisTurn me == 1
#guard
  let g := addPermanent (afterDraw.empowerJace opp 2) gideonTheOathless me me
  let g := skipTo (skipTo g .upkeep 400) .precombatMain 400
  let g := mustApply g opp (.activate (jaceTokenOf g opp).id 0)
  life (settle g) opp == 19

/-! ## Combat triggers -/

#guard
  let g := addPermanent (addPermanent afterDraw repurposedEnforcer me me) grizzlyBears me me
  let g := attackThen g #["Repurposed Enforcer"]
  (jaceTokenOf g).status.loyaltyCounters == 2
#guard
  let g := addPermanent afterDraw screechingSoulbreaker me me
  let g := (attackThen g #["Screeching Soulbreaker"])
  life g me == 21
#guard
  let g := addPermanent (addPermanent afterDraw ingrisStingerquill me me) grizzlyBears me me
  let g := (attackThen g #["Grizzly Bears"])
  life g opp == 17
#guard
  let g := addPermanent (addPermanent afterDraw yurikoBladeOfTheMighty me me) grizzlyBears me me
  let g := (attackThen g #["Grizzly Bears"])
  life g opp == 16
#guard
  let g := addPermanent (addToGraveyard afterDraw forest me) carnivorousCultivator me me
  let g := (attackThen g #["Carnivorous Cultivator"])
  inHand g me "Forest"
#guard
  let g := addPermanent (addToGraveyard afterDraw forest opp) afterthoughtSentry me me
  let g := (attackThen g #["Afterthought Sentry"])
  inExile g "Forest"
/- Jiang Yanggu, Alone: a creature attacking a player alone loots and grows
(ruling 861). -/
#guard
  let g := addPermanent (addPermanent (addToHand afterDraw forest me) jiangYangguAlone me me) grizzlyBears me me
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g me (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  let g := resolveTop (stackTriggers g)
  let g := mustApply g me (.choosePermanents #[(handCardNamed g me "Forest").id])
  counters g "Grizzly Bears" == 1
/- Tetsuko Umezawa, Pursuer: a small blocker hurts its controller. -/
#guard
  let g := addPermanent (addPermanent afterDraw tetsukoUmezawaPursuer me me) ragingGoblin opp opp
  let g := attackThen g #["Tetsuko Umezawa, Pursuer"] #[("Raging Goblin", "Tetsuko Umezawa, Pursuer")]
  life g opp == 19
/- Hexhaven Invigorator: dealt damage, search for that many lands. -/
#guard
  let g := addPermanent afterDraw hexhavenInvigorator me me
  let lands := ((afterDraw.permanentsOf me).filter (·.printed.isLand)).size
  let inv := namedPermanent g "Hexhaven Invigorator"
  let g := resolveTop (stackTriggers (g.dealDamageToPermanent inv 2 (source := some (g.snapshot inv))))
  let g := mustApply g me .accept
  let g := applyIdle g
  ((g.permanentsOf me).filter (·.printed.isLand)).size == lands + 2

/-! ## Step triggers -/

#guard
  let g := plusOnes (addPermanent (addPermanent afterDraw guidingHydra me me) grizzlyBears me me)
    "Guiding Hydra" 2
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g me .accept
  counters g "Grizzly Bears" == 1 && counters g "Guiding Hydra" == 1
#guard
  let g := addToGraveyard afterDraw darklightPhoenix me
  let g := (g.record (GameEvent.moved g.turnNumber
      { id := some ⟨51⟩, controller := some me, owner := me, types := #[.creature] }
      .battlefield (.graveyard me) (cause := .stateBased .lethalDamage))).record
    (GameEvent.moved g.turnNumber
      { id := some ⟨52⟩, controller := some me, owner := me, types := #[.creature] }
      .battlefield (.graveyard me) (cause := .stateBased .lethalDamage))
  let g := settle (skipTo g .beginningOfCombat 80)
  onBattlefield g "Darklight Phoenix"
#guard
  let g := addToGraveyard afterDraw commandTheStage me
  let g := settle (g.dealDamageToPlayer opp 1 (source := some (graveyardCard g me "Command the Stage")))
  let g := settle (skipTo g .upkeep 200)
  inHand g me "Command the Stage"
#guard
  let g := addPermanent afterDraw frostbitePyromental me me
  !onBattlefield (settle (skipTo g .end 80)) "Frostbite Pyromental"
#guard
  let g := addPermanent afterDraw lyraTolarianArchangel me me
  let g := settle ((g.draw me 3) |> (skipTo · .end 80))
  creaturesNamed g "Angel" == 1
#guard
  let g := addPermanent afterDraw edgarMoonlitSovereign me me
  counters (settle (skipTo g .end 80)) "Edgar, Moonlit Sovereign" == 2
#guard
  let g := settle (enterPermanent afterDraw jiangYangguNeverAlone me)
  let g := tapped g "Mowu"
  !(namedPermanent (settle (skipTo g .end 80)) "Mowu").status.tapped
/-- The next upkeep of `me`'s turn. -/
def myNextUpkeep (g : Game) : Game :=
  skipTo (skipTo (skipTo g .upkeep 400) .draw 400) .upkeep 400

#guard
  let g := (List.range 7).foldl (fun g _ => addToGraveyard g forest me)
    (addPermanent afterDraw eyeOfJace me me)
  let g := settle (myNextUpkeep g)
  !onBattlefield g "Eye of Jace" && life g me == 22 && life g opp == 18
#guard
  let g := settle (myNextUpkeep (addPermanent afterDraw eyeOfJace me me))
  onBattlefield g "Eye of Jace"

/-! ## Koth, the Geomancer -/

#guard
  let g := addPermanent (addToHand afterDraw mountain me) kothTheGeomancer me me
  let g := mustApply g me (.playLand (handCardNamed g me "Mountain").id)
  let g := stackTriggers g
  let g := resolveTop g
  life g opp == 19 && (g.player me).manaPool.get (.colored .red) == 1

/- Kiora of Salt and Sand untaps an attacker that can't be blocked if you
activated a loyalty ability this turn. -/
#guard
  let g := addPermanent (afterDraw.empowerJace me 2) kioraOfSaltAndSand me me
  let g := addPermanent g grizzlyBears me me
  let g := resolved (mustApply g me (.activate (jaceTokenOf g).id 0))
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g me (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  let g := stackTriggers g
  let g := match g.pending with
    | .chooseTargets _ => mustApply g me (tgt g "Grizzly Bears")
    | _ => g
  let g := resolveTop g
  !(namedPermanent g "Grizzly Bears").status.tapped


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (774, "stays outside the game"),
  (775, "must come from your sideboard"),
  (803, "none of its other effects will happen"),
  (806, "you must choose 0 as the value for X"),
  (885, "removed in pairs"),
  (759, "-1/-1 counters on it when it dies"),
  (760, "-1/-1 counters are put on Graft Surgeon"),
  (861, "attacks a player alone")
] == none

end Mtg.Engine.FraCardTests2.Part2

/-! ## Consolidated from `FraCardTests3.lean` -/

/-!
# Reality Fracture cards: activated, loyalty, and static abilities

Game-state checks for every Reality Fracture activated ability, loyalty
ability, and static ability, including Emrakul's granted mana ability
(rulings 729 / 730) and Tomik's limit on creatures attacking a planeswalker
(ruling 834).
-/

namespace Mtg.Engine.FraCardTests3

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2

/-! ## Emrakul, the Exigent Doom (rulings 729 / 730) -/

/-- Emrakul exiled from hand by its ability, granting the Forest
“{T}: Add {C}{C}”. -/
def emrakulExiled : Game :=
  let g := addPermanent afterDraw forest me me
  let g := addToHand g emrakulTheExigentDoom me
  let card := handObj g me "Emrakul, the Exigent Doom"
  let o := namedPermanent g "Forest"
  resolved (activateId g card.id (abIdx g card "Exile this card") [.target (.permanent o.id)])

#guard inExile emrakulExiled "Emrakul, the Exigent Doom"
#guard (emrakulExiled.manaAbilitiesOf (namedPermanent emrakulExiled "Forest")).contains .colorless
#guard
  let g := emrakulExiled
  let g := mustApply g me (.tapForMana (namedPermanent g "Forest").id .colorless)
  (g.player me).manaPool.colorless == 2

/- Ruling 729: the land's ability can help pay for Emrakul cast from exile;
the ability ends once Emrakul is cast. -/
#guard
  let g := emrakulExiled.emptyManaPools
  let card := (g.objects.find? (fun o => o.zone == .exile && o.name == "Emrakul, the Exigent Doom")).get!
  let g := withMana g me .black 8
  let g := mustApply g me (.cast card.id)
  let g := mustApply g me (.tapForMana (namedPermanent g "Forest").id .colorless)
  let g := mustApply g me .pay
  g.stack.any (fun e => (g.object! e.objectId).name == "Emrakul, the Exigent Doom") &&
    (g.colorlessGrantUntilCast (namedPermanent g "Forest")).isEmpty

/- Ruling 730: if Emrakul leaves exile without being cast, the land keeps
the ability. -/
#guard
  let g := emrakulExiled
  let card := (g.objects.find? (fun o => o.zone == .exile && o.name == "Emrakul, the Exigent Doom")).get!
  let (g, _) := g.move card.id (.graveyard me) none
  (g.manaAbilitiesOf (namedPermanent g "Forest")).contains .colorless &&
    ((mustApply g me (.tapForMana (namedPermanent g "Forest").id .colorless)).player me).manaPool.colorless == 2

/- Ward—Sacrifice three permanents: the opponent's spell is countered unless
they sacrifice three permanents. -/
#guard
  let g := addPermanent afterDraw emrakulTheExigentDoom me me
  let g := mustApply g me .pass
  let g := castFra g shock [tgt g "Emrakul, the Exigent Doom"] opp
  let g := mustApply (mustApply g opp .pass) me .pass
  match g.pending with
  | .payWard q _ cost chosen => q == opp && cost == CostSpec.sacrificePermanents 3 && chosen.isEmpty
  | _ => false
#guard
  let g := addPermanent afterDraw emrakulTheExigentDoom me me
  let g := [forest, forest, forest].foldl (fun g c => addPermanent g c opp opp) g
  let g := mustApply g me .pass
  let g := castFra g shock [tgt g "Emrakul, the Exigent Doom"] opp
  let g := mustApply (mustApply g opp .pass) me .pass
  let lands := ((g.permanentsOf opp).filter (·.name == "Forest")).map (·.id)
  let g := lands.foldl (fun g id => mustApply g opp (.sacrifice id)) g
  let g := resolved g
  (g.permanentsOf opp).isEmpty && (namedPermanent g "Emrakul, the Exigent Doom").status.damage == 2

/-! ## White -/

/- Shatterwing Pegasus pumps your team. -/
#guard
  let g := addPermanent (addPermanent afterDraw shatterwingPegasus me me) grizzlyBears me me
  let g := resolved (activateNamed g "Shatterwing Pegasus" "Creatures you control")
  power g "Grizzly Bears" == 3 && toughness g "Shatterwing Pegasus" == 4

/- Gideon's Memorial: creature tokens get +1/+0 and vigilance; its mana can
only cast planeswalker spells. -/
#guard
  let g := addPermanent afterDraw gideonsMemorial me me
  let g := resolved (castFra g hexhavenBattalion)
  let cadet := namedPermanent g "Cadet"
  g.power cadet == 3 && KeywordAbility.hasVigilance (g.currentKeywords cadet)
#guard
  let g := addPermanent afterDraw gideonsMemorial me me
  let g := mustApply g me (.tapForMana (namedPermanent g "Gideon's Memorial").id (.colored .red))
  let g := addToHand g shock me
  let g := mustApply g me (.cast (handObj g me "Shock").id)
  let g := mustApply g me (.target (.player opp))
  let g := mustApply g me .pay
  g.stack.isEmpty && (g.player me).manaPool.restrictedEntries.size == 1
#guard
  let g := addPermanent afterDraw gideonsMemorial me me
  let g := mustApply g me (.tapForMana (namedPermanent g "Gideon's Memorial").id (.colored .blue))
  let g := withMana g me .blue 1
  let g := withMana g me .black 3
  let g := addToHand g jaceRealitySculptor me
  let g := mustApply g me (.cast (handObj g me "Jace, Reality Sculptor").id)
  let g := mustApply g me .pay
  (g.player me).manaPool.restrictedEntries.isEmpty && !g.stack.isEmpty

/- Liliana the Faultless gives another creature you control hexproof. -/
#guard
  let g := addPermanent (addPermanent afterDraw lilianaTheFaultless me me) grizzlyBears me me
  let before := (g.player me).graveyard.size
  let g := resolved (activateNamed g "Liliana the Faultless" "hexproof" [tgt g "Grizzly Bears"])
  KeywordAbility.hasHexproof (kw g "Grizzly Bears") && (g.player me).graveyard.size == before + 1

/- Rescue Girl returns another permanent you control, only during your turn. -/
#guard
  let g := addPermanent (addPermanent afterDraw rescueGirlFirstResponder me me) grizzlyBears me me
  let g := resolved (activateNamed g "Rescue Girl, First Responder" "Return" [tgt g "Grizzly Bears"])
  inHand g me "Grizzly Bears"
#guard
  let g := addPermanent afterDraw rescueGirlFirstResponder opp opp
  let g := addPermanent g grizzlyBears opp opp
  let g := mustApply g me .pass
  activationRejected g (namedPermanent g "Rescue Girl, First Responder") "Return"
    [tgt g "Grizzly Bears"] opp

/- Tomik, Orzhov Lawmage gives a creature with a +1/+1 counter flying. -/
#guard
  let g := addPermanent (addPermanent afterDraw tomikOrzhovLawmage me me) grizzlyBears me me
  let g := plusOnes g "Grizzly Bears" 1
  let g := resolved (activateNamed g "Tomik, Orzhov Lawmage" "flying" [tgt g "Grizzly Bears"])
  KeywordAbility.hasFlying (kw g "Grizzly Bears")

/- Yoshimaru, Beloved Companion: one more +1/+1 counter is put on your
creatures; {6} puts a counter on a legendary creature. -/
#guard
  let g := addPermanent (addPermanent afterDraw yoshimaruBelovedCompanion me me) grizzlyBears me me
  let g := resolved (castFra g predictivePreparations
    [.targets #[perm g "Grizzly Bears", perm g "Yoshimaru, Beloved Companion"]])
  counters g "Grizzly Bears" == 2 && counters g "Yoshimaru, Beloved Companion" == 2
#guard
  let g := addPermanent afterDraw yoshimaruBelovedCompanion me me
  let g := resolved (activateNamed g "Yoshimaru, Beloved Companion" "legendary"
    [tgt g "Yoshimaru, Beloved Companion"])
  counters g "Yoshimaru, Beloved Companion" == 2

/- Thalia, the Survivor: the opponent's noncreature spells cost {1} more. -/
#guard
  let base := addPermanent afterDraw thaliaTheSurvivor me me
  let gOpp := insertObject base shock opp .stack (some opp)
  let gMe := insertObject base shock me .stack (some me)
  (gOpp.playManaCost gOpp.objects.back! shock).manaValue == 2 &&
    (gMe.playManaCost gMe.objects.back! shock).manaValue == 1

/- Yuriko, Blade of the Mighty: no spells or non-mana abilities in combat. -/
#guard
  let g := addPermanent afterDraw yurikoBladeOfTheMighty me me
  let g := addPermanent g shatterwingPegasus me me
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := skipToPending g .declareAttackers 80
  let g := mustApply g me (.declareAttackers #[])
  g.combatLocksNonManaAbilities &&
    !(addToHand g shock me |> fun g => g.canCast me (handObj g me "Shock")) &&
    activationRejected g (namedPermanent g "Shatterwing Pegasus") "Creatures you control"

/- Ajani Resolute's ultimate emblem gives your creatures +2/+2. -/
#guard
  let g := addPermanent (pw ajaniResolute 10) grizzlyBears me me
  let g := resolved (loyaltyAbility g "Ajani Resolute" (.minus 10))
  power g "Grizzly Bears" == 4 && toughness g "Grizzly Bears" == 4 &&
    g.objects.any (fun o => o.zone == .command && o.controller == some me)

/-! ## Blue -/

/- The Theorist, Jace Beleren: +1 makes an Illusion; −2 returns up to one
artifact or creature each opponent controls; −6 draws three, then puts a
+1/+1 counter on each creature you control per card in hand. -/
#guard
  let g := resolved (loyaltyAbility (pw theTheoristJaceBeleren 3) "The Theorist, Jace Beleren" (.plus 1))
  g.battlefield.any (fun o => o.printed.isToken && g.hasSubtype o .illusion) &&
    loyaltyOf g "The Theorist, Jace Beleren" == 4
#guard
  let g := pw theTheoristJaceBeleren 3 withBears
  let g := resolved (loyaltyAbility g "The Theorist, Jace Beleren" (.minus 2) [tgt g "Grizzly Bears"])
  inHand g opp "Grizzly Bears"
#guard
  let g := addPermanent (pw theTheoristJaceBeleren 6) grizzlyBears me me
  let g := resolved (loyaltyAbility g "The Theorist, Jace Beleren" (.minus 6))
  counters g "Grizzly Bears" == handSize g me && handSize g me ≥ 3

/- Theorist's Proxy: the next spell you cast this turn can't be countered. -/
#guard
  let g := addPermanent afterDraw theoristsProxy me me
  let g := resolved (activateNamed g "Theorist's Proxy" "can't be countered")
  let g := castFra g shock [.target (.player opp)]
  !onBattlefield g "Theorist's Proxy" &&
    g.stack.any (fun e => g.uncounterableThisCast (g.object! e.objectId))

/- Undulating Witness trades a toughness for a power. -/
#guard
  let g := addPermanent afterDraw undulatingWitness me me
  let g := resolved (activateNamed g "Undulating Witness" "+1/-1")
  power g "Undulating Witness" == 4 && toughness g "Undulating Witness" == 4

/- Seasoned Cryomancer exiles itself from your graveyard to draw two. -/
#guard
  let g := addToGraveyard afterDraw seasonedCryomancer me
  let before := handSize g me
  let card := graveyardObj g me "Seasoned Cryomancer"
  let g := resolved (activateId g card.id (abIdx g card "Draw two"))
  handSize g me == before + 2 && inExile g "Seasoned Cryomancer"

/- Surveillance Phantasm surveils, then can attack despite defender. -/
#guard
  let g := addPermanent afterDraw surveillancePhantasm me me
  let before := !g.canAttack (namedPermanent g "Surveillance Phantasm")
  let g := activateNamed g "Surveillance Phantasm" "Surveil"
  let g := resolved g
  before && g.loggedSurveilled me && !g.loggedScried me &&
    g.canAttack (namedPermanent g "Surveillance Phantasm")

/- Paradox Shaper puts a card from your graveyard on the bottom of your
library. -/
#guard
  let g := addToGraveyard (addPermanent afterDraw paradoxShaper me me) shock me
  let g := resolved (activateNamed g "Paradox Shaper" "bottom" [gyTarget g me "Shock"])
  ((g.player me).library[0]?.map (fun id => (g.object! id).name)) == some "Shock"

/- Hapatra, the Desert Frost untaps a creature. -/
#guard
  let g := tapped (addPermanent (addPermanent afterDraw hapatraTheDesertFrost me me) grizzlyBears me me)
    "Grizzly Bears"
  let g := resolved (activateNamed g "Hapatra, the Desert Frost" "Untap" [tgt g "Grizzly Bears"])
  !(namedPermanent g "Grizzly Bears").status.tapped

/- Arni, Humble Scribe loots. -/
#guard
  let g := addPermanent afterDraw arniHumbleScribe me me
  let before := (handSize g me, (g.player me).graveyard.size)
  let g := resolved (activateNamed g "Arni, Humble Scribe" "Draw")
  (handSize g me, (g.player me).graveyard.size) == (before.1, before.2 + 1)

/- Chandra, Chill of Compliance. -/
#guard
  let g := addToLibraryTop (pw chandraChillOfCompliance 3) shock me
  let g := loyaltyAbility g "Chandra, Chill of Compliance" (.plus 1)
  let g := resolveTop g
  let shockId := (g.player me).library.back!
  let g := mustApply g me (.surveil #[] #[shockId])
  inHand g me "Shock" && loyaltyOf g "Chandra, Chill of Compliance" == 4
#guard
  let g := pw chandraChillOfCompliance 3
  let o := namedPermanent g "Chandra, Chill of Compliance"
  let g := resolved (activateId g o.id (abIdx g o "Add"))
  (g.player me).manaPool.restrictedEntries.contains (.colored .blue, .noncreatureSpell)
#guard
  let g := pw chandraChillOfCompliance 3 withBears
  let g := resolved (loyaltyAbility g "Chandra, Chill of Compliance" .minusX
    [.chooseX 2, tgt g "Grizzly Bears"])
  let bears := namedPermanent g "Grizzly Bears"
  bears.status.tapped && bears.status.stun == 2 && loyaltyOf g "Chandra, Chill of Compliance" == 1
#guard
  let g := pw chandraChillOfCompliance 3
  let o := namedPermanent g "Chandra, Chill of Compliance"
  activationRejected g o "Tap target" [.chooseX 4]
#guard
  let g := resolved (loyaltyAbility (pw chandraChillOfCompliance 6) "Chandra, Chill of Compliance" (.minus 6))
  let before := handSize g me
  let g := resolved (castFra g shock [.target (.player opp)])
  handSize g me == before + 1

/- Jace, Reality Sculptor: +1 empowers Jace by your Islands; 0 needs
twenty-five loyalty among your Jaces. -/
#guard
  let g := addPermanent (addPermanent (pw jaceRealitySculptor 5) island me me) island me me
  let g := resolved (loyaltyAbility g "Jace, Reality Sculptor" (.plus 1))
  (jaceTokenOf g).status.loyaltyCounters == 2
#guard
  let g := pw jaceRealitySculptor 5
  activationRejected g (namedPermanent g "Jace, Reality Sculptor") "Exile all but"
#guard
  let g := pw jaceRealitySculptor 25
  let o := namedPermanent g "Jace, Reality Sculptor"
  let g := resolved (activateId g o.id (loyIdx g o .zero))
  (g.player opp).library.size == 1

/- Jace's −3: until your next turn, a creature attacking you or your
planeswalker gets minus five power. -/
def jaceMinusThree : Game :=
  let g := addPermanent (pw jaceRealitySculptor 5) grizzlyBears opp opp
  resolved (loyaltyAbility g "Jace, Reality Sculptor" (.minus 3))

def oppDeclares (g : Game) : Game :=
  let g := skipToPending g .declareAttackers 200
  let g := if g.activePlayer == me then skipToPending (applyIdle g) .declareAttackers 200 else g
  g

#guard
  let g := oppDeclares jaceMinusThree
  let g := mustApply g opp (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  let g := settle g
  g.activePlayer == opp && power g "Grizzly Bears" == -3
#guard
  let g := oppDeclares jaceMinusThree
  let g := mustApply g opp (.declareAttackers #[(namedPermanent g "Grizzly Bears").id] none #[]
    #[some (namedPermanent g "Jace, Reality Sculptor").id])
  let g := settle g
  power g "Grizzly Bears" == -3

/- Lyra, Tolarian Archangel: until end of turn, combat damage to a player
draws two cards. -/
#guard
  let g := addPermanent afterDraw lyraTolarianArchangel me me
  let g := resolved (activateNamed g "Lyra, Tolarian Archangel" "combat damage")
  let before := handSize g me
  let g := attackThen g #["Lyra, Tolarian Archangel"]
  handSize g me == before + 2 && life g opp == 17

/-! ## Black -/

/- Theoretical Necromancer returns another creature card from your
graveyard. -/
#guard
  let g := addToGraveyard (addToGraveyard afterDraw theoreticalNecromancer me) grizzlyBears me
  let card := graveyardObj g me "Theoretical Necromancer"
  let g := resolved (activateId g card.id (abIdx g card "Return") [gyTarget g me "Grizzly Bears"])
  inHand g me "Grizzly Bears" && inExile g "Theoretical Necromancer"

/- Blessed Ghoul returns to your hand from your graveyard. -/
#guard
  let g := addToGraveyard afterDraw blessedGhoul me
  let card := graveyardObj g me "Blessed Ghoul"
  inHand (resolved (activateId g card.id (abIdx g card "Return"))) me "Blessed Ghoul"

/- Gallia, Tragic Host returns tapped with a counter, exiling another
creature card. -/
#guard
  let g := addToGraveyard (addToGraveyard afterDraw galliaTragicHost me) grizzlyBears me
  let card := graveyardObj g me "Gallia, Tragic Host"
  let g := resolved (activateId g card.id (abIdx g card "Return"))
  let gallia := namedPermanent g "Gallia, Tragic Host"
  gallia.status.tapped && gallia.status.plusOnePlusOne == 1 && inExile g "Grizzly Bears"
#guard
  let g := addToGraveyard afterDraw galliaTragicHost me
  activationRejected g (graveyardObj g me "Gallia, Tragic Host") "Return"

/- Proft, Sinister Mastermind: discard it to shrink a creature until end of turn. -/
#guard
  let g := addToHand withGiant proftSinisterMastermind me
  let card := handObj g me "Proft, Sinister Mastermind"
  let g := resolved (activateId g card.id (abIdx g card "Target creature") [tgt g "Hill Giant"])
  power g "Hill Giant" == 0 && toughness g "Hill Giant" == 2 && inGraveyard g me "Proft, Sinister Mastermind"

/- Garruk, Veiled Butcher. -/
#guard
  let g := pw garrukVeiledButcher 5 withGiant
  let g := resolved (loyaltyAbility g "Garruk, Veiled Butcher" (.plus 2) [tgt g "Hill Giant"])
  power g "Hill Giant" == -1 && toughness g "Hill Giant" == 2 &&
    loyaltyOf g "Garruk, Veiled Butcher" == 7
/- The reduction lasts through the opponent's turn and ends as your next turn
begins. -/
#guard
  let g := pw garrukVeiledButcher 5 withGiant
  let g := resolved (loyaltyAbility g "Garruk, Veiled Butcher" (.plus 2) [tgt g "Hill Giant"])
  let g := oppDeclares g
  let during := power g "Hill Giant" == -1
  let g := skipTo (applyIdle g) .upkeep 300
  during && g.activePlayer == me && power g "Hill Giant" == 3
/- −2: each player sacrifices a creature; you made a Beast. An opponent's
creature is exiled instead of dying. -/
#guard
  let g := addPermanent (pw garrukVeiledButcher 5 withGiant) grizzlyBears me me
  let g := settle (loyaltyAbility g "Garruk, Veiled Butcher" (.minus 2))
  !onBattlefield g "Grizzly Bears" && inExile g "Hill Giant" && creaturesNamed g "Beast" == 1
/- −3: the opponent discards two cards; you draw for each opponent who
didn't discard two nonland cards. -/
#guard
  let g0 := pw garrukVeiledButcher 5
  let g := emptyHand g0 opp
  let g := addToHand (addToHand (addToHand g forest opp) forest opp) shock opp
  let before := handSize g me
  let g := settle (loyaltyAbility g "Garruk, Veiled Butcher" (.minus 3))
  handSize g opp == 1 && handSize g me == before + 1

/- Edgar, Ancient Bloodlord sacrifices another creature for a counter and
menace. -/
#guard
  let g := addPermanent (addPermanent afterDraw edgarAncientBloodlord me me) grizzlyBears me me
  let g := resolved (activateNamed g "Edgar, Ancient Bloodlord" "menace")
  counters g "Edgar, Ancient Bloodlord" == 1 && g.hasMenace (namedPermanent g "Edgar, Ancient Bloodlord") &&
    !onBattlefield g "Grizzly Bears"

/-! ## Red -/

/- Identity Echo exiles your creature and reveals until a creature card,
putting the rest on the bottom. -/
#guard
  let g := addPermanent (addPermanent afterDraw identityEcho me me) grizzlyBears me me
  let g := addToLibraryTop (addToLibraryTop g hillGiant me) island me
  let g := resolved (activateNamed g "Identity Echo" "Exile target" [tgt g "Grizzly Bears"])
  inExile g "Grizzly Bears" && onBattlefield g "Hill Giant" &&
    ((g.player me).library[0]?.map (fun id => (g.object! id).name)) == some "Island"

/- Hallway Heckler: tap and discard a card to draw a card. -/
#guard
  let g := addPermanent afterDraw hallwayHeckler me me
  let before := (handSize g me, (g.player me).graveyard.size)
  let g := resolved (activateNamed g "Hallway Heckler" "Draw a card")
  (handSize g me, (g.player me).graveyard.size) == (before.1, before.2 + 1)

/- Ingris Stingerquill makes a Cadet, then your creatures gain haste. -/
#guard
  let g := addPermanent afterDraw ingrisStingerquill me me
  let g := resolved (activateNamed g "Ingris Stingerquill" "Cadet")
  KeywordAbility.hasHaste (kw g "Cadet") && KeywordAbility.hasHaste (kw g "Ingris Stingerquill")

/- Pia, Determined Rebuilder pumps by the number of artifacts you control. -/
#guard
  let g := addPermanent (addPermanent afterDraw piaDeterminedRebuilder me me) murmuringVolume me me
  let g := addPermanent g theEchoverseFulcrum me me
  let g := resolved (activateNamed g "Pia, Determined Rebuilder" "+X/+0" [tgt g "Pia, Determined Rebuilder"])
  power g "Pia, Determined Rebuilder" == 4

/- Kiora of Fire and Ashes makes a Dragon. -/
#guard
  let g := addPermanent afterDraw kioraOfFireAndAshes me me
  let g := resolved (activateNamed g "Kiora of Fire and Ashes" "Dragon")
  creaturesNamed g "Dragon" == 1

/- Marwyn, the Clearcutter sacrifices an artifact or land to draw. -/
#guard
  let g := addPermanent (addPermanent afterDraw marwynTheClearcutter me me) murmuringVolume me me
  let g := addPermanent g forest me me
  let before := handSize g me
  let g := activateNamed g "Marwyn, the Clearcutter" "Draw"
  let g := resolved (mustApply g me (.choosePermanents #[(namedPermanent g "Forest").id]))
  handSize g me == before + 1 && onBattlefield g "Murmuring Volume" && !onBattlefield g "Forest"

/- Skilled Battlecarver has first strike only during your turn. -/
#guard
  let g := addPermanent afterDraw skilledBattlecarver me me
  KeywordAbility.hasFirstStrike (kw g "Skilled Battlecarver") &&
    !KeywordAbility.hasFirstStrike (kw (addPermanent afterDraw skilledBattlecarver opp opp) "Skilled Battlecarver")

/- Ajani's Anguish gives your creatures trample. -/
#guard KeywordAbility.hasTrample (kw (addPermanent (addPermanent afterDraw ajanisAnguish me me) grizzlyBears me me) "Grizzly Bears")

/- Gallia, the Merrymaker gives other creatures with +1/+1 counters haste. -/
#guard
  let g := addPermanent (addPermanent afterDraw galliaTheMerrymaker me me) grizzlyBears me me
  !KeywordAbility.hasHaste (kw g "Grizzly Bears") && KeywordAbility.hasHaste (kw (plusOnes g "Grizzly Bears" 1) "Grizzly Bears")

/- Samut, Hazoret's Champion gives your creatures haste, so a summoning-sick
creature can attack. -/
#guard
  let g := addPermanent afterDraw samutHazoretsChampion me me
  let g := enterPermanent g grizzlyBears me
  g.canAttack (namedPermanent g "Grizzly Bears")

/- Tomik, Izzet Sparkmage: noncombat damage to an opponent or their
permanent is increased by 1. -/
#guard
  let g := addPermanent withGiant tomikIzzetSparkmage me me
  let g := resolved (castFra g shock [.target (.player opp)])
  let g := resolved (castFra g shock [tgt g "Hill Giant"])
  life g opp == 17 && !onBattlefield g "Hill Giant"

/- Thopters you control have haste (Saheeli, Jewel of Avishkar). -/
#guard
  let g := addPermanent afterDraw saheeliJewelOfAvishkar me me
  let g := resolved (castFra g shock [.target (.player opp)])
  KeywordAbility.hasHaste (kw g "Thopter")

/- Whiplash Wordsmith has flying and haste once an opponent was dealt
noncombat damage this turn. -/
#guard
  let g := addPermanent afterDraw whiplashWordsmith me me
  let before := KeywordAbility.hasFlying (kw g "Whiplash Wordsmith")
  let g := resolved (castFra g shock [.target (.player opp)])
  !before && KeywordAbility.hasFlying (kw g "Whiplash Wordsmith") && KeywordAbility.hasHaste (kw g "Whiplash Wordsmith")

/- Ajani Unrelenting: −2 discards your hand and draws per creature; −3 deals
4 damage to each creature except your tokens. -/
#guard
  let g := addPermanent (addPermanent (pw ajaniUnrelenting 5) grizzlyBears me me) hillGiant me me
  let g := settle (loyaltyAbility g "Ajani Unrelenting" (.minus 2))
  handSize g me == 3
#guard
  let g := addPermanent (pw ajaniUnrelenting 5 withGiant) grizzlyBears me me
  let g := settle (loyaltyAbility g "Ajani Unrelenting" (.minus 3))
  !onBattlefield g "Hill Giant" && !onBattlefield g "Grizzly Bears" && onBattlefield g "Cadet"

/-! ## Green -/

/- Budding Insurgent destroys an artifact or enchantment and draws if it was
a legendary enchantment. -/
#guard
  let g := addPermanent (addPermanent afterDraw buddingInsurgent me me) wayOfTheParadox opp opp
  let before := handSize g me
  let g := resolved (activateNamed g "Budding Insurgent" "Destroy" [tgt g "Way of the Paradox"])
  !onBattlefield g "Way of the Paradox" && handSize g me == before + 1
#guard
  let g := addPermanent (addPermanent afterDraw buddingInsurgent me me) murmuringVolume opp opp
  let before := handSize g me
  let g := resolved (activateNamed g "Budding Insurgent" "Destroy" [tgt g "Murmuring Volume"])
  !onBattlefield g "Murmuring Volume" && handSize g me == before

/- Hungering Puppetbeast sacrifices another artifact for a counter and your
choice of trample, hexproof, or haste. -/
#guard
  let g := addPermanent (addPermanent afterDraw hungeringPuppetbeast me me) murmuringVolume me me
  let vol := (namedPermanent g "Murmuring Volume").id
  let g := activateNamed g "Hungering Puppetbeast" "+1/+1 counter"
  let g := resolveTop (mustApply g me (.choosePermanents #[vol]))
  let g := mustApply g me (.chooseMode 2)
  counters g "Hungering Puppetbeast" == 1 && KeywordAbility.hasHaste (kw g "Hungering Puppetbeast") &&
    !onBattlefield g "Murmuring Volume"

/- Puppet Crafting enchants an artifact and makes it a 5/5 Construct
creature; it can't enchant a creature that isn't an artifact. -/
#guard
  let g := addPermanent afterDraw murmuringVolume me me
  let g := resolved (castFra g puppetCrafting [tgt g "Murmuring Volume"])
  let v := namedPermanent g "Murmuring Volume"
  g.isCreature v && g.power v == 5 && g.toughness v == 5 && g.hasSubtype v .construct
#guard castRejected withBears puppetCrafting [tgt withBears "Grizzly Bears"]
#guard
  let g := addToGraveyard afterDraw puppetCrafting me
  let card := graveyardObj g me "Puppet Crafting"
  inHand (resolved (activateId g card.id (abIdx g card "Return"))) me "Puppet Crafting"

/- Sureshot Sower is discarded to destroy a creature with flying. -/
#guard
  let g := addPermanent afterDraw shatterwingPegasus opp opp
  let g := addToHand g sureshotSower me
  let card := handObj g me "Sureshot Sower"
  let g := resolved (activateId g card.id (abIdx g card "Destroy") [tgt g "Shatterwing Pegasus"])
  !onBattlefield g "Shatterwing Pegasus" && inGraveyard g me "Sureshot Sower"

/- Wrecking Gecko gets +4/+4 and trample. -/
#guard
  let g := addPermanent afterDraw wreckingGecko me me
  let g := resolved (activateNamed g "Wrecking Gecko" "+4/+4")
  power g "Wrecking Gecko" == 9 && KeywordAbility.hasTrample (kw g "Wrecking Gecko")

/- Edgar, Moonlit Sovereign adds a counter to each creature that has one. -/
#guard
  let g := addPermanent (addPermanent afterDraw edgarMoonlitSovereign me me) grizzlyBears me me
  let g := plusOnes g "Grizzly Bears" 1
  let g := resolved (activateNamed g "Edgar, Moonlit Sovereign" "each creature")
  counters g "Grizzly Bears" == 2 && counters g "Edgar, Moonlit Sovereign" == 0

/- Marwyn, the Preserver: lands you control have hexproof; {2} returns a land
card from your graveyard. -/
#guard
  let g := addPermanent (addPermanent afterDraw marwynThePreserver me me) forest me me
  KeywordAbility.hasHexproof (kw g "Forest") && !g.canBeTargetedBy opp (namedPermanent g "Forest")
#guard
  let g := addToGraveyard (addPermanent afterDraw marwynThePreserver me me) forest me
  inHand (resolved (activateNamed g "Marwyn, the Preserver" "land card" [gyTarget g me "Forest"])) me "Forest"

/- Garruk, Curse Breaker: +2 untaps up to two lands; −4 pumps creatures
attacking your opponents until your next turn. -/
#guard
  let g := addPermanent (addPermanent (pw garrukCurseBreaker 5) forest me me) island me me
  let g := tapped (tapped g "Forest") "Island"
  let g := resolved (loyaltyAbility g "Garruk, Curse Breaker" (.plus 2)
    [.targets #[perm g "Forest", perm g "Island"]])
  !(namedPermanent g "Forest").status.tapped && !(namedPermanent g "Island").status.tapped
#guard
  let g := addPermanent (pw garrukCurseBreaker 5) grizzlyBears me me
  let g := resolved (loyaltyAbility g "Garruk, Curse Breaker" (.minus 4))
  let g := attackThen g #["Grizzly Bears"]
  life g opp == 16

/- Dark Matter Manipulator gets +2/+0 for every seven cards in your
graveyard. -/
#guard power (addPermanent (millN afterDraw me 14) darkMatterManipulator me me) "Dark Matter Manipulator" == 5

/- Theorix Metamage gets +1/+0 and flying with seven cards in your
graveyard. -/
#guard
  let g := addPermanent (millN afterDraw me 7) theorixMetamage me me
  power g "Theorix Metamage" == 3 && KeywordAbility.hasFlying (kw g "Theorix Metamage")

/- Mind Meanderer has vigilance while you control a Jace planeswalker. -/
#guard
  let g := addPermanent afterDraw mindMeanderer me me
  !KeywordAbility.hasVigilance (kw g "Mind Meanderer") && KeywordAbility.hasVigilance (kw (pw jaceRealitySculptor 5 g) "Mind Meanderer")

/- Vigorbloom Vanguard: creatures you control with +1/+1 counters have
vigilance. -/
#guard
  let g := addPermanent (addPermanent afterDraw vigorbloomVanguard me me) grizzlyBears me me
  KeywordAbility.hasVigilance (kw (plusOnes g "Grizzly Bears" 1) "Grizzly Bears") && !KeywordAbility.hasVigilance (kw g "Grizzly Bears")

/- Ghalta the Unstoppable gives other creatures you control trample. -/
#guard KeywordAbility.hasTrample (kw (addPermanent (addPermanent afterDraw ghaltaTheUnstoppable me me) grizzlyBears me me) "Grizzly Bears")

/- Fblthp, Knows the Way: power equal to basic land types among your lands. -/
#guard
  let g := addPermanent (addPermanent (addPermanent afterDraw fblthpKnowsTheWay me me) forest me me) island me me
  let g := addPermanent g forest me me
  power g "Fblthp, Knows the Way" == 2

/- Ruric Thar, Magecrusher has hexproof until they deal combat damage. -/
#guard
  let g := addPermanent afterDraw ruricTharMagecrusher me me
  let before := KeywordAbility.hasHexproof (kw g "Ruric Thar, Magecrusher")
  let g := attackThen g #["Ruric Thar, Magecrusher"]
  before && !KeywordAbility.hasHexproof (kw g "Ruric Thar, Magecrusher") && life g opp == 13

/-! ## Multicolor and colorless -/

/- Shatterwing-style pumps aside, Bloombrute grants trample and lifelink. -/
#guard
  let g := addPermanent (addPermanent afterDraw bloombrute me me) grizzlyBears me me
  let g := resolved (activateNamed g "Bloombrute" "trample and lifelink" [tgt g "Grizzly Bears"])
  KeywordAbility.hasTrample (kw g "Grizzly Bears") && KeywordAbility.hasLifelink (kw g "Grizzly Bears")

/- Aerid Konstrari makes a Heartwood, then gets +X/+0 per artifact. -/
#guard
  let g := addPermanent afterDraw aeridKonstrari me me
  let g := resolved (activateNamed g "Aerid Konstrari" "Heartwood")
  power g "Aerid Konstrari" == 6

/- Proctor of Potential returns from your graveyard with a finality counter
only if you've scried or surveilled this turn. -/
#guard
  let g := addToGraveyard afterDraw proctorOfPotential me
  activationRejected g (graveyardObj g me "Proctor of Potential") "Return"
#guard
  let g := addToGraveyard afterDraw proctorOfPotential me
  let g := g.record (GameEvent.looked g.turnNumber me 1)
  let card := graveyardObj g me "Proctor of Potential"
  let g := resolved (activateId g card.id (abIdx g card "Return"))
  (namedPermanent g "Proctor of Potential").status.finality == 1

/- Solitary Cell discards a legendary card to draw. -/
#guard
  let g := addToHand (addPermanent afterDraw solitaryCell me me) ruricTharMagecrusher me
  let before := handSize g me
  let g := resolved (activateNamed g "Solitary Cell" "Draw")
  handSize g me == before && inGraveyard g me "Ruric Thar, Magecrusher"

/- Tenured Tethermage taps two untapped artifacts for two counters. -/
#guard
  let g := addPermanent afterDraw tenuredTethermage me me
  let g := addPermanent (addPermanent g murmuringVolume me me) murmuringVolume me me
  let g := addPermanent g murmuringVolume me me
  let vols := ((g.permanentsOf me).filter (·.name == "Murmuring Volume")).map (·.id)
  let g := activateNamed g "Tenured Tethermage" "two +1/+1"
  let g := resolved (mustApply g me (.choosePermanents #[vols[1]!, vols[2]!]))
  counters g "Tenured Tethermage" == 2 && !(g.object! vols[0]!).status.tapped &&
    (g.object! vols[1]!).status.tapped && (g.object! vols[2]!).status.tapped

/- Warrior's Blades: equip costs {1} less for each +1/+1 counter on the
target. -/
#guard
  let g := addPermanent (addPermanent afterDraw warriorsBlades me me) grizzlyBears me me
  let g := plusOnes g "Grizzly Bears" 2
  let g := withMana g me .red 1
  let blades := namedPermanent g "Warrior's Blades"
  let g := mustApply g me (.activate blades.id (abIdx g blades "Equip"))
  let g := mustApply g me (tgt g "Grizzly Bears")
  let g := resolved (mustApply g me .pay)
  (namedPermanent g "Warrior's Blades").attachedTo == some (namedPermanent g "Grizzly Bears").id

/- Afterthought Sentry gains flying. -/
#guard
  let g := addPermanent afterDraw afterthoughtSentry me me
  KeywordAbility.hasFlying (kw (resolved (activateNamed g "Afterthought Sentry" "flying")) "Afterthought Sentry")

/- The Echoverse Fulcrum exiles itself to destroy all creatures. -/
#guard
  let g := addPermanent (addPermanent withBears theEchoverseFulcrum me me) grizzlyBears me me
  let g := resolved (activateNamed g "The Echoverse Fulcrum" "Destroy all")
  !onBattlefield g "Grizzly Bears" && inExile g "The Echoverse Fulcrum"

/- Living Library: the target's owner shuffles it into their library. -/
#guard
  let g := addPermanent withBears livingLibrary me me
  let before := (g.player opp).library.size
  let g := resolved (activateNamed g "Living Library" "shuffles" [tgt g "Grizzly Bears"])
  !onBattlefield g "Grizzly Bears" && (g.player opp).library.size == before + 1

/- Murmuring Volume: discard a card to draw. -/
#guard
  let g := addPermanent afterDraw murmuringVolume me me
  let before := (handSize g me, (g.player me).graveyard.size)
  let g := resolved (activateNamed g "Murmuring Volume" "Draw")
  (handSize g me, (g.player me).graveyard.size) == (before.1, before.2 + 1)

/- Heartwood Crafter's mana can't be spent to cast spells from your hand. -/
#guard
  let g := addPermanent afterDraw heartwoodCrafter me me
  let g := mustApply g me (.tapForMana (namedPermanent g "Heartwood Crafter").id .colorless)
  let pool := (g.player me).manaPool
  !pool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, fromHand := true }) &&
    pool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true }) &&
    pool.canPay (ManaCost.ofGeneric 1)

/- Geist of Saint Thalia: your noncreature spells cost {1} less. Traxos,
Academy Guardian costs {2} less after you cast a noncreature spell. -/
#guard
  let g := addPermanent afterDraw geistOfSaintThalia me me
  let g := addToHand g murmuringVolume me
  (g.playManaCost (handObj g me "Murmuring Volume") murmuringVolume).manaValue == 2
#guard
  let g := addToHand afterDraw traxosAcademyGuardian me
  let before := (g.playManaCost (handObj g me "Traxos, Academy Guardian") traxosAcademyGuardian).manaValue
  let g := resolved (castFra g shock [.target (.player opp)])
  let after := (g.playManaCost (handObj g me "Traxos, Academy Guardian") traxosAcademyGuardian).manaValue
  before == 4 && after == 2

/- Vraska, Soul of Stone gives artifact creatures vigilance. -/
#guard KeywordAbility.hasVigilance (kw (addPermanent (addPermanent afterDraw vraskaSoulOfStone me me) livingLibrary me me) "Living Library")

/- Traxos, Scourge Eternal doesn't untap during your untap step. -/
#guard
  let g := tapped (addPermanent afterDraw traxosScourgeEternal me me) "Traxos, Scourge Eternal"
  let g := skipTo (skipTo g .end 300) .upkeep 300
  let g := skipTo (skipTo (applyIdle g) .end 300) .upkeep 300
  g.activePlayer == me && (namedPermanent g "Traxos, Scourge Eternal").status.tapped

/- Winter, Tormented Loner gets +1/+0 per creature and planeswalker card in
your graveyard. -/
#guard
  let g := addToGraveyard (addToGraveyard (addToGraveyard afterDraw grizzlyBears me) jaceRealitySculptor me) shock me
  power (addPermanent g winterTormentedLoner me me) "Winter, Tormented Loner" == 2

/- Creatures you control can attack despite defender (Ghalta the
Immovable). -/
#guard
  let g := addPermanent (addPermanent afterDraw ghaltaTheImmovable me me) surveillancePhantasm me me
  g.canAttack (namedPermanent g "Surveillance Phantasm")

/- Room of Refuge enters tapped and taps for its chosen color. -/
#guard
  let g := addToHand afterDraw roomOfRefuge me
  let g := mustApply g me (.playLand (handObj g me "Room of Refuge").id)
  let wasPending :=
    match g.pending with
    | .chooseReplacement p _ => p == me
    | _ => false
  let g := mustApply g me (.chooseMode 3)
  let room := namedPermanent g "Room of Refuge"
  wasPending && room.status.tapped && room.status.chosenColor == some .red &&
    (g.manaAbilitiesOf room).contains (.colored .red)

/- Equipment and Auras: Hunter's Axe, Medic's Kitesail, Ferocity of the
Hunt. -/
#guard
  let g := equip (addPermanent (addPermanent afterDraw huntersAxe me me) grizzlyBears me me) "Hunter's Axe" "Grizzly Bears"
  let g := attackThen g #["Grizzly Bears"]
  life g opp == 16
#guard
  let g := equip (addPermanent (addPermanent afterDraw huntersAxe me me) grizzlyBears me me) "Hunter's Axe" "Grizzly Bears"
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g me (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  let g := resolveTop (stackTriggers g)
  let g := mustApply g me (.chooseMode 1)
  KeywordAbility.hasDeathtouch (kw g "Grizzly Bears") && power g "Grizzly Bears" == 4
#guard
  let g := equip (addPermanent (addPermanent afterDraw medicsKitesail me me) grizzlyBears me me) "Medic's Kitesail" "Grizzly Bears"
  let flying := KeywordAbility.hasFlying (kw g "Grizzly Bears")
  let g := attackThen g #["Grizzly Bears"]
  flying && life g opp == 17 && life g me == 21
#guard
  let g := equip (addPermanent (addPermanent afterDraw ferocityOfTheHunt me me) grizzlyBears me me) "Ferocity of the Hunt" "Grizzly Bears"
  power g "Grizzly Bears" == 3 && g.hasDeathtouch (namedPermanent g "Grizzly Bears")

/-! ## Abilities granted to planeswalkers -/

/- Sanctum Lurker grants “[+2]: This planeswalker deals 1 damage to each
opponent and you gain 1 life.” -/
#guard
  let g := addPermanent (pw ajaniResolute 2) sanctumLurker me me
  let g := resolved (loyaltyAbility g "Ajani Resolute" (.plus 2))
  life g opp == 19 && life g me == 21 && loyaltyOf g "Ajani Resolute" == 5

/- Avatar of Burgeoning Echoes grants “[−10]: Put a +1/+1 counter on target
creature for each land you control.” -/
#guard
  let g := addPermanent (pw jaceRealitySculptor 10) avatarOfBurgeoningEchoes me me
  let g := addPermanent (addPermanent g forest me me) forest me me
  let g := resolved (loyaltyAbility g "Jace, Reality Sculptor" (.minus 10) [tgt g "Avatar of Burgeoning Echoes"])
  counters g "Avatar of Burgeoning Echoes" == 2

/- Way of the Deathbringer grants “[−2]: You may sacrifice a creature. If you
do, create a 4/4 Beast.” -/
#guard
  let g := addPermanent (addPermanent (pw ajaniUnrelenting 5) wayOfTheDeathbringer me me) grizzlyBears me me
  let o := namedPermanent g "Ajani Unrelenting"
  let idx := abIdx g o "You may sacrifice a creature"
  let g := resolveTop (stackTriggers (activateId g o.id idx))
  let g := resolveTop g
  let g := mustApply g me (.choosePermanents #[(namedPermanent g "Grizzly Bears").id])
  creaturesNamed g "Beast" == 1 && !onBattlefield g "Grizzly Bears"

/- Way of the Warlord grants “[−4]: deals 2 damage to up to one target
creature or planeswalker and 2 damage to target player.” -/
#guard
  let g := addPermanent (pw jaceRealitySculptor 4 withBears) wayOfTheWarlord me me
  let g := resolved (loyaltyAbility g "Jace, Reality Sculptor" (.minus 4)
    [tgt g "Grizzly Bears", .target (.player opp)])
  !onBattlefield g "Grizzly Bears" && life g opp == 18

/- Kiora of Salt and Sand grants “[−8]: Create an 8/8 Leviathan with
hexproof.” -/
#guard
  let g := addPermanent (pw jaceRealitySculptor 8) kioraOfSaltAndSand me me
  let g := resolved (loyaltyAbility g "Jace, Reality Sculptor" (.minus 8))
  KeywordAbility.hasHexproof (kw g "Leviathan") && power g "Leviathan" == 8

/-! ## Attacking planeswalkers and Tomik, Orzhov Lawmage (ruling 834) -/

/-- The opponent controls a planeswalker (and Tomik); Grizzly Bears and Hill
Giant are ready to attack. -/
def attackingPlaneswalkerSetup (withTomik : Bool) : Game :=
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) hillGiant me me
  let g := withLoyalty (addPermanent g ajaniResolute opp opp) "Ajani Resolute" 5
  let g := if withTomik then addPermanent g tomikOrzhovLawmage opp opp else g
  skipToPending (passBoth (skipTo g .beginningOfCombat 80)) .declareAttackers 80

#guard
  let g := attackingPlaneswalkerSetup false
  let ajani := namedPermanent g "Ajani Resolute"
  let g := mustApply g me (.declareAttackers #[(namedPermanent g "Hill Giant").id] none #[] #[some ajani.id])
  let g := settle (skipTo (skipToPending g .declareBlockers 80 |> fun g =>
    mustApply g opp (.declareBlockers #[])) .postcombatMain 80)
  loyaltyOf g "Ajani Resolute" == 2 && life g opp == 20

#guard
  let g := attackingPlaneswalkerSetup true
  let ajani := namedPermanent g "Ajani Resolute"
  let both := #[(namedPermanent g "Grizzly Bears").id, (namedPermanent g "Hill Giant").id]
  (g.apply me (.declareAttackers both none #[] #[some ajani.id, some ajani.id])).toOption.isNone &&
    (g.apply me (.declareAttackers both none #[] #[some ajani.id, none])).toOption.isSome &&
    ((attackingPlaneswalkerSetup false).apply me
      (.declareAttackers both none #[] #[some ajani.id, some ajani.id])).toOption.isSome

/- Gideon the Oathless: Ward—Discard a card. -/
#guard
  let g := addPermanent afterDraw gideonTheOathless me me
  let g := mustApply g me .pass
  let g := castFra g shock [tgt g "Gideon the Oathless"] opp
  let g := mustApply (mustApply g opp .pass) me .pass
  match g.pending with
  | .payWard q _ cost _ => q == opp && cost == CostSpec.discardCard
  | _ => false

/-! ## Prowess and Lotus tokens -/

/- Prowess triggers for each noncreature spell you cast; Ruric Thar,
Biomagus has two instances (CR 702.108b). -/
#guard
  let g := addPermanent afterDraw ruricTharBiomagus me me
  let g := settle (castFra g shock [.target (.player opp)])
  power g "Ruric Thar, Biomagus" == 6 && toughness g "Ruric Thar, Biomagus" == 8
#guard
  let g := addPermanent afterDraw tomikIzzetSparkmage me me
  let g := settle (castFra g shock [.target (.player opp)])
  let pumped := power g "Tomik, Izzet Sparkmage" == 2
  let g := settle (castFra g grizzlyBears)
  pumped && power g "Tomik, Izzet Sparkmage" == 2

/- A Lotus token from Kwia Vigorbloom taps and is sacrificed for three mana
of one color. -/
#guard
  let g := addPermanent afterDraw kwiaVigorbloom me me
  let g := settle (g.gainLife me 1)
  onBattlefield g "Lotus"
#guard
  let g := afterDraw.createKindTokens me .lotus 1
  let g := mustApply g me (.tapForMana (namedPermanent g "Lotus").id (.colored .green))
  (g.player me).manaPool.green == 3 && !onBattlefield g "Lotus"


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (729, "while casting Emrakul from exile"),
  (730, "continue to have this ability"),
  (834, "attacking any planeswalker")
] == none

end Mtg.Engine.FraCardTests3
end

/-! ## Consolidated from `TmcOracleTests.lean` -/

section
-- Merged from TmcOracleTests.lean
/-!
# Teenage Mutant Ninja Turtles Commander (TMC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Teenage Mutant
Ninja Turtles Commander* (TMC) is recorded in `uniqueOracleRulings`. Full TMC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TMC rulings live in `Mtg.Engine.TmcOracleTests2`,
`Mtg.Engine.TmcOracleTests3`, and
`Mtg.Engine.Tests.TeenageMutantNinjaTurtlesCommander`.
-/

namespace Mtg.Engine.TmcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14365
#guard uniqueTmcOracleRulingCount == 155
#guard uniqueTmcOracleRulings.all (fun r => (tmcRuling r.id).id == r.id)
#guard uniqueTmcOracleRulings.all (fun r => r.sets.any (· == "tmc"))
#guard (uniqueTmcOracleRulings.filter (fun r => r.id ≥ 4032)).size == 87

end Mtg.Engine.TmcRulingTests.Part1

-- Merged from TmcOracleTests2.lean
/-
# Engine behavior for Teenage Mutant Ninja Turtles Commander (TMC) judge rulings (part 2)

Live `Game` checks for official Gatherer TMC Oracle rulings (`4032–4075` and
shared rulings):
- `April O'Neil, Human Element` (`4032`): cast trigger resolves before the
  triggering spell, even if countered.
- `Partner—Character select` (`4033–4036`): two-commander start (98-card
  library), combined color identity (including `Leonardo, the Balance`'s WUBRG
  activated ability), losing partner mid-game, and disallowing mixing with other
  partner variants.
- `Arcade Cabinet` (`4037`): counter doubling interacts with counter-modifying
  replacements (`High Score`).
- `Bebop, Skull & Crossbones` & `Rocksteady, Mutant Marauder` (`4038–4045`,
  `4094`, `1969`): `Partner with` ETB search trigger (including targeting an
  opponent and Commander library search), mutual deck-construction pairing,
  separate per-commander tax (CR 903.8), and Bebop's resolution-time X draw &
  life loss.
- `Big Mother Mouser` (`4046`): LKI `+1/+1` counters before SBA 704.5q `-1 / -1`
  counter annihilation when dying.
- `Casey & Raph, Hotheads` (`4047–4048`): distinct-player modal targeting,
  `X = 0` when casting without paying mana cost, and timing rules for playing
  exiled lands until that player's next end step.
- `Casey Jones, Asphalt Hooligan` (`4049`): doubling power adds `+X/+0` at
  resolution, and any player may activate `{4}`.
- `City of Brass` (`4050–4052`): damage trigger on tap during casting, instant
  response before damage trigger resolves, and triggering on any tap effect.
- `Commander's Plate` (`4053–4055`): no commander grants no protection, two
  commanders use combined color identity, colorless commander grants protection
  from all five colors.
- `Corpsejack Menace` (`4056–4057`): doubles ETB `+1/+1` counters and stacks
  multiplicatively (`4x` with two copies).
- `Dimension X Pizzasaur` (`4058`): reflexive `"When you do"` trigger chooses
  target only after counters are placed.
- `Donatello, the Brains` (`4059–4060`): one extra Mutagen token per
  token-creation event with shared riders, and applying to opponent-controlled
  effects that have you create tokens.
- `Endless Foot Assault` (`4061–4062`, `1535`): Squad copies, tokens entering
  attacking don't fire attack triggers, and multiplayer triggers create a Ninja
  for every opponent.
- `Fast Forward` (`4063`), `Food Chain` (`4064–4065`), `Foot Chopper` (`4066`),
  `Here Comes a New Hero!` (`4067–4070`), `Heroes in a Half Shell` (`4071`),
  `Hidden Hideout` (`4072–4074`), and `High Score` (`4075`).
-/

namespace Mtg.Engine.TmcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def commanderTmcMain (cmds0 cmds1 : Array CardDef) (deckSize : Nat := 40) : Game :=
  let deck := Array.replicate deckSize mountain
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck, commanders := cmds0, hasCommander := !cmds0.isEmpty },
      { name := "P1", deck, commanders := cmds1, hasCommander := !cmds1.isEmpty }
    ]
    format := .limited
    seed := 20261210
    startingPlayer := some 0
  }
  let g :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 80
    | .error e => panic! e
  emptyHand (emptyHand g ⟨0⟩) ⟨1⟩

private def threePlayerTmcMain : Game :=
  let deck := Array.replicate 40 mountain
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck },
      { name := "P1", deck },
      { name := "P2", deck }
    ]
    format := .limited
    seed := 20261210
    startingPlayer := some 0
  }
  let g :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 80
    | .error e => panic! e
  emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩

private def advanceToCombatUnblocked (g : Game) (attackers : Array String) : Game :=
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers (attackers.map (fun n => (namedPermanent g n).id)))
  let g := skipToPending g .declareBlockers 80
  mustApply g ⟨1⟩ (.declareBlockers #[])

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def colorlessLegend : CardDef :=
  fromOracle [
    "Silent Construct",
    "{3}",
    "Legendary Artifact Creature — Construct",
    "3/3"
  ]

private def foodTok : CardDef :=
  card "Food" #[.artifact] (subtypes := #[.food]) (isToken := true)

private def colorDummy (nm : String) (col : Color) : CardDef :=
  card nm #[.creature] (manaCost := ManaCost.ofColor col) (power := some 1) (toughness := some 1)

/-! ## 4032 — `April O'Neil, Human Element` (cast trigger resolves before spell, even if countered) -/

#guard
  let g0 := addPermanent
    (withBlueMana (withRedMana (addToHand (addToHand tmcMain shock ⟨0⟩) negate ⟨1⟩) ⟨0⟩ 2) ⟨1⟩ 3)
    aprilOneilHumanElement ⟨0⟩ ⟨0⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  -- Cast trigger is above Shock on the stack
  let triggerOnTop := g1.stack.size == 2
  -- Player 0 passes; Player 1 counters Shock with Negate before April's trigger resolves
  let g2 := mustApply g1 ⟨0⟩ .pass
  let neg := handCardNamed g2 ⟨1⟩ "Negate"
  let shStackId := (g2.stack.find? (fun e => (g2.object! e.objectId).name == "Shock")).get!.objectId
  let g3 := mustApply (proposeTargeted g2 ⟨1⟩ neg.id (.card shStackId)) ⟨1⟩ .pay
  let g4 := Idle.settle g3 40
  -- Shock was countered (life still 20), yet April's trigger still created a Mutagen token
  -- (and opponent's Negate triggered April a second time, for 2 Mutagen tokens total)!
  triggerOnTop && life g4 ⟨1⟩ == 20 && creaturesNamed g4 "Mutagen" == 2

/-! ## 4033–4036 — `Partner—Character select` (command zone start, color identity, mid-game loss, no mixing) -/

#guard
  -- 4033: Two commanders start in the command zone with a 98-card library (after drawing 7 = 91 in library)
  let deck98 := Array.replicate 98 island
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck := deck98, commanders := #[donatelloTheBrains, splinterTheMentor], hasCommander := true },
      { name := "P1", deck := Array.replicate 99 mountain, commanders := #[raphaelTheMuscle], hasCommander := true }
    ]
    format := .limited
    seed := 20261210
    startingPlayer := some 0
  }
  let g := match Start.start cfg with | .ok g => g | .error e => panic! e
  let cmdObjs := g.objects.filter (fun o => o.zone == .command && o.owner == ⟨0⟩)
  let p0Total := (g.player ⟨0⟩).library.size + (g.player ⟨0⟩).hand.size
  cmdObjs.size == 2 && p0Total == 98

#guard
  -- 4034 & 4036: Deck construction validation for Partner—Character select
  let ubOk := (validateCommanderDeck #[donatelloTheBrains, splinterTheMentor]
    (Array.replicate 49 island ++ Array.replicate 49 swamp)).isOk
  let ubRejectsRed := isErr (validateCommanderDeck #[donatelloTheBrains, splinterTheMentor]
    (#[mountain] ++ Array.replicate 97 island))
  let leoWubrgOk := (validateCommanderDeck #[leonardoTheBalance, aprilOneilLiveOnTheScene]
    (#[plains, island, swamp, mountain, forest] ++ Array.replicate 93 plains)).isOk
  -- 4036: Cannot mix Partner—Character select with plain Partner or Partner with
  let mixPlainRejected := isErr (validateCommanderDeck #[donatelloTheBrains, dargoTheShipwrecker]
    (Array.replicate 98 island))
  let mixWithRejected := isErr (validateCommanderDeck #[donatelloTheBrains, bebopSkullAndCrossbones]
    (Array.replicate 98 island))
  ubOk && ubRejectsRed && leoWubrgOk && mixPlainRejected && mixWithRejected

#guard
  -- 4035: Losing abilities during the game doesn't stop a commander from being your commander
  let g0 := commanderTmcMain #[donatelloTheBrains, splinterTheMentor] #[raphaelTheMuscle]
  let g1 := everyColor g0 ⟨0⟩ 6
  let don := (g1.objects.find? (fun o => o.zone == .command && o.name == "Donatello, the Brains")).get!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast don.id)) ⟨0⟩ .pay) 40
  let donBf := namedPermanent g2 "Donatello, the Brains"
  let g3 := g2.createEffect (.layered (.objects #[donBf.id]) (.abilities {} .all) .indefinite)
  let donAfter := namedPermanent g3 "Donatello, the Brains"
  donAfter.isCommander &&
    !g3.hasKeyword donAfter (fun | .partnerLabel "Character select" => true | _ => false)

/-! ## 4037 — `Arcade Cabinet` (counter doubling interacts with `High Score`) -/

#guard
  -- Arcade Cabinet doubles 2 +1/+1 counters on Grizzly Bears (puts 2 more) ->
  -- with High Score on the battlefield, putting 2 counters becomes 2 + 1 = 3, for 5 total!
  let g0 := addPermanent (addPermanent
    (withGreenMana tmcMain ⟨0⟩ 4) arcadeCabinet ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := addPermanent (plusOnes g0 "Grizzly Bears" 2) highScore ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g1 foodTok ⟨0⟩ ⟨0⟩
  let cab := namedPermanent g2 "Arcade Cabinet"
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.activate cab.id 0)) ⟨0⟩ (.target (.permanent bears.id))
  let g4 := mustApply g3 ⟨0⟩ .pay
  let g5 := match g4.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[(namedPermanent g4 "Food").id])) 40
    | _ => Idle.settle g4 40
  counters g5 "Grizzly Bears" == 5

/-! ## 4038–4045, 4094, 1969 — `Bebop, Skull & Crossbones` & `Rocksteady, Mutant Marauder` -/

#guard
  -- 4039, 4042, 4045: Partner with deck validation (BG legal; red rejected; wrong partner rejected)
  let bgOk := (validateCommanderDeck #[bebopSkullAndCrossbones, rocksteadyMutantMarauder]
    (Array.replicate 49 swamp ++ Array.replicate 49 forest)).isOk
  let bgRejectsRed := isErr (validateCommanderDeck #[bebopSkullAndCrossbones, rocksteadyMutantMarauder]
    (#[mountain] ++ Array.replicate 97 swamp))
  let wrongPartner := isErr (validateCommanderDeck #[bebopSkullAndCrossbones, dargoTheShipwrecker]
    (Array.replicate 98 swamp))
  bgOk && bgRejectsRed && wrongPartner

#guard
  -- 4038, 4040, 4043: Bebop enters -> Partner with trigger targets opponent (who has Rocksteady in library)
  -- and puts Rocksteady into opponent's hand!
  let g0 := addToLibraryTop (withBlackMana (addToHand tmcMain bebopSkullAndCrossbones ⟨0⟩) ⟨0⟩ 4)
    rocksteadyMutantMarauder ⟨1⟩
  let bebop := handCardNamed g0 ⟨0⟩ "Bebop, Skull & Crossbones"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast bebop.id)) ⟨0⟩ .pay)
  -- Trigger asks for target player -> target opponent (⟨1⟩)
  let g2 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := passBoth g2
  -- Opponent accepts optional search & chooses Rocksteady from library
  let g4 := match g3.pending with
    | .resolutionChoice ⟨1⟩ _ => mustApply g3 ⟨1⟩ .accept
    | _ => g3
  let rockLib := (g4.objects.find? (fun o => o.zone == .library ⟨1⟩ && o.name == "Rocksteady, Mutant Marauder")).get!
  let g5 := match g4.pending with
    | .resolutionChoice ⟨1⟩ _ => Idle.settle (mustApply g4 ⟨1⟩ (.choosePermanents #[rockLib.id])) 40
    | _ => Idle.settle g4 40
  inHand g5 ⟨1⟩ "Rocksteady, Mutant Marauder"

#guard
  -- 4041 & 1969: Independent per-commander tax (CR 903.8)
  -- Cast Bebop from command zone ({1}{B}), kill Bebop back to command zone ->
  -- Recasting Bebop costs {3}{B} (tax +2), while casting Rocksteady for the first time costs only {2}{G} (tax 0)!
  let g0 := commanderTmcMain #[bebopSkullAndCrossbones, rocksteadyMutantMarauder] #[raphaelTheMuscle]
  let g1 := withBlackMana (withGreenMana (withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 3) ⟨0⟩ 2
  let bebopCmd := (g1.objects.find? (fun o => o.zone == .command && o.name == "Bebop, Skull & Crossbones")).get!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bebopCmd.id)) ⟨0⟩ .pay) 40
  -- Kill Bebop with Shock, then return Bebop to the command zone (testing independent per-commander tax CR 903.8)
  let bebopBf := namedPermanent g2 "Bebop, Skull & Crossbones"
  let sh := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ sh.id (.permanent bebopBf.id)) ⟨0⟩ .pay) 40
  let bebopGy := namedGraveyardCard g3 ⟨0⟩ "Bebop, Skull & Crossbones"
  let g4 := (g3.move bebopGy.id .command none).1
  let bebopBackInCmd := g4.objects.any (fun o => o.zone == .command && o.name == "Bebop, Skull & Crossbones")
  -- Rocksteady casts for just {2}{G} (3 mana total, NO commander tax from Bebop!)
  let rockCmd := (g4.objects.find? (fun o => o.zone == .command && o.name == "Rocksteady, Mutant Marauder")).get!
  let rockCostNoTax := (g4.playManaCost rockCmd rockCmd.printed).manaValue == 3
  let bebopCmd2 := (g4.objects.find? (fun o => o.zone == .command && o.name == "Bebop, Skull & Crossbones")).get!
  let bebopCostWithTax := (g4.playManaCost bebopCmd2 bebopCmd2.printed).manaValue == 4
  let g5 := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.cast rockCmd.id)) ⟨0⟩ .pay) 40
  bebopBackInCmd && rockCostNoTax && bebopCostWithTax && onBattlefield g5 "Rocksteady, Mutant Marauder"

#guard
  -- 4044: Bebop combat damage trigger calculates X once at resolution (2 counters -> draw 2, lose 2 life)
  let g0 := addPermanent tmcMain bebopSkullAndCrossbones ⟨0⟩ ⟨0⟩
  let g1 := plusOnes g0 "Bebop, Skull & Crossbones" 2
  let gDB := advanceToCombatUnblocked g1 #["Bebop, Skull & Crossbones"]
  let gDmg := passBoth (passBoth gDB)
  let gRes := match gDmg.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply gDmg ⟨0⟩ .accept) 40
    | _ => Idle.settle gDmg 40
  handSize gRes ⟨0⟩ == 2 && life gRes ⟨0⟩ == 18 && life gRes ⟨1⟩ == 16

/-! ## 4046 — `Big Mother Mouser` (LKI `+1/+1` counters before SBA 704.5q `-1 / -1` annihilation) -/

#guard
  -- Big Mother Mouser has 3 +1/+1 counters -> gets 4 -1/-1 counters simultaneously -> dies at 0 toughness ->
  -- LKI still saw 3 +1/+1 counters before 704.5q annihilation -> creates 3 Robot tokens!
  let g0 := addPermanent tmcMain bigMotherMouser ⟨0⟩ ⟨0⟩
  let g1 := plusOnes g0 "Big Mother Mouser" 3
  let mouser := namedPermanent g1 "Big Mother Mouser"
  let g2 := Idle.settle ((g1.recordPutCounters mouser.id .minusOneMinusOne 4).receivePriority ⟨0⟩) 40
  !onBattlefield g2 "Big Mother Mouser" && creaturesNamed g2 "Robot" == 3

/-! ## 4047–4048 — `Casey & Raph, Hotheads` (distinct targets, X=0 free cast, land timing until next end step) -/

#guard
  -- Distinct-player modal check + mode 1 exiles Mountain (playable on P0's main phase) + mode 2 gives P1 2 Treasures
  let g0 := addToLibraryTop (withRedMana (addToHand tmcMain caseyAndRaphHotheads ⟨0⟩) ⟨0⟩ 5) mountain ⟨0⟩
  let cr := handCardNamed g0 ⟨0⟩ "Casey & Raph, Hotheads"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ .pay)
  -- Choose both modes (0 then 1)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)
  -- Targeting same player twice must be rejected!
  let samePlayerRejected := isErr ((g2.apply ⟨0⟩ (.target (.player ⟨0⟩))).bind (fun gx => gx.apply ⟨0⟩ (.target (.player ⟨0⟩))))
  -- Target P0 for mode 1 (exile Mountain) and P1 for mode 2 (2 Treasures)
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let p1Treasures := (g3.permanentsOf ⟨1⟩).filter (·.name == "Treasure") |>.size
  let mEx := (g3.objects.find? (fun o => o.zone == .exile && o.name == "Mountain")).get!
  -- 4048: P0 can play the exiled Mountain during their main phase, but NOT if land play already used
  let blockedIfLandPlayed := isErr ((g3.recordLandPlayed ⟨0⟩).apply ⟨0⟩ (.playLand mEx.id))
  let g4 := mustApply g3 ⟨0⟩ (.playLand mEx.id)
  samePlayerRejected && p1Treasures == 2 && blockedIfLandPlayed && onBattlefield g4 "Mountain"

#guard
  -- 4047: Casting an {X} spell (`Here Comes a New Hero!`) from Casey & Raph exile without paying mana cost forces X = 0
  let g0 := addToLibraryTop (withRedMana (addToHand tmcMain caseyAndRaphHotheads ⟨0⟩) ⟨0⟩ 5)
    hereComesANewHero ⟨0⟩
  let cr := handCardNamed g0 ⟨0⟩ "Casey & Raph, Hotheads"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ .pay)
  -- Choose only mode 0 (then decline choosing a second mode)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .decline
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))) 40
  let hc := (g3.objects.find? (fun o => o.zone == .exile && o.name == "Here Comes a New Hero!")).get!
  let g4 := mustApply g3 ⟨0⟩ (.cast hc.id)
  -- Casting without paying mana cost locks X = 0 (cannot announce X = 2!)
  let xNonzeroRejected := isErr (g4.apply ⟨0⟩ (.chooseX 2))
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .decline
  let g5b := match g5.pending with
    | .activateManaAbilities ⟨0⟩ => mustApply g5 ⟨0⟩ .pay
    | _ => g5
  let g6 := Idle.settle g5b 40
  xNonzeroRejected && handSize g6 ⟨0⟩ == 0 && inGraveyard g6 ⟨0⟩ "Here Comes a New Hero!"

/-! ## 4049 — `Casey Jones, Asphalt Hooligan` (double power = +X/+0 at resolution; any player may activate) -/

#guard
  -- Opponent (player 1!) activates Casey Jones's {4} ability -> Casey Jones goes from 2/2 to 4/2
  let g0 := addPermanent (withRedMana tmcMain ⟨1⟩ 4) caseyJonesAsphaltHooligan ⟨0⟩ ⟨0⟩
  let g1 := mustApply g0 ⟨0⟩ .pass
  let cj := namedPermanent g1 "Casey Jones, Asphalt Hooligan"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨1⟩ (.activate cj.id 0)) ⟨1⟩ .pay) 40
  g2.power (namedPermanent g2 "Casey Jones, Asphalt Hooligan") == 4

/-! ## 4050–4052 — `City of Brass` (tap trigger on mana ability, instant response, any tap effect) -/

#guard
  -- 4051: Tap City of Brass for {R} -> trigger goes on stack -> respond with Shock using that {R} ->
  -- Shock resolves BEFORE City of Brass deals 1 damage to you!
  let g0 := addPermanent (addToHand tmcMain shock ⟨0⟩) cityOfBrass ⟨0⟩ ⟨0⟩
  let cob := namedPermanent g0 "City of Brass"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana cob.id (.colored .red))
  let trigStacked := g1.stack.size == 1 && life g1 ⟨0⟩ == 20
  let sh := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := mustApply (proposeTargeted g1 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  -- Resolve Shock first (top of stack): opp drops to 18 while P0 is still at 20!
  let g3 := passBoth g2
  let shockFirst := life g3 ⟨1⟩ == 18 && life g3 ⟨0⟩ == 20 && g3.stack.size == 1
  let g4 := Idle.settle g3 40
  trigStacked && shockFirst && life g4 ⟨0⟩ == 19

#guard
  -- 4052: Tapping City of Brass via another effect (becomeTapped) still triggers damage!
  let g0 := addPermanent tmcMain cityOfBrass ⟨0⟩ ⟨0⟩
  let cob := namedPermanent g0 "City of Brass"
  let g1 := Idle.settle ((g0.becomeTapped cob).receivePriority ⟨0⟩) 40
  life g1 ⟨0⟩ == 19

/-! ## 4053–4055 — `Commander's Plate` (no commander, two commanders, colorless commander) -/

#guard
  -- 4053: No commander -> +3/+3, NO protection from red (Shock legally targets it)
  let g0 := addPermanent (addPermanent (withRedMana (addToHand tmcMain shock ⟨1⟩) ⟨1⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) commandersPlate ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let plate := namedPermanent g0 "Commander's Plate"
  let g1 := g0.attachSourceTo plate bears
  let buffed := g1.power (namedPermanent g1 "Grizzly Bears") == 5 &&
    g1.toughness (namedPermanent g1 "Grizzly Bears") == 5
  let g2 := mustApply g1 ⟨0⟩ .pass
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let shockAllowed := !isErr ((g2.apply ⟨1⟩ (.cast sh.id)).bind (fun gx => gx.apply ⟨1⟩ (.target (.permanent bears.id))))
  buffed && shockAllowed

#guard
  -- 4054: Two commanders (Donatello U + Splinter B -> UB) -> protection from W, R, G (not U or B)
  let g0 := commanderTmcMain #[donatelloTheBrains, splinterTheMentor] #[raphaelTheMuscle]
  let g1 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g0
    grizzlyBears ⟨0⟩ ⟨0⟩) commandersPlate ⟨0⟩ ⟨0⟩)
    (colorDummy "WhiteSrc" .white) ⟨1⟩ ⟨1⟩) (colorDummy "BlueSrc" .blue) ⟨1⟩ ⟨1⟩)
    (colorDummy "BlackSrc" .black) ⟨1⟩ ⟨1⟩) (colorDummy "RedSrc" .red) ⟨1⟩ ⟨1⟩)
    (colorDummy "GreenSrc" .green) ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g1 "Grizzly Bears"
  let plate := namedPermanent g1 "Commander's Plate"
  let g2 := g1.attachSourceTo plate bears
  let bearsAfter := namedPermanent g2 "Grizzly Bears"
  g2.protectedFrom bearsAfter (namedPermanent g2 "WhiteSrc") &&
    g2.protectedFrom bearsAfter (namedPermanent g2 "RedSrc") &&
    g2.protectedFrom bearsAfter (namedPermanent g2 "GreenSrc") &&
    !g2.protectedFrom bearsAfter (namedPermanent g2 "BlueSrc") &&
    !g2.protectedFrom bearsAfter (namedPermanent g2 "BlackSrc")

#guard
  -- 4055: Colorless commander -> protection from ALL 5 colors!
  let g0 := commanderTmcMain #[colorlessLegend] #[raphaelTheMuscle]
  let g1 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g0
    grizzlyBears ⟨0⟩ ⟨0⟩) commandersPlate ⟨0⟩ ⟨0⟩)
    (colorDummy "WhiteSrc" .white) ⟨1⟩ ⟨1⟩) (colorDummy "BlueSrc" .blue) ⟨1⟩ ⟨1⟩)
    (colorDummy "BlackSrc" .black) ⟨1⟩ ⟨1⟩) (colorDummy "RedSrc" .red) ⟨1⟩ ⟨1⟩)
    (colorDummy "GreenSrc" .green) ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g1 "Grizzly Bears"
  let plate := namedPermanent g1 "Commander's Plate"
  let g2 := g1.attachSourceTo plate bears
  let bearsAfter := namedPermanent g2 "Grizzly Bears"
  ["WhiteSrc", "BlueSrc", "BlackSrc", "RedSrc", "GreenSrc"].all fun nm =>
    g2.protectedFrom bearsAfter (namedPermanent g2 nm)

/-! ## 4056–4057 — `Corpsejack Menace` (doubles ETB `+1/+1` counters; stacks multiplicatively) -/

#guard
  -- One Corpsejack Menace: Big Mother Mouser (2 counters) enters with 4!
  let g0 := addPermanent (withGreenMana (addToHand tmcMain bigMotherMouser ⟨0⟩) ⟨0⟩ 4)
    corpsejackMenace ⟨0⟩ ⟨0⟩
  let m1 := handCardNamed g0 ⟨0⟩ "Big Mother Mouser"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast m1.id)) ⟨0⟩ .pay) 40
  let oneDoubles := counters g1 "Big Mother Mouser" == 4
  -- Two Corpsejack Menaces: another Big Mother Mouser enters with 2 * 2 * 2 = 8!
  let g2 := addPermanent (withGreenMana (addToHand g1 bigMotherMouser ⟨0⟩) ⟨0⟩ 4)
    corpsejackMenace ⟨0⟩ ⟨0⟩
  let m2 := handCardNamed g2 ⟨0⟩ "Big Mother Mouser"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast m2.id)) ⟨0⟩ .pay) 40
  let mousers := g3.battlefield.filter (·.name == "Big Mother Mouser")
  let has8 := mousers.any (·.status.plusOnePlusOne == 8)
  oneDoubles && has8

/-! ## 4058 — `Dimension X Pizzasaur` (reflexive `"When you do"` trigger chooses target after counters) -/

#guard
  -- Cast Dimension X Pizzasaur: ETB targets itself (+2/+2 counters -> 2 counters among permanents you control) ->
  -- reflexive trigger goes on stack and destroys opponent's Grizzly Bears (MV 2 ≤ 2)!
  let g0 := addPermanent (withBlackMana (addToHand tmcMain dimensionXPizzasaur ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let dp := handCardNamed g0 ⟨0⟩ "Dimension X Pizzasaur"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast dp.id)) ⟨0⟩ .pay)
  let dpBf := namedPermanent g1 "Dimension X Pizzasaur"
  let g2 := passBoth (mustApply g1 ⟨0⟩ (.target (.permanent dpBf.id)))
  -- Now reflexive trigger asks for up to one target creature with MV ≤ 2 -> choose opponent's Grizzly Bears!
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.targets #[.permanent bears.id])) 40
  counters g3 "Dimension X Pizzasaur" == 2 && !onBattlefield g3 "Grizzly Bears"

/-! ## 4059–4060 — `Donatello, the Brains` (1 extra Mutagen per event + riders + opponent's effect) -/

#guard
  -- 4059: Casey & Raph mode 2 creates 2 Treasures -> Donatello adds ONE Mutagen (not 2!)
  let g0 := addPermanent (withRedMana (addToHand tmcMain caseyAndRaphHotheads ⟨0⟩) ⟨0⟩ 5)
    donatelloTheBrains ⟨0⟩ ⟨0⟩
  let cr := handCardNamed g0 ⟨0⟩ "Casey & Raph, Hotheads"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cr.id)) ⟨0⟩ .pay)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .decline
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))) 40
  creaturesNamed g3 "Treasure" == 2 && creaturesNamed g3 "Mutagen" == 1

#guard
  -- 4060: Opponent casts Splinter & Leo choosing mode 1 targeting player 0 -> player 0 creates
  -- the 2/2 Mutant token AND Donatello adds a Mutagen token even though opponent controlled the trigger!
  let g0 := addPermanent (addToHand tmcMain splinterAndLeoFatherAndSon ⟨1⟩)
    donatelloTheBrains ⟨0⟩ ⟨0⟩
  let gP1 := withWhiteMana (skipTo (passBoth g0) .precombatMain 160) ⟨1⟩ 3
  let sl := handCardNamed gP1 ⟨1⟩ "Splinter & Leo, Father & Son"
  let g2 := passBoth (mustApply (mustApply gP1 ⟨1⟩ (.cast sl.id)) ⟨1⟩ .pay)
  let g3 := mustApply (mustApply g2 ⟨1⟩ (.chooseMode 0)) ⟨1⟩ .decline
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ (.target (.player ⟨0⟩))) 40
  let p0Mutants := (g4.permanentsOf ⟨0⟩).filter (·.name == "Mutant") |>.size
  let p0Mutagens := (g4.permanentsOf ⟨0⟩).filter (·.name == "Mutagen") |>.size
  p0Mutants == 1 && p0Mutagens == 1

/-! ## 4061–4062, 1535 — `Endless Foot Assault` (Squad copies, entering attacking no attack trigger, multiplayer) -/

#guard
  -- 4062: In a 3-player game, attacking only P1 creates a tapped & attacking Ninja for BOTH P1 and P2!
  let g0 := addPermanent (addPermanent threePlayerTmcMain endlessFootAssault ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let gC := skipToPending g0 .declareAttackers 80
  let bears := namedPermanent gC "Grizzly Bears"
  let gAtt := Idle.settle (mustApply gC ⟨0⟩ (.declareAttackers #[bears.id] (each := #[some ⟨1⟩]))) 40
  let ninjas := gAtt.battlefield.filter (·.name == "Ninja")
  let attackingP1 := ninjas.any (fun n => n.status.attacking && n.status.attackingTarget == some (.player ⟨1⟩) && n.status.tapped)
  let attackingP2 := ninjas.any (fun n => n.status.attacking && n.status.attackingTarget == some (.player ⟨2⟩) && n.status.tapped)
  ninjas.size == 2 && attackingP1 && attackingP2

/-! ## 4063 — `Fast Forward` (cost reduction per opponent attacked, MV stays 5, goads opponent creatures) -/

#guard
  -- Attack opponent with Grizzly Bears, then in postcombat main cast Fast Forward for {3}{R} (4 mana, MV still 5)
  let g0 := addPermanent (addPermanent (addToHand tmcMain fastForward ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let gDB := advanceToCombatUnblocked g0 #["Grizzly Bears"]
  let gPost := withRedMana (skipTo (passBoth gDB) .postcombatMain 80) ⟨0⟩ 4
  let ff := handCardNamed gPost ⟨0⟩ "Fast Forward"
  let g1 := mustApply (mustApply gPost ⟨0⟩ (.cast ff.id)) ⟨0⟩ .pay
  let mvOnStack := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 5
  let g2 := Idle.settle g1 40
  let giant := namedPermanent g2 "Hill Giant"
  mvOnStack && !giant.status.goadedBy.isEmpty

/-! ## 4064–4065 — `Food Chain` (creature-only mana, pays kicker/squad, not activated abilities) -/

#guard
  -- Exile Hill Giant (MV 4) to Food Chain -> adds 5 mana of chosen color (green) restricted to creature spells!
  -- Can cast Acidic Slime ({3}{G}{G} = 5), CANNOT cast Shock (instant)!
  let g0 := addPermanent (addPermanent (addToHand tmcMain acidicSlime ⟨0⟩)
    foodChain ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let fc := namedPermanent g0 "Food Chain"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility fc.id 0 (Array.replicate 5 (.colored .green)) #[giant.id])
  let exiledGiant := inExile g1 "Hill Giant"
  let pool5 := (g1.player ⟨0⟩).manaPool.total == 5
  -- Cannot spend Food Chain mana on Shock (instant, noncreature) even if red
  let gRed := addPermanent (addPermanent (addToHand tmcMain shock ⟨0⟩) foodChain ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let fcR := namedPermanent gRed "Food Chain"
  let bR := namedPermanent gRed "Grizzly Bears"
  let gR1 := mustApply gRed ⟨0⟩ (.activateManaAbility fcR.id 0 (Array.replicate 3 (.colored .red)) #[bR.id])
  let sh := handCardNamed gR1 ⟨0⟩ "Shock"
  let shockBlocked := match (proposeTargeted gR1 ⟨0⟩ sh.id (.player ⟨1⟩)).apply ⟨0⟩ .pay with
    | .error _ => true
    | .ok gx => gx.stack.isEmpty && inHand gx ⟨0⟩ "Shock"
  -- CAN spend the 5 green Food Chain mana to cast Acidic Slime ({3}{G}{G})!
  let slime := handCardNamed g1 ⟨0⟩ "Acidic Slime"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast slime.id)) ⟨0⟩ .pay) 40
  exiledGiant && pool5 && shockBlocked && onBattlefield g2 "Acidic Slime"

/-! ## 4066 — `Foot Chopper` (LKI power on sacrifice draws cards) -/

#guard
  -- Foot Chopper ETB creates 1/1 Ninja and attaches (giving flying); put 2 +1/+1 counters on it (3/3),
  -- deal combat damage, choose to sacrifice -> draws 3 cards using LKI power 3!
  let g0 := withBlackMana (addToHand tmcMain footChopper ⟨0⟩) ⟨0⟩ 2
  let fc := handCardNamed g0 ⟨0⟩ "Foot Chopper"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast fc.id)) ⟨0⟩ .pay) 40
  let ninjaAttached := onBattlefield g1 "Ninja" && g1.hasSimpleKeyword (namedPermanent g1 "Ninja") .flying
  let g2 := plusOnes g1 "Ninja" 2
  let nj := namedPermanent g2 "Ninja"
  let g3 := g2.createEffect (.keywordsUntilEot nj.id #[.simple .haste])
  let gDB := advanceToCombatUnblocked g3 #["Ninja"]
  let gDmg := passBoth (passBoth gDB)
  let gRes := match gDmg.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply gDmg ⟨0⟩ .accept) 40
    | _ => Idle.settle gDmg 40
  ninjaAttached && !onBattlefield gRes "Ninja" && handSize gRes ⟨0⟩ == 3

/-! ## 4067–4070 — `Here Comes a New Hero!` (X=0 MV on battlefield, copies printed values & ETB triggers, not counters) -/

#guard
  -- Voracious Hydra ({X}{G}{G}) has MV 2 on the battlefield even with 4 +1/+1 counters!
  -- Cast Here Comes a New Hero! with X = 2 targeting P0 and Voracious Hydra ->
  -- P0 draws 2 cards, and token copy of Voracious Hydra enters with 0 counters (not 4!) and isn't tapped!
  let g0 := addPermanent (withBlueMana (addToHand tmcMain hereComesANewHero ⟨0⟩) ⟨0⟩ 6)
    voraciousHydra ⟨0⟩ ⟨0⟩
  let vh := namedPermanent g0 "Voracious Hydra"
  let g1 := setTapped (plusOnes g0 "Voracious Hydra" 4) vh.id true
  let hc := handCardNamed g1 ⟨0⟩ "Here Comes a New Hero!"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast hc.id)) ⟨0⟩ (.chooseX 2)
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.targets #[.permanent vh.id])
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 40
  let copies := g4.battlefield.filter (fun o => o.name == "Voracious Hydra" && o.printed.isToken)
  handSize g4 ⟨0⟩ == 2 && copies.size == 1 && copies[0]!.status.plusOnePlusOne == 0 && !copies[0]!.status.tapped

/-! ## 4071 — `Heroes in a Half Shell` (separate trigger per player dealt combat damage) -/

#guard
  -- 3-player game: Heroes in a Half Shell attacks P1, Leonardo attacks P2 -> triggers TWICE,
  -- putting 1 +1/+1 counter on each and drawing 2 cards!
  let g0 := addPermanent (addPermanent threePlayerTmcMain heroesInAHalfShell ⟨0⟩ ⟨0⟩)
    leonardoTheBalance ⟨0⟩ ⟨0⟩
  let gC := skipToPending g0 .declareAttackers 80
  let hhs := namedPermanent gC "Heroes in a Half Shell"
  let leo := namedPermanent gC "Leonardo, the Balance"
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[hhs.id, leo.id] (each := #[some ⟨1⟩, some ⟨2⟩]))
  let gDB1 := mustApply (skipToPending gAtt .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gDB2 := mustApply (skipToPending gDB1 .declareBlockers 80) ⟨2⟩ (.declareBlockers #[])
  let gRes := Idle.settle (skipTo gDB2 .postcombatMain 120) 60
  counters gRes "Heroes in a Half Shell" == 1 && counters gRes "Leonardo, the Balance" == 1 &&
    handSize gRes ⟨0⟩ == 2

/-! ## 4072–4074 — `Hidden Hideout` (no commander, two commanders, colorless commander) -/

#guard
  -- 4072: No commander -> produces no mana
  let g0 := addPermanent tmcMain hiddenHideout ⟨0⟩ ⟨0⟩
  let hh0 := namedPermanent g0 "Hidden Hideout"
  let noCmdColors := (g0.manaSources ⟨0⟩).find? (fun (o, _) => o.id == hh0.id) |>.map Prod.snd |>.getD #[]
  -- 4073: Two commanders (Donatello U + Splinter B -> UB) -> produces U and B only
  let g1 := addPermanent (commanderTmcMain #[donatelloTheBrains, splinterTheMentor] #[raphaelTheMuscle])
    hiddenHideout ⟨0⟩ ⟨0⟩
  let hh1 := namedPermanent g1 "Hidden Hideout"
  let ubColors := (g1.manaSources ⟨0⟩).find? (fun (o, _) => o.id == hh1.id) |>.map Prod.snd |>.getD #[]
  -- 4074: Colorless commander -> produces no mana (not {C})
  let g2 := addPermanent (commanderTmcMain #[colorlessLegend] #[raphaelTheMuscle])
    hiddenHideout ⟨0⟩ ⟨0⟩
  let hh2 := namedPermanent g2 "Hidden Hideout"
  let clessColors := (g2.manaSources ⟨0⟩).find? (fun (o, _) => o.id == hh2.id) |>.map Prod.snd |>.getD #[]
  noCmdColors.isEmpty &&
    ubColors.contains (.colored .blue) && ubColors.contains (.colored .black) &&
    !ubColors.contains (.colored .red) && clessColors.isEmpty

/-! ## 4075 — `High Score` (multiple copies stack additively; end-step greatest-power draw) -/

#guard
  -- Two High Scores: putting 1 +1/+1 counter via Arcade Cabinet ETB puts 1 + 1 + 1 = 3 counters!
  -- Then at end step, since Grizzly Bears (5/5) has greatest power, player 0 draws 2 cards (1 per High Score)!
  let g0 := addPermanent (addPermanent (addPermanent
    (withGreenMana (addToHand tmcMain arcadeCabinet ⟨0⟩) ⟨0⟩ 3)
    highScore ⟨0⟩ ⟨0⟩) highScore ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let cab := handCardNamed g0 ⟨0⟩ "Arcade Cabinet"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cab.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.targets #[.permanent bears.id])) 40
  let stacked3 := counters g2 "Grizzly Bears" == 3
  let gEnd := Idle.settle (skipTo g2 .end 120) 60
  stacked3 && handSize gEnd ⟨0⟩ == 2

end Mtg.Engine.TmcRulingTests.Part2

-- Merged from TmcOracleTests3.lean
/-
# Engine behavior for Teenage Mutant Ninja Turtles Commander (TMC) judge rulings (part 3)

Live `Game` checks for official Gatherer TMC Oracle rulings (`4076–4118` and
shared rulings):
- `Irma, Part-Time Mutant` (`4076–4079`): indefinite copy keeping name &
  trigger without triggering copied ETBs or copying counters/tapped status,
  copying a copy, 0-target `+1/+1` counter, and fizzling when target becomes
  illegal.
- `Krang, the All-Powerful` (`4080`): draw triggers fire an additional time.
- `Leonardo, Worldly Warrior` (`4081–4082`): affinity for creatures reduces
  cost while keeping MV 8.
- `Mona Lisa, Ever Adaptable` (`4083`): creature cast trigger resolves even if
  countered.
- `Prehistoric Turtlesaurus` (`4084`): cost reduction with `+1/+1` counter
  while keeping MV 5.
- `Raphael, the Muscle` (`4085–4087`): trample damage assignment before
  doubling, prevented damage not doubled, and original source deals doubled
  damage (lifelink).
- `Ray Fillet, Wave Warrior` (`4088–4093`): evolve with ETB counters,
  resolution re-check & LKI, simultaneous entries, stat-change resolution,
  power-to-power / toughness-to-toughness comparison, and non-triggering.
- `Shredder, Shadow Master` (`4095–4099`): nonlegendary attacking token copies
  for each other opponent (no attack triggers, end-of-combat sacrifice, half
  life rounded up), LKI copy when Shredder leaves, and ignoring counters/tapped.
- `Splinter, Aging Champion` (`4100`): LTB draw trigger fizzles if target
  player is illegal.
- `Super Combo` (`4101`, `1534`): Replicate copies and fizzling on illegal
  target.
- `Sword of Hearth and Home` (`4102–4104`): simultaneous creature + basic land
  entry, exiled token stays exiled, and fizzling when creature target becomes
  illegal.
- `Tempestra, Dame of Games` (`4105–4106`): token copy of copy / printed values
  with haste and end-step sacrifice.
- `Together Forever` (`4107–4112`): SBA before activation on 0-toughness
  creature, support targeting opponent's creature & distinctness, partial
  illegality, and delayed return persisting after counter removal.
- `Vigor` (`4113–4116`): damage prevention into `+1/+1` counters, graveyard
  shuffle trigger firing even after losing abilities on battlefield, exile
  before resolution / replacement, and discard/mill trigger from any zone.
- `Voracious Hydra` (`4117–4118`): trample doesn't apply to fighting, and
  illegal fight target fizzles without switching to mode 1.
-/

namespace Mtg.Engine.TmcRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmcMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def threePlayerTmcMain3 : Game :=
  let deck := Array.replicate 40 mountain
  let cfg : StartConfig := {
    seats := #[
      { name := "P0", deck },
      { name := "P1", deck },
      { name := "P2", deck }
    ]
    format := .limited
    seed := 20261210
    startingPlayer := some 0
  }
  let g :=
    match Start.start cfg with
    | .ok g => skipTo g .precombatMain 80
    | .error e => panic! e
  emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩

private def advanceToCombatUnblocked3 (g : Game) (attackers : Array String) : Game :=
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers (attackers.map (fun n => (namedPermanent g n).id)))
  let g := skipToPending g .declareBlockers 80
  mustApply g ⟨1⟩ (.declareBlockers #[])

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def treasureTok3 : CardDef :=
  card "Treasure" #[.artifact] (subtypes := #[.treasure]) (isToken := true)

private def mutantTok3 : CardDef :=
  card "Mutant" #[.creature] (subtypes := #[.mutant]) (power := some 2) (toughness := some 2) (isToken := true)

/-! ## 4076–4079 — `Irma, Part-Time Mutant` (indefinite copy, no ETB/counters, 0-target vs fizzle) -/

#guard
  -- 4076 & 4078: Irma copies tapped Acidic Slime (with 2 +1/+1 counters) at beginning of combat ->
  -- Irma keeps her name, becomes 2/2 Deathtouch + 1 +1/+1 counter (= 3/3), is NOT tapped,
  -- does NOT copy Acidic Slime's 2 counters, and does NOT trigger Acidic Slime's ETB!
  let g0 := addPermanent (addPermanent (addPermanent tmcMain3 irmaPartTimeMutant ⟨0⟩ ⟨0⟩)
    acidicSlime ⟨0⟩ ⟨0⟩) mountain ⟨1⟩ ⟨1⟩
  let slime := namedPermanent g0 "Acidic Slime"
  let g1 := setTapped (plusOnes g0 "Acidic Slime" 2) slime.id true
  let gC := passBoth g1
  let g2 := Idle.settle (mustApply gC ⟨0⟩ (.targets #[.permanent slime.id])) 40
  let irma := namedPermanent g2 "Irma, Part-Time Mutant"
  g2.power irma == 3 && g2.toughness irma == 3 &&
    g2.hasSimpleKeyword irma .deathtouch && !irma.status.tapped &&
    irma.status.plusOnePlusOne == 1 && onBattlefield g2 "Mountain"

#guard
  -- 4079 (part A): Choosing 0 targets still puts a +1/+1 counter on Irma!
  let g0 := addPermanent tmcMain3 irmaPartTimeMutant ⟨0⟩ ⟨0⟩
  let gC := passBoth g0
  let g1 := match gC.pending with
    | .chooseTargets ⟨0⟩ => Idle.settle (mustApply gC ⟨0⟩ .decline) 40
    | _ => Idle.settle gC 40
  counters g1 "Irma, Part-Time Mutant" == 1

#guard
  -- 4079 (part B): Targeting Grizzly Bears, then opponent Shocks Bears before Irma's trigger resolves ->
  -- trigger fizzles completely (Irma stays 1/1 with 0 counters)!
  let g0 := addPermanent (addPermanent (addToHand tmcMain3 shock ⟨1⟩)
    irmaPartTimeMutant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let gC := passBoth g0
  let g1 := mustApply gC ⟨0⟩ (.targets #[.permanent bears.id])
  let g2 := withRedMana (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ 2
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  !onBattlefield g3 "Grizzly Bears" && counters g3 "Irma, Part-Time Mutant" == 0

/-! ## 4080 — `Krang, the All-Powerful` (draw triggers fire an additional time) -/

#guard
  -- Draw 3 cards via Harmonize -> 2nd card triggers Krang's own ability TWICE (2 +1/+1 counters),
  -- and Baxter triggers TWICE per draw = 6 +1/+1 counters!
  let g0 := addPermanent (addPermanent (withGreenMana (addToHand tmcMain3 harmonize ⟨0⟩) ⟨0⟩ 4)
    krangTheAllPowerful ⟨0⟩ ⟨0⟩) baxterFlyInTheOintment ⟨0⟩ ⟨0⟩
  let harm := handCardNamed g0 ⟨0⟩ "Harmonize"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast harm.id)) ⟨0⟩ .pay) 60
  counters g1 "Krang, the All-Powerful" == 2 && counters g1 "Baxter, Fly in the Ointment" == 6

/-! ## 4081–4082 — `Leonardo, Worldly Warrior` (affinity for creatures, MV stays 8, double strike) -/

#guard
  -- With 5 creatures on board, Leonardo ({7}{W}) costs {2}{W} (3 mana), while MV on stack stays 8!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent
    (withWhiteMana (addToHand tmcMain3 leonardoWorldlyWarrior ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let leo := handCardNamed g0 ⟨0⟩ "Leonardo, Worldly Warrior"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast leo.id)) ⟨0⟩ .pay
  let mv8 := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 8
  let g2 := Idle.settle g1 40
  mv8 && onBattlefield g2 "Leonardo, Worldly Warrior" &&
    g2.hasSimpleKeyword (namedPermanent g2 "Leonardo, Worldly Warrior") .doubleStrike

/-! ## 4083 — `Mona Lisa, Ever Adaptable` (creature cast trigger resolves before spell) -/

#guard
  let g0 := addPermanent (withGreenMana (addToHand tmcMain3 grizzlyBears ⟨0⟩) ⟨0⟩ 2)
    monaLisaEverAdaptable ⟨0⟩ ⟨0⟩
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay
  let trigOnTop := g1.stack.size == 2
  let g2 := passBoth g1
  let mutagenBeforeBears := creaturesNamed g2 "Mutagen" == 1 && !onBattlefield g2 "Grizzly Bears"
  let g3 := Idle.settle g2 40
  trigOnTop && mutagenBeforeBears && onBattlefield g3 "Grizzly Bears"

/-! ## 4084 — `Prehistoric Turtlesaurus` (cost reduction with `+1/+1` counter, MV stays 5) -/

#guard
  let g0 := plusOnes (addPermanent (withGreenMana (addToHand tmcMain3 prehistoricTurtlesaurus ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩) "Grizzly Bears" 1
  let pt := handCardNamed g0 ⟨0⟩ "Prehistoric Turtlesaurus"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast pt.id)) ⟨0⟩ .pay
  let mv5 := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 5
  let g2 := Idle.settle g1 40
  mv5 && onBattlefield g2 "Prehistoric Turtlesaurus"

/-! ## 4085–4087 — `Raphael, the Muscle` (trample assignment before doubling, prevention, original source) -/

#guard
  -- 4085 & 4087: Rocksteady (3/3 trample + 2 +1/+1 counters = 5/5) with lifelink, blocked by 2/2 Grizzly Bears ->
  -- assigns 2 to blocker & 3 to player -> Raphael doubles to 4 to blocker & 6 to player!
  -- Original source deals 4 + 6 = 10 -> P0 gains 10 life (20 -> 30)!
  let g0 := addPermanent (addPermanent (addPermanent tmcMain3 raphaelTheMuscle ⟨0⟩ ⟨0⟩)
    rocksteadyMutantMarauder ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g1 := withLifelink (plusOnes g0 "Rocksteady, Mutant Marauder" 2) "Rocksteady, Mutant Marauder"
  let gC := passBoth (skipTo g1 .beginningOfCombat 80)
  let rock := namedPermanent gC "Rocksteady, Mutant Marauder"
  let gAtt := mustApply gC ⟨0⟩ (.declareAttackers #[rock.id])
  let gDB := skipToPending gAtt .declareBlockers 80
  let bears := namedPermanent gDB "Grizzly Bears"
  let gBlk := mustApply gDB ⟨1⟩ (.declareBlockers #[(bears.id, rock.id)])
  let gAsgn := passBoth gBlk
  let gDmg := match gAsgn.pending with
    | .assignCombatDamage ⟨0⟩ _ =>
      Idle.settle (mustApply gAsgn ⟨0⟩ (.assignCombatDamage #[{
        source := rock.id
        toCreatures := #[(bears.id, 2)]
        toPlayer := 3
      }])) 40
    | _ => Idle.settle gAsgn 40
  life gDmg ⟨1⟩ == 14 && !onBattlefield gDmg "Grizzly Bears" && life gDmg ⟨0⟩ == 30

/-! ## 4088–4093 — `Ray Fillet, Wave Warrior` (evolve rules & combat damage draw) -/

#guard
  -- 4088 & 4092 & 4093: Ray Fillet (0/2) + Big Mother Mouser enters with 2 +1/+1 counters (2/2) ->
  -- power 2 > 0 triggers evolve -> Ray Fillet becomes 1/3!
  -- Then cast a 1/1 (`Llanowar Elves`) -> neither power (1 > 1 false) nor toughness (1 > 3 false) -> no trigger!
  let g0 := addPermanent (withGreenMana (addToHand (addToHand tmcMain3 bigMotherMouser ⟨0⟩)
    llanowarElves ⟨0⟩) ⟨0⟩ 6) rayFilletWaveWarrior ⟨0⟩ ⟨0⟩
  let bmm := handCardNamed g0 ⟨0⟩ "Big Mother Mouser"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bmm.id)) ⟨0⟩ .pay) 40
  let evolved1 := counters g1 "Ray Fillet, Wave Warrior" == 1
  let elf := handCardNamed g1 ⟨0⟩ "Llanowar Elves"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast elf.id)) ⟨0⟩ .pay) 40
  let notEvolved2 := counters g2 "Ray Fillet, Wave Warrior" == 1
  let gDB := advanceToCombatUnblocked3 g2 #["Ray Fillet, Wave Warrior"]
  let gRes := Idle.settle (passBoth gDB) 40
  evolved1 && notEvolved2 && handSize gRes ⟨0⟩ == 1

#guard
  -- 4089: Entering creature (2/2 Grizzly Bears) is killed by Shock in response to evolve trigger ->
  -- evolve still resolves using LKI (2/2 > 0/2) and puts a +1/+1 counter on Ray Fillet!
  let g0 := addPermanent (withGreenMana (withRedMana
    (addToHand (addToHand tmcMain3 grizzlyBears ⟨0⟩) shock ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 2)
    rayFilletWaveWarrior ⟨0⟩ ⟨0⟩
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ .pass
  let sh := handCardNamed g2 ⟨1⟩ "Shock"
  let bBf := namedPermanent g2 "Grizzly Bears"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨1⟩ sh.id (.permanent bBf.id)) ⟨1⟩ .pay) 40
  !onBattlefield g3 "Grizzly Bears" && counters g3 "Ray Fillet, Wave Warrior" == 1

/-! ## 4095–4099 — `Shredder, Shadow Master` (attack copies for other opponents, EOC sacrifice, half life, LKI) -/

#guard
  -- 4095, 4098, 4099: In 3-player game, Shredder (with 1 +1/+1 counter) attacks P1 ->
  -- creates nonlegendary tapped-and-attacking Shredder token (0 counters!) attacking P2 ->
  -- unblocked: P1 takes 6 (20 -> 14) then loses half rounded up (7 -> 7);
  -- P2 takes 5 (20 -> 15) then loses half rounded up (8 -> 7)!
  -- At end of combat, the Shredder token is sacrificed (original Shredder survives)!
  let g0 := plusOnes (addPermanent threePlayerTmcMain3 shredderShadowMaster ⟨0⟩ ⟨0⟩)
    "Shredder, Shadow Master" 1
  let gC := skipToPending g0 .declareAttackers 80
  let sh := namedPermanent gC "Shredder, Shadow Master"
  let gAtt := Idle.settle (mustApply gC ⟨0⟩ (.declareAttackers #[sh.id] (each := #[some ⟨1⟩]))) 40
  let tokens := gAtt.battlefield.filter (fun o => o.name == "Shredder, Shadow Master" && o.printed.isToken)
  let tokenOk := tokens.size == 1 && !tokens[0]!.printed.supertypes.contains .legendary &&
    tokens[0]!.status.plusOnePlusOne == 0 && tokens[0]!.status.attacking &&
    tokens[0]!.status.attackingTarget == some (.player ⟨2⟩)
  let gDB1 := mustApply (skipToPending gAtt .declareBlockers 80) ⟨1⟩ (.declareBlockers #[])
  let gDB2 := mustApply (skipToPending gDB1 .declareBlockers 80) ⟨2⟩ (.declareBlockers #[])
  let gPost := Idle.settle (skipTo gDB2 .postcombatMain 120) 60
  let tokensAfter := gPost.battlefield.filter (fun o => o.name == "Shredder, Shadow Master" && o.printed.isToken)
  tokenOk && life gPost ⟨1⟩ == 7 && life gPost ⟨2⟩ == 7 &&
    tokensAfter.isEmpty && onBattlefield gPost "Shredder, Shadow Master"

/-! ## 4100 — `Splinter, Aging Champion` (ETB destroys tapped creature; LTB draws for you & another player) -/

#guard
  let g0 := addPermanent (withWhiteMana (addToHand tmcMain3 splinterAgingChampion ⟨0⟩) ⟨0⟩ 3)
    hillGiant ⟨1⟩ ⟨1⟩
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := setTapped g0 giant.id true
  let sp := handCardNamed g1 ⟨0⟩ "Splinter, Aging Champion"
  let g2 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay)
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.targets #[.permanent giant.id])) 40
  let destroyedTapped := !onBattlefield g3 "Hill Giant"
  -- Kill Splinter with Shock -> LTB trigger targets opponent -> both draw 1 card
  let g4 := withRedMana (addToHand g3 shock ⟨0⟩) ⟨0⟩ 1
  let spBf := namedPermanent g4 "Splinter, Aging Champion"
  let sh := handCardNamed g4 ⟨0⟩ "Shock"
  let g5 := passBoth (mustApply (proposeTargeted g4 ⟨0⟩ sh.id (.permanent spBf.id)) ⟨0⟩ .pay)
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  destroyedTapped && handSize g6 ⟨0⟩ == 1 && handSize g6 ⟨1⟩ == 1

/-! ## 4101, 1534 — `Super Combo` (Replicate copy + fizzle when one target becomes illegal) -/

#guard
  -- Cast Super Combo (Grizzly Bears deals 2 to opponent's Hill Giant 3/3) replicated 1 time ({1}{G} + {2}) ->
  -- two instances each deal 2 damage -> kills Hill Giant (4 damage >= 3 toughness)!
  let g0 := addPermanent (addPermanent (withGreenMana (addToHand tmcMain3 superCombo ⟨0⟩) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let sc := handCardNamed g0 ⟨0⟩ "Super Combo"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceRepeatableCost 1)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent bears.id)))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  !onBattlefield g3 "Hill Giant"

#guard
  -- 4101: If target creature you control is killed before Super Combo resolves, no damage is dealt!
  let g0 := addPermanent (addPermanent (withGreenMana (withRedMana
    (addToHand (addToHand tmcMain3 superCombo ⟨0⟩) shock ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let sc := handCardNamed g0 ⟨0⟩ "Super Combo"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast sc.id)) ⟨0⟩ (.announceRepeatableCost 0)
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent bears.id)))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay
  let g3 := mustApply g2 ⟨0⟩ .pass
  let sh := handCardNamed g3 ⟨1⟩ "Shock"
  let g4 := Idle.settle (mustApply (proposeTargeted g3 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  !onBattlefield g4 "Grizzly Bears" && (namedPermanent g4 "Hill Giant").status.damage == 0

/-! ## 4102–4104 — `Sword of Hearth and Home` (simultaneous entry, token stays exiled, illegal target fizzles) -/

#guard
  -- 4102: Sword of Hearth and Home deals combat damage -> exiles Foe-liage (triggers whenever a land enters
  -- during your turn!) and searches for a Plains -> both enter SIMULTANEOUSLY, so Foe-liage SEES Plains
  -- entering and gets a +1/+1 counter!
  let g0 := addToLibraryTop (addPermanent (addPermanent (addPermanent tmcMain3 grizzlyBears ⟨0⟩ ⟨0⟩)
    swordOfHearthAndHome ⟨0⟩ ⟨0⟩) foeLiage ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let sw := namedPermanent g0 "Sword of Hearth and Home"
  let g1 := g0.attachSourceTo sw bears
  let gDB := advanceToCombatUnblocked3 g1 #["Grizzly Bears"]
  let gDmg := passBoth gDB
  let fl := namedPermanent gDmg "Foe-liage"
  let g2 := passBoth (mustApply gDmg ⟨0⟩ (.targets #[.permanent fl.id]))
  let plLib := (g2.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.name == "Plains")).get!
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[plLib.id])) 40
    | _ => Idle.settle g2 40
  onBattlefield g3 "Plains" && onBattlefield g3 "Foe-liage" && counters g3 "Foe-liage" == 1

#guard
  -- 4103: Exiling a creature token you own leaves the token in exile (ceases to exist), while Plains still enters!
  let g0 := addToLibraryTop (addPermanent (addPermanent (addPermanent tmcMain3 grizzlyBears ⟨0⟩ ⟨0⟩)
    swordOfHearthAndHome ⟨0⟩ ⟨0⟩) mutantTok3 ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let sw := namedPermanent g0 "Sword of Hearth and Home"
  let g1 := g0.attachSourceTo sw bears
  let gDB := advanceToCombatUnblocked3 g1 #["Grizzly Bears"]
  let gDmg := passBoth gDB
  let mutTok := namedPermanent gDmg "Mutant"
  let g2 := passBoth (mustApply gDmg ⟨0⟩ (.targets #[.permanent mutTok.id]))
  let plLib := (g2.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.name == "Plains")).get!
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[plLib.id])) 40
    | _ => Idle.settle g2 40
  onBattlefield g3 "Plains" && !onBattlefield g3 "Mutant"

#guard
  -- 4104: If targeted creature you own is killed before trigger resolves, trigger fizzles (no Plains searched!)
  let g0 := addToLibraryTop (addPermanent (addPermanent (addPermanent
    (addToHand tmcMain3 shock ⟨1⟩)
    hillGiant ⟨0⟩ ⟨0⟩) swordOfHearthAndHome ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let giant := namedPermanent g0 "Hill Giant"
  let sw := namedPermanent g0 "Sword of Hearth and Home"
  let g1 := g0.attachSourceTo sw giant
  let gDB := advanceToCombatUnblocked3 g1 #["Hill Giant"]
  let gDmg := passBoth gDB
  let bears := namedPermanent gDmg "Grizzly Bears"
  let g2 := mustApply gDmg ⟨0⟩ (.targets #[.permanent bears.id])
  let g3 := withRedMana (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ 2
  let sh := handCardNamed g3 ⟨1⟩ "Shock"
  let g4 := Idle.settle (mustApply (proposeTargeted g3 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  !onBattlefield g4 "Grizzly Bears" && !onBattlefield g4 "Plains"

/-! ## 4105–4106 — `Tempestra, Dame of Games` (nonlegendary haste token copy, end-step sacrifice) -/

#guard
  -- Tempestra sacrifices a Treasure to copy tapped legendary Raphael (with 2 counters) ->
  -- creates nonlegendary untapped Raphael token with 0 counters & haste, sacrificed at end step!
  let g0 := addPermanent (addPermanent (addPermanent
    (withRedMana tmcMain3 ⟨0⟩ 4) tempestraDameOfGames ⟨0⟩ ⟨0⟩)
    raphaelTheMuscle ⟨0⟩ ⟨0⟩) treasureTok3 ⟨0⟩ ⟨0⟩
  let raph := namedPermanent g0 "Raphael, the Muscle"
  let g1 := setTapped (plusOnes g0 "Raphael, the Muscle" 2) raph.id true
  let temp := namedPermanent g1 "Tempestra, Dame of Games"
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.activate temp.id 0)) ⟨0⟩ (.target (.permanent raph.id))
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[(namedPermanent g3 "Treasure").id])) 40
    | _ => Idle.settle g3 40
  let raphToks := g4.battlefield.filter (fun o => o.name == "Raphael, the Muscle" && o.printed.isToken)
  let tokOk := raphToks.size == 1 && !raphToks[0]!.printed.supertypes.contains .legendary &&
    !raphToks[0]!.status.tapped && raphToks[0]!.status.plusOnePlusOne == 0 &&
    g4.hasSimpleKeyword raphToks[0]! .haste
  -- Advance to end step -> delayed trigger sacrifices the token copy while original survives!
  let gEnd := Idle.settle (skipTo g4 .end 120) 40
  let toksAfter := gEnd.battlefield.filter (fun o => o.name == "Raphael, the Muscle" && o.printed.isToken)
  tokOk && toksAfter.isEmpty && onBattlefield gEnd "Raphael, the Muscle"

/-! ## 4107–4112 — `Together Forever` (support 2 distinct/opponent targets + delayed return after counter removal) -/

#guard
  -- 4110, 4111, 4112: Cast Together Forever -> support 2 targets own Grizzly Bears AND opponent's Hill Giant
  -- (cannot target same creature twice!) -> activate {1} targeting Bears -> remove counter from Bears ->
  -- Shock kills Bears -> delayed trigger STILL returns Grizzly Bears to hand!
  let g0 := addPermanent (addPermanent (withWhiteMana (withRedMana
    (addToHand (addToHand tmcMain3 togetherForever ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 4)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let tf := handCardNamed g0 ⟨0⟩ "Together Forever"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast tf.id)) ⟨0⟩ .pay)
  let bears := namedPermanent g1 "Grizzly Bears"
  let giant := namedPermanent g1 "Hill Giant"
  -- Targeting the same creature twice with support 2 must be rejected (4112)
  let dupRejected := isErr3 (g1.apply ⟨0⟩ (.targets #[.permanent bears.id, .permanent bears.id]))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.targets #[.permanent bears.id, .permanent giant.id])) 40
  let supportedBoth := counters g2 "Grizzly Bears" == 1 && counters g2 "Hill Giant" == 1
  -- Activate {1} targeting Grizzly Bears (which has a +1/+1 counter)
  let tfBf := namedPermanent g2 "Together Forever"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate tfBf.id 0))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  -- Remove the +1/+1 counter from Grizzly Bears, then kill it with Shock!
  let g4 := g3.recordRemoveCounters bears.id .plusOnePlusOne 1
  let sh := handCardNamed g4 ⟨0⟩ "Shock"
  let g5 := Idle.settle (mustApply (proposeTargeted g4 ⟨0⟩ sh.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  dupRejected && supportedBoth && !onBattlefield g5 "Grizzly Bears" && inHand g5 ⟨0⟩ "Grizzly Bears"

/-! ## 4113–4116 — `Vigor` (damage-to-counters prevention + graveyard shuffle from any zone / after ability loss) -/

#guard
  -- Damage prevention: Shocking Grizzly Bears while you control Vigor prevents 2 damage and puts 2 +1/+1 counters!
  let g0 := addPermanent (addPermanent (withRedMana (addToHand tmcMain3 shock ⟨1⟩) ⟨1⟩ 2)
    vigor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sh := handCardNamed g1 ⟨1⟩ "Shock"
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  onBattlefield g2 "Grizzly Bears" && counters g2 "Grizzly Bears" == 2 &&
    (namedPermanent g2 "Grizzly Bears").status.damage == 0

#guard
  -- 4113 & 4114: Vigor loses all abilities on the battlefield, then is destroyed ->
  -- once in the graveyard, its trigger fires from the graveyard and shuffles Vigor into library!
  let g0 := addPermanent tmcMain3 vigor ⟨0⟩ ⟨0⟩
  let vig := namedPermanent g0 "Vigor"
  let g1 := g0.createEffect (.layered (.objects #[vig.id]) (.abilities {} .all) .indefinite)
  let g2 := Idle.settle ((g1.destroyPermanent (namedPermanent g1 "Vigor")).receivePriority ⟨0⟩) 40
  !onBattlefield g2 "Vigor" && !inGraveyard g2 ⟨0⟩ "Vigor" &&
    g2.objects.any (fun o => o.zone == .library ⟨0⟩ && o.name == "Vigor")

#guard
  -- 4116: Discarding Vigor from hand triggers from graveyard and shuffles it into library!
  let g0 := addToHand tmcMain3 vigor ⟨0⟩
  let vig := handCardNamed g0 ⟨0⟩ "Vigor"
  let g1 := Idle.settle ((g0.discardFromHand ⟨0⟩ vig.id).receivePriority ⟨0⟩) 40
  !inHand g1 ⟨0⟩ "Vigor" && !inGraveyard g1 ⟨0⟩ "Vigor" &&
    g1.objects.any (fun o => o.zone == .library ⟨0⟩ && o.name == "Vigor")

/-! ## 4117–4118 — `Voracious Hydra` (trample ignored in fight; illegal fight target fizzles without switching) -/

#guard
  -- 4117: Voracious Hydra cast with X = 4 (4/5 trample) fights opponent's 2/2 Grizzly Bears ->
  -- Bears dies, Hydra takes 2 damage, opponent stays at 20 life (NO trample excess damage)!
  let g0 := addPermanent (withGreenMana (addToHand tmcMain3 voraciousHydra ⟨0⟩) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let vh := handCardNamed g0 ⟨0⟩ "Voracious Hydra"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast vh.id)) ⟨0⟩ (.chooseX 4)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears.id))) 40
  !onBattlefield g3 "Grizzly Bears" && life g3 ⟨1⟩ == 20 && counters g3 "Voracious Hydra" == 4

#guard
  -- 4118: If fight target is killed in response, trigger fizzles and Hydra stays at 4 counters (NOT doubled to 8!)
  let g0 := addPermanent (withGreenMana (withRedMana
    (addToHand (addToHand tmcMain3 voraciousHydra ⟨0⟩) shock ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 6)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let vh := handCardNamed g0 ⟨0⟩ "Voracious Hydra"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast vh.id)) ⟨0⟩ (.chooseX 4)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let bears := namedPermanent g2 "Grizzly Bears"
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bears.id))
  let g4 := mustApply g3 ⟨0⟩ .pass
  let sh := handCardNamed g4 ⟨1⟩ "Shock"
  let g5 := Idle.settle (mustApply (proposeTargeted g4 ⟨1⟩ sh.id (.permanent bears.id)) ⟨1⟩ .pay) 40
  !onBattlefield g5 "Grizzly Bears" && counters g5 "Voracious Hydra" == 4


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (4032, "resolves before the spell that caused it to trigger"),
  (4033, "remaining 98 cards of your deck"),
  (4034, "If Leonardo, the Balance is one of your commanders"),
  (4035, "Losing the ability during the game"),
  (4036, "can't mix and match them with cards that have other partner abilities"),
  (4037, "put a number of that kind of counters on it equal to the number it already has"),
  (4038, "When this permanent enters, target player may search their library"),
  (4039, "black and/or green in their color identities"),
  (4040, "target player searches their library"),
  (4041, "tracked separately"),
  (4042, "designated as your commander, the named legendary creature card"),
  (4043, "still triggers in a Commander game"),
  (4044, "calculated only once, as Bebop's last ability resolves"),
  (4045, "can't partner with any creature other than its designated partner"),
  (4094, "Both commanders start in the command zone"),
  (4046, "before it got any -1/-1 counters"),
  (4047, "choose 0 as the value of X"),
  (4048, "follow all timing rules for cards played this way"),
  (4049, "gets +X/+0, where X is his power"),
  (4050, "City of Brass's ability will resolve first"),
  (4051, "respond to that ability by casting an instant"),
  (4052, "no matter how the land becomes tapped"),
  (4053, "no commander, Commander's Plate grants no protection"),
  (4054, "two commanders' combined color identity"),
  (4055, "no colors in its color identity"),
  (4056, "enters with twice that many instead"),
  (4057, "four times the original number"),
  (4058, "reflexive"),
  (4059, "additional Mutagen token won't have any abilities"),
  (4060, "don't need to control the spell or ability"),
  (4061, "never declared as attacking creatures"),
  (4062, "for each of your opponents, not just opponents that you attacked"),
  (4063, "mana value of the spell remains unchanged"),
  (4064, "additional costs to cast the spell"),
  (4065, "not be used to pay costs imposed after"),
  (4066, "last existed on the battlefield"),
  (4067, "X is 0"),
  (4068, "original characteristics of that token"),
  (4069, "when [this creature] enters"),
  (4070, "doesn't copy whether that creature is tapped"),
  (4071, "trigger for each of those players"),
  (4072, "don't have a commander, Hidden Hideout's first ability produces no mana"),
  (4073, "combined color identities"),
  (4074, "doesn't produce {C}"),
  (4075, "more than one High Score"),
  (4076, "Because Irma isn't entering the battlefield"),
  (4077, "copied creature is copying something else"),
  (4078, "doesn't copy whether that creature is tapped"),
  (4079, "don't have to choose a target for Irma's ability"),
  (4080, "causes the ability to trigger an additional time"),
  (4081, "affinity for creatures"),
  (4082, "mana value of the spell remains unchanged"),
  (4083, "resolves before the spell that caused it to trigger"),
  (4084, "mana value of the spell remains unchanged"),
  (4085, "divided or assigned before doubling"),
  (4086, "If all of the damage is prevented"),
  (4087, "same source as the original source of damage"),
  (4088, "enters with +1/+1 counters on it"),
  (4089, "last known power and toughness"),
  (4090, "multiple creatures enter at the same time"),
  (4091, "stat that's greater changes from power to toughness"),
  (4092, "compare power to power and toughness to toughness"),
  (4093, "If neither stat of the new creature is greater, evolve won't trigger"),
  (4095, "never declared as attacking creatures"),
  (4096, "Shredder leaves the battlefield"),
  (4097, "Shredder becomes a copy of something else"),
  (4098, "token copies will have Shredder's abilities"),
  (4099, "tokens don't copy whether Shredder is tapped"),
  (4100, "target player is an illegal target"),
  (4101, "either target is an illegal target"),
  (4102, "land and the creature will enter the battlefield at the same time"),
  (4103, "creature you own is a token, it won't return"),
  (4104, "won't search for a basic land card"),
  (4105, "copied creature is copying something else"),
  (4106, "doesn't copy whether that creature is tapped"),
  (4107, "state-based actions put that creature into its owner's graveyard"),
  (4108, "spell with support has other abilities that target"),
  (4109, "some, but not all, targets"),
  (4110, "target a creature another player controls"),
  (4111, "loses its counters later in the turn"),
  (4112, "can't put more than one +1/+1 counter on any one target"),
  (4113, "ability will trigger from the graveyard"),
  (4114, "lost this ability while on the battlefield"),
  (4115, "removed from the graveyard after the ability triggers"),
  (4116, "put into its owner's graveyard from any zone"),
  (4117, "trample has no effect during the fight"),
  (4118, "won't change to the first mode")
] == none

end Mtg.Engine.TmcRulingTests.Part3
end

/-! ## Consolidated from `DrcOracleTests.lean` -/

section
/-!
# Aetherdrift Commander (DRC) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Aetherdrift Commander* (DRC) is
recorded in `uniqueOracleRulings`. Full DRC catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover DRC's core mechanics and
official rulings:
- **Energy counters (`{E}`, CR 107.14) & Energy mana/activated/alternative costs**
  (`6747`, `6748`, `6769`, `6780`, `6813`, `6814`, `6824`, `6838`, `6863`, `6864`):
  - `Aether Hub` & `Servant of the Conduit`: ETB `{E}`, `{T}: Add {C}` vs `{T}, Pay {E}: Add one mana of any color` (rejected at 0 `{E}`), persistence across steps/phases/turns.
  - `Aetherwind Basker`: ETB and attack `{E}` per creature, repeatable `Pay {E}` `+1/+1`.
  - `Aetherworks Marvel`: permanent-dies `{E}` trigger (including tokens and self, `6734`, `6844`) and `{T}, Pay six {E}` casting a spell from top six of library without paying its mana cost (`6824`).
  - `Aetherflux Conduit`: mana-spent cast trigger and `{T}, Pay fifty {E}` draw 7 + cast any number of spells from hand for free.
  - `Confiscation Coup`: MV 0 target allows paying 0 `{E}` even with 0 `{E}` (`6780`), while MV > 0 pays exact `{E}` and gains control.
  - `Nissa, Worldsoul Speaker`: Landfall `{E}{E}` and `Pay eight {E}` static alternative cost for permanent spells (rejected for non-permanent spells or `< 8 {E}`).
  - Variable `pay one or more {E}` (`Pia Nalaar, Chief Mechanic`, `Rampaging Aetherhood`, `Territorial Aetherkite` reflexive trigger `6813`).
  - `Lightning Runner`: attack `{E}{E}`, `Pay eight {E}` untaps ALL creatures you control (`6863`) and adds an extra combat phase.
  - `Saheeli, Radiant Creator`: Artificer/artifact cast `{E}` trigger and combat reflexive `Pay {E}{E}{E}` creating a 5/5 artifact creature copy with haste sacrificed at next end step (`6735`, `6836`).
- **Aftermath (`CR 702.127a`)** (`Dusk // Dawn`, `Never // Return`):
  - Left half castable from hand (not graveyard); Aftermath right half castable ONLY from graveyard (rejected from hand) and exiled instead of going to graveyard both on resolution and when countered.
- **Additional DRC card mechanics & official rulings**:
  - `Peema Aether-Seer` (`6823`, `6826`, `6833`): ETB `{E}` equal to greatest power, `Pay {E}{E}{E}` forcing target creature to block if able (controller chooses which attacker; illegal to declare no blockers when able; legal when tapped).
  - `Aetheric Amplifier` (`6843`): mode 1 doubles permanent counters; mode 2 doubles player counters (`{E}` and poison).
  - `Druid of Purification` (`6807`): players choose in turn order (duplicates allowed), simultaneous destroy.
  - `Duplicant` (`6743`, `6744`): imprint nontoken creature copies P/T and creature subtypes while remaining a Shapeshifter; second exiled creature overrides first.
  - `Maskwood Nexus` (`6809`, `6837`): grants all creature types on battlefield, stack, and non-battlefield zones; changeling token retains all types if Maskwood Nexus leaves.
  - `Stridehangar Automaton` (`6771`, `6782`, `6822`, `6860`): per-event extra Thopter on artifact token creation and non-commuting CR 616.1 ordering with `Parallel Lives`.
  - `Triplicate Titan`: dies trigger creates all three distinct 3/3 Golem tokens simultaneously.
  - `Vizier of Many Faces` (`6737`, `6802`, `6825`, `6848`): normal cast copies without white/Zombie/no-mana-cost; Embalmed cast copies WITH white, Zombie, and mana value 0.
  - `Wizened Mentor`: once-per-turn trigger on opponent activating non-mana permanent ability, ignoring mana abilities and cycling from hand.
  - `God-Pharaoh's Gift` (`6821`, `6835`, `6846`) & `Hashaton, Scarab's Fist`: 4/4 black Zombie copy keeping original mana cost.
  - `Damn`, `Forgotten Creation`, `The Scarab God` (`6831`).
-/

namespace Mtg.Engine.DrcRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14365
#guard uniqueDrcOracleRulingCount == 301
#guard uniqueDrcOracleRulings.all (fun r => (drcRuling r.id).id == r.id)
#guard uniqueDrcOracleRulings.all (fun r => r.sets.any (· == "drc"))
#guard (uniqueDrcOracleRulings.filter (fun r => r.id ≥ 6726)).size == 139

end Mtg.Engine.DrcRulingTests.Part1

namespace Mtg.Engine.DrcRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def drcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def everyColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def addEnergy (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.playerCounters g.turnNumber p .energy (.put n) (cause := .oneShotEffect none none (some p)))

private def payIfNeeded (g : Game) (p : PlayerId) : Game :=
  if g.pending == .activateManaAbilities p then mustApply g p .pay else g

private def energyOf (g : Game) (p : PlayerId) : Nat :=
  (g.player p).counterCount .energy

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

/-! ## Energy (`{E}`, CR 107.14): `Aether Hub`, `Servant of the Conduit`, `Aetherwind Basker` (`6747`, `6748`, `6769`, `6838`, `6864`) -/

#guard
  -- 6747, 6748, 6769, 6864: Playing Aether Hub gives {E}. {E} persists across steps/phases/turns
  -- (not mana). {T}, Pay {E}: Add one mana of any color consumes 1 {E} and fails when P0 has 0 {E}.
  let g0 := addToHand drcMain aetherHub ⟨0⟩
  let hubCard := handCardNamed g0 ⟨0⟩ "Aether Hub"
  let gPlayed := Idle.settle (mustApply g0 ⟨0⟩ (.playLand hubCard.id)) 40
  let gotOneE := energyOf gPlayed ⟨0⟩ == 1
  -- Advance to postcombat main: energy counter persists across phases (6748)!
  let gPost := skipTo gPlayed .postcombatMain 60
  let persisted := energyOf gPost ⟨0⟩ == 1
  -- Activate ability 1 ({T}, Pay {E}: Add one mana of any color) choosing Blue
  let hub := namedPermanent gPost "Aether Hub"
  let gPaid := mustApply gPost ⟨0⟩ (.activateManaAbility hub.id 1 #[.colored .blue])
  let paidOk := energyOf gPaid ⟨0⟩ == 0 && (gPaid.player ⟨0⟩).manaPool.blue == 1
  -- Untap Aether Hub with 0 {E}: colored mana ability MUST fail, colorless ability 0 succeeds!
  let gZero := addPermanent drcMain aetherHub ⟨0⟩ ⟨0⟩
  let hubZ := namedPermanent gZero "Aether Hub"
  let cantPayAtZero := isErr (gZero.apply ⟨0⟩ (.activateManaAbility hubZ.id 1 #[.colored .red]))
  let canTapColorless := (gZero.apply ⟨0⟩ (.activateManaAbility hubZ.id 0 #[.colorless])).isOk
  gotOneE && persisted && paidOk && cantPayAtZero && canTapColorless

#guard
  -- 6838: Aetherwind Basker triggers BOTH on ETB and on attacking (giving {E} per creature you control),
  -- and Pay {E} gives +1/+1 until end of turn!
  let g0 := withGreenMana (addToHand (addPermanent drcMain grizzlyBears ⟨0⟩ ⟨0⟩) aetherwindBasker ⟨0⟩) ⟨0⟩ 7
  let abCard := handCardNamed g0 ⟨0⟩ "Aetherwind Basker"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast abCard.id)) ⟨0⟩ .pay) 40
  -- P0 controls 2 creatures (Grizzly Bears + Aetherwind Basker) -> got 2 {E} on ETB
  let etbE := energyOf gEtb ⟨0⟩ == 2
  let gReady := readyBf gEtb
  let gAtk := skipToPending gReady .declareAttackers 40
  let basker := namedPermanent gAtk "Aetherwind Basker"
  let gAfterAtkTrig := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[basker.id] none #[] #[] #[])) 20
  -- Attacked with 2 creatures controlled -> got 2 more {E} (total 4 {E})
  let atkE := energyOf gAfterAtkTrig ⟨0⟩ == 4
  -- Activate Pay {E} twice -> 9/9 with 2 {E} remaining!
  let gPump1 := Idle.settle (payIfNeeded (mustApply gAfterAtkTrig ⟨0⟩ (.activate basker.id 0)) ⟨0⟩) 40
  let gPump2 := Idle.settle (payIfNeeded (mustApply gPump1 ⟨0⟩ (.activate basker.id 0)) ⟨0⟩) 40
  let baskerPumped := namedPermanent gPump2 "Aetherwind Basker"
  etbE && atkE && energyOf gPump2 ⟨0⟩ == 2 &&
    gPump2.power baskerPumped == 9 && gPump2.toughness baskerPumped == 9

/-! ## `Aetherworks Marvel` (`6734`, `6824`, `6844`) & `Aetherflux Conduit` -/

#guard
  -- 6734, 6824, 6844: Aetherworks Marvel triggers when a permanent you control dies (giving {E}),
  -- and {T}, Pay six {E} looks at top 6 of library and casts a spell (even MV 7!) from library
  -- without paying its mana cost, putting the rest on the bottom!
  let g0 := addPermanent (addPermanent drcMain aetherworksMarvel ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  -- Kill own Grizzly Bears with Shock -> triggers Aetherworks Marvel (+1 {E})
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gDied := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ .pay) 40
  let diedGaveE := energyOf gDied ⟨0⟩ == 1
  -- Give 5 more {E} (total 6) and stack top 6 of library with Aetherwind Basker (MV 7) + 5 Plains
  let g1 := addEnergy gDied ⟨0⟩ 5
  let g1 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g1 plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) aetherwindBasker ⟨0⟩
  let marvel := namedPermanent g1 "Aetherworks Marvel"
  let gAct := payIfNeeded (mustApply g1 ⟨0⟩ (.activate marvel.id 0)) ⟨0⟩
  let gPrompt := skipUntilPending gAct (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let baskerId := (gPrompt.objects.find? fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Aetherwind Basker").getD marvel |>.id
  let gRes := Idle.settle (mustApply gPrompt ⟨0⟩ (.cast baskerId)) 60
  -- Aetherwind Basker entered (MV 7 cast for free from library!), spent 6 {E}, then Basker's ETB gave 1 {E}
  diedGaveE && onBattlefield gRes "Aetherwind Basker" && energyOf gRes ⟨0⟩ == 1

#guard
  -- Aetherflux Conduit: casting a spell gives {E} equal to mana spent;
  -- {T}, Pay fifty {E} draws 7 cards and lets you cast spells from hand without paying mana costs
  -- (while keeping uncast cards in hand, not exiling them)!
  let g0 := withGreenMana (addToHand (addPermanent drcMain aetherfluxConduit ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 2
  let gb := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gCast := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay) 40
  let spent2Gave2 := energyOf gCast ⟨0⟩ == 2
  -- Give 48 more {E} (total 50) and put 7 cards on top of library (Craw Wurm + 6 Plains)
  let g1 := addEnergy gCast ⟨0⟩ 48
  let g1 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g1 plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) crawWurm ⟨0⟩
  let ac := namedPermanent g1 "Aetherflux Conduit"
  let gAct := payIfNeeded (mustApply g1 ⟨0⟩ (.activate ac.id 0)) ⟨0⟩
  let gChoice := skipUntilPending gAct (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 40
  let cw := handCardNamed gChoice ⟨0⟩ "Craw Wurm"
  let gAfterCast := skipUntilPending (mustApply gChoice ⟨0⟩ (.cast cw.id))
    (fun | .resolutionChoice _ (.castDuringResolution ..) => true | .none => true | _ => false) 40
  let gDone := Idle.settle (if gAfterCast.pending != .none then mustApply gAfterCast ⟨0⟩ .decline else gAfterCast) 40
  spent2Gave2 && onBattlefield gDone "Craw Wurm" &&
    energyOf gDone ⟨0⟩ == 0 && (gDone.player ⟨0⟩).hand.size == 6

/-! ## `Confiscation Coup` (`6780`, `6857`) & `Nissa, Worldsoul Speaker` -/

#guard
  -- 6780: Confiscation Coup targeting a MV 0 artifact/creature (e.g. a 1/1 token):
  -- gives {E}{E}{E}{E}, then allows paying 0 {E} to gain control of it (ending with 4 {E})!
  -- Targeting MV 2 Grizzly Bears pays 2 {E} (ending with 2 {E}) and gains control!
  let g0 := withBlueMana (addToHand (addPermanent drcMain grizzlyBears ⟨1⟩ ⟨1⟩) confiscationCoup ⟨0⟩) ⟨0⟩ 5
  let cc := handCardNamed g0 ⟨0⟩ "Confiscation Coup"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gPay := skipUntilPending
    (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gStolen := Idle.settle (mustApply gPay ⟨0⟩ .accept) 40
  let stoleMv2 := gStolen.controllerOf (namedPermanent gStolen "Grizzly Bears") == some ⟨0⟩ && energyOf gStolen ⟨0⟩ == 2
  -- Now target a MV 0 Servo token with P0 starting at 0 {E} (after gaining 4 {E} from Coup, pays 0 -> still 4 {E})
  let gTok := g0.applyEffect ⟨1⟩ { body := .create (.tokens .you (.const 1) TokenSpec.fabricateServo {}) } #[]
  let gTok := Idle.settle gTok 20
  let cc2 := handCardNamed gTok ⟨0⟩ "Confiscation Coup"
  let sv := namedPermanent gTok "Servo"
  let gPay0 := skipUntilPending
    (mustApply (mustApply (mustApply gTok ⟨0⟩ (.cast cc2.id)) ⟨0⟩ (.target (.permanent sv.id))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gStolen0 := Idle.settle (mustApply gPay0 ⟨0⟩ .accept) 40
  let stoleMv0 := gStolen0.controllerOf (namedPermanent gStolen0 "Servo") == some ⟨0⟩ && energyOf gStolen0 ⟨0⟩ == 4
  stoleMv2 && stoleMv0

#guard
  -- Nissa, Worldsoul Speaker: Landfall gives {E}{E}; may pay eight {E} instead of mana cost for
  -- permanent spells (Craw Wurm succeeds with 0 mana + 8 {E}, rejected with 7 {E}, and Shock
  -- cannot use Nissa's permanent-only alternative cost)!
  let g0 := addToHand (addPermanent drcMain nissaWorldsoulSpeaker ⟨0⟩ ⟨0⟩) forest ⟨0⟩
  let g0 := addToHand (addToHand g0 crawWurm ⟨0⟩) shock ⟨0⟩
  let fCard := handCardNamed g0 ⟨0⟩ "Forest"
  let gLand := Idle.settle (mustApply g0 ⟨0⟩ (.playLand fCard.id)) 40
  let landfall2 := energyOf gLand ⟨0⟩ == 2
  -- With 7 {E} and 0 mana, Nissa's alt cost is NOT offered and paying Craw Wurm reverses (CR 734.1)!
  let g7 := addEnergy gLand ⟨0⟩ 5
  let cw7 := handCardNamed g7 ⟨0⟩ "Craw Wurm"
  let blockedAt7 := match g7.apply ⟨0⟩ (.cast cw7.id) with
    | .error _ => true
    | .ok g1 => !(match g1.pending with | .chooseAlternativeCast .. => true | _ => false) &&
        match g1.apply ⟨0⟩ .pay with
        | .error _ => true
        | .ok gRev => gRev.stack.isEmpty && inHand gRev ⟨0⟩ "Craw Wurm"
  -- With 8 {E} and 0 mana, Shock (instant, non-permanent) does NOT get Nissa's alt cost;
  -- Craw Wurm (permanent) gets Nissa's alt cost, succeeds, and consumes 8 {E}!
  let g8 := addEnergy g7 ⟨0⟩ 1
  let cw8 := handCardNamed g8 ⟨0⟩ "Craw Wurm"
  let sh8 := handCardNamed g8 ⟨0⟩ "Shock"
  let shockBlocked := match g8.apply ⟨0⟩ (.cast sh8.id) with
    | .error _ => true
    | .ok g1 => !(match g1.pending with | .chooseAlternativeCast .. => true | _ => false)
  let gCast := mustApply g8 ⟨0⟩ (.cast cw8.id)
  let gAlt := if let .chooseAlternativeCast _ _ := gCast.pending then mustApply gCast ⟨0⟩ (.announceAlternativeCast true) else gCast
  let gRes := Idle.settle (payIfNeeded gAlt ⟨0⟩) 40
  landfall2 && blockedAt7 && shockBlocked && onBattlefield gRes "Craw Wurm" && energyOf gRes ⟨0⟩ == 0

/-! ## Variable `{E}` (`Pia Nalaar`, `Rampaging Aetherhood`, `Territorial Aetherkite` `6813`), `Lightning Runner` (`6863`), `Saheeli, Radiant Creator` (`6735`, `6836`) -/

#guard
  -- Pia Nalaar, Chief Mechanic: at end step, may pay one or more {E} -> creates X/X Nalaar Aetherjet
  -- Vehicle token with flying and crew 2!
  let g0 := addEnergy (addPermanent drcMain piaNalaarChiefMechanic ⟨0⟩ ⟨0⟩) ⟨0⟩ 5
  let gPrompt := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseOption (.payPlayerCounters .energy 1 5 _)) => true | _ => false) 80
  let gRes := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseMode 3)) 40
  let jet := namedPermanent gRes "Nalaar Aetherjet"
  energyOf gRes ⟨0⟩ == 2 &&
    jet.printed.isToken && jet.printed.hasSubtype .vehicle &&
    jet.printed.power == some (.fixed 3) && jet.printed.toughness == some (.fixed 3) &&
    KeywordAbility.hasFlying (gRes.currentKeywords jet)

#guard
  -- Rampaging Aetherhood: at beginning of your upkeep, get {E} equal to its power (4), then may
  -- pay one or more {E} to put that many +1/+1 counters on it!
  let g0 := addPermanent drcMain rampagingAetherhood ⟨0⟩ ⟨0⟩
  let gPrompt := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseOption (.payPlayerCounters .energy 1 4 _)) => true | _ => false) 140
  let gRes := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseMode 4)) 40
  let rh := namedPermanent gRes "Rampaging Aetherhood"
  energyOf gRes ⟨0⟩ == 0 && rh.status.counterCount .plusOnePlusOne == 4 &&
    gRes.power rh == 8 && gRes.toughness rh == 8

#guard
  -- 6813: Territorial Aetherkite ETB gives {E}{E}, then may pay one or more {E}; WHEN YOU DO
  -- (reflexive trigger on stack!), deals that much damage to each other creature!
  let g0 := withRedMana (addToHand (addEnergy (addPermanent drcMain grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 1) territorialAetherkite ⟨0⟩) ⟨0⟩ 6
  let kite := handCardNamed g0 ⟨0⟩ "Territorial Aetherkite"
  let gPrompt := skipUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast kite.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseOption (.payPlayerCounters .energy 1 3 _)) => true | _ => false) 40
  -- Pay 2 {E} -> reflexive trigger goes onto the stack before damage is dealt!
  let gPaid := mustApply gPrompt ⟨0⟩ (.chooseMode 2)
  let reflexiveOnStack := !gPaid.stack.isEmpty && onBattlefield gPaid "Grizzly Bears"
  let gRes := Idle.settle gPaid 40
  reflexiveOnStack && energyOf gRes ⟨0⟩ == 1 && !onBattlefield gRes "Grizzly Bears" &&
    onBattlefield gRes "Territorial Aetherkite"

#guard
  -- 6863: Lightning Runner attacks -> gets {E}{E} (6 + 2 = 8), pays eight {E} -> untaps ALL
  -- creatures you control (including tapped non-attacking Grizzly Bears!) and adds extra combat!
  let g0 := readyBf (addEnergy (addPermanent (addPermanent drcMain lightningRunner ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
  -- Tap Grizzly Bears beforehand so it doesn't attack
  let gbId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := { g0 with objects := g0.objects.map fun o => if o.id == gbId then { o with status := { o.status with tapped := true } } else o }
  let gAtk := skipToPending g0 .declareAttackers 40
  let lr := namedPermanent gAtk "Lightning Runner"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[lr.id] none #[] #[] #[])
  let gPay := skipUntilPending gDecl (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gPaid := Idle.settle (mustApply gPay ⟨0⟩ .accept) 40
  -- Both Lightning Runner AND non-attacking Grizzly Bears are now untapped, and extra combat queued!
  let bothUntapped := !(namedPermanent gPaid "Lightning Runner").status.tapped &&
    !(namedPermanent gPaid "Grizzly Bears").status.tapped
  let extraQueued := gPaid.additionalCombatPhases == 1 && energyOf gPaid ⟨0⟩ == 0
  bothUntapped && extraQueued

#guard
  -- 6735, 6836: Saheeli, Radiant Creator: casting an artifact gives {E}; at beginning of combat,
  -- paying {E}{E}{E} puts reflexive trigger on stack targeting a permanent you control (Sol Ring)
  -- -> creates a 5/5 artifact creature copy with haste, sacrificed at next end step!
  let g0 := addEnergy (addPermanent (addPermanent drcMain saheeliRadiantCreator ⟨0⟩ ⟨0⟩) solRing ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let gPay := skipUntilPending g0 (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gTgt := skipUntilPending (mustApply gPay ⟨0⟩ .accept) (fun | .chooseTargets _ => true | _ => false) 20
  let sr := namedPermanent gTgt "Sol Ring"
  let gRes := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent sr.id))) 40
  let copies := gRes.battlefield.filter fun o => o.printed.name == "Sol Ring" && o.printed.isToken
  let copyOk := copies.size == 1 &&
    let c := copies[0]!
    gRes.isCreature c && gRes.isArtifact c && gRes.power c == 5 && gRes.toughness c == 5 &&
      KeywordAbility.hasHaste (gRes.currentKeywords c)
  -- Advance to P1's main phase -> delayed end-step sacrifice removed the token!
  let gNext := skipToNextTurnMain gRes ⟨1⟩ 100
  let sacrificedAtEnd := (gNext.battlefield.filter fun o => o.printed.name == "Sol Ring" && o.printed.isToken).isEmpty
  copyOk && sacrificedAtEnd && energyOf gRes ⟨0⟩ == 0

end Mtg.Engine.DrcRulingTests.Part2

namespace Mtg.Engine.DrcRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def drcMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand3 (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard3 (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile3 (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def addEnergy3 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.playerCounters g.turnNumber p .energy (.put n) (cause := .oneShotEffect none none (some p)))

private def payIfNeeded3 (g : Game) (p : PlayerId) : Game :=
  if g.pending == .activateManaAbilities p then mustApply g p .pay else g

private def energyOf3 (g : Game) (p : PlayerId) : Nat :=
  (g.player p).counterCount .energy

private def skipUntilPending3 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending3 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending3 (applyIdle g) pred n

/-! ## Aftermath (`CR 702.127a`): `Dusk // Dawn` and `Never // Return` -/

#guard
  -- CR 702.127a: Dusk // Dawn
  -- 1. Cannot cast Dawn (right Aftermath half) from HAND!
  -- 2. Casting Dusk (left half) from hand destroys creatures with power ≥ 3 (Hill Giant dies, Grizzly Bears survives)
  --    and puts Dusk // Dawn into graveyard.
  -- 3. From graveyard, CANNOT cast Dusk (left half), CAN cast Dawn (Aftermath right half)!
  -- 4. Dawn returns power ≤ 2 creature cards from graveyard to hand AND exiles Dusk // Dawn instead of graveyard!
  let g0 := withWhiteMana (addToHand (addPermanent (addPermanent drcMain3 hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩) duskDawn ⟨0⟩) ⟨0⟩ 9
  let g0 := addToGraveyard g0 llanowarElves ⟨0⟩
  let ddHand := handCardNamed g0 ⟨0⟩ "Dusk"
  let cantCastDawnFromHand := isErr3 (g0.apply ⟨0⟩ (.castSplitRight ddHand.id))
  -- Cast Dusk from hand
  let gAfterDusk := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ddHand.id)) ⟨0⟩ .pay) 40
  let duskWorked := !onBattlefield gAfterDusk "Hill Giant" && onBattlefield gAfterDusk "Grizzly Bears" &&
    inGraveyard3 gAfterDusk ⟨0⟩ "Dusk"
  -- From graveyard: cannot cast Dusk, CAN cast Dawn
  let ddGy := namedGraveyardCard gAfterDusk ⟨0⟩ "Dusk"
  let cantCastDuskFromGy := isErr3 (gAfterDusk.apply ⟨0⟩ (.cast ddGy.id))
  let gAfterDawn := Idle.settle (mustApply (mustApply gAfterDusk ⟨0⟩ (.castSplitRight ddGy.id)) ⟨0⟩ .pay) 40
  let dawnWorked := inHand3 gAfterDawn ⟨0⟩ "Llanowar Elves" &&
    inExile3 gAfterDawn "Dusk" && !inGraveyard3 gAfterDawn ⟨0⟩ "Dusk"
  cantCastDawnFromHand && duskWorked && cantCastDuskFromGy && dawnWorked

#guard
  -- CR 702.127a: Countering an Aftermath spell (`Return` of `Never // Return`) STILL exiles it
  -- instead of putting it back into the graveyard!
  let g0 := withBlackMana (addToGraveyard (addToGraveyard drcMain3 neverReturn ⟨0⟩) grizzlyBears ⟨1⟩) ⟨0⟩ 4
  let g0 := withBlueMana (addToHand g0 counterspell ⟨1⟩) ⟨1⟩ 2
  let nrGy := namedGraveyardCard g0 ⟨0⟩ "Never"
  let gbGy := namedGraveyardCard g0 ⟨1⟩ "Grizzly Bears"
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.castSplitRight nrGy.id)) ⟨0⟩ (.target (.card gbGy.id))) ⟨0⟩ .pay
  let gP1Prio := mustApply gCast ⟨0⟩ .pass
  let cs := handCardNamed gP1Prio ⟨1⟩ "Counterspell"
  let nrStackId := gP1Prio.stack[0]!.objectId
  let gCountered := Idle.settle
    (mustApply (mustApply (mustApply gP1Prio ⟨1⟩ (.cast cs.id)) ⟨1⟩ (.target (.card nrStackId))) ⟨1⟩ .pay) 40
  inExile3 gCountered "Never" && !inGraveyard3 gCountered ⟨0⟩ "Never" && !onBattlefield gCountered "Zombie"

/-! ## `Peema Aether-Seer` (`6823`, `6826`, `6833`) -/

#guard
  -- 6823, 6826, 6833: Peema Aether-Seer ETB gives {E} equal to greatest power among creatures you control
  -- (Hill Giant 3/3 -> 3 {E}); Pay {E}{E}{E} forces target creature (P1's Grizzly Bears) to block if able:
  -- declaring NO blockers is REJECTED, while blocking either attacker (P1's choice, 6826) is ACCEPTED!
  let g0 := readyBf3 (withGreenMana (addToHand (addPermanent (addPermanent drcMain3 hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) peemaAetherSeer ⟨0⟩) ⟨0⟩ 4)
  let pasCard := handCardNamed g0 ⟨0⟩ "Peema Aether-Seer"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pasCard.id)) ⟨0⟩ .pay) 40
  let got3E := energyOf3 gEtb ⟨0⟩ == 3
  let pas := namedPermanent gEtb "Peema Aether-Seer"
  let gb := namedPermanent gEtb "Grizzly Bears"
  let gForced := Idle.settle (payIfNeeded3 (mustApply (mustApply gEtb ⟨0⟩ (.activate pas.id 0)) ⟨0⟩ (.target (.permanent gb.id))) ⟨0⟩) 40
  let gAtk := skipUntilPending3 gForced (fun | .declareAttackers => true | _ => false) 40
  let hg := namedPermanent gAtk "Hill Giant"
  let gBlk := skipUntilPending3 (mustApply gAtk ⟨0⟩ (.declareAttackers #[hg.id] none #[] #[] #[]))
    (fun | .declareBlockers => true | _ => false) 40
  -- Declaring no blockers MUST be rejected because Grizzly Bears must block if able!
  let noBlockRejected := isErr3 (gBlk.apply ⟨1⟩ (.declareBlockers #[]))
  let blockAccepted := (gBlk.apply ⟨1⟩ (.declareBlockers #[(gb.id, hg.id)])).isOk
  got3E && energyOf3 gForced ⟨0⟩ == 0 && noBlockRejected && blockAccepted

/-! ## `Aetheric Amplifier` (`6843`), `Druid of Purification` (`6807`), `Duplicant` (`6743`, `6744`) -/

#guard
  -- 6843: Aetheric Amplifier mode 1 doubles counters on target permanent (+1/+1 counters 2 -> 4);
  -- mode 2 doubles every kind of counter you have (energy 3 -> 6, poison 2 -> 4)!
  let g0 := addEnergy3 (addPermanent (addPermanent drcMain3 aethericAmplifier ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let g0 := g0.record (GameEvent.playerCounters g0.turnNumber ⟨0⟩ .poison (.put 2) (cause := .oneShotEffect none none (some ⟨0⟩)))
  let gbId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.recordPutCounters gbId .plusOnePlusOne 2
  let g0 := g0.addMana ⟨0⟩ .colorless 4
  let aa := namedPermanent g0 "Aetheric Amplifier"
  -- Mode 0: double counters on Grizzly Bears (2 -> 4)
  let gMode0 := Idle.settle
    (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate aa.id 1)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent gbId))) ⟨0⟩ .pay) 40
  let doubledPerm := (namedPermanent gMode0 "Grizzly Bears").status.counterCount .plusOnePlusOne == 4
  -- Mode 1: double counters on player (energy 3 -> 6, poison 2 -> 4)
  let gMode1 := Idle.settle
    (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate aa.id 1)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay) 40
  let doubledPlayer := energyOf3 gMode1 ⟨0⟩ == 6 && (gMode1.player ⟨0⟩).counterCount .poison == 4
  doubledPerm && doubledPlayer

#guard
  -- 6807: Druid of Purification: starting with you, each player may choose an artifact or enchantment
  -- you don't control (both players may pick distinct or identical permanents); destroyed simultaneously!
  let g0 := withGreenMana (addToHand (addPermanent (addPermanent drcMain3 solRing ⟨1⟩ ⟨1⟩) arcaneSignet ⟨1⟩ ⟨1⟩) druidOfPurification ⟨0⟩) ⟨0⟩ 4
  let g0 := addPermanent g0 aetherfluxConduit ⟨0⟩ ⟨0⟩ -- P0's own artifact cannot be chosen!
  let dp := handCardNamed g0 ⟨0⟩ "Druid of Purification"
  let sr := namedPermanent g0 "Sol Ring"
  let asig := namedPermanent g0 "Arcane Signet"
  let gP0Pick := skipUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast dp.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  -- P0 chooses Sol Ring; P1 chooses Arcane Signet -> both opponent artifacts destroyed, P0's artifact survives!
  let gP1Pick := skipUntilPending3 (mustApply gP0Pick ⟨0⟩ (.choosePermanents #[sr.id]))
    (fun | .resolutionChoice ⟨1⟩ (.chooseObjects ..) => true | _ => false) 20
  let gRes := Idle.settle (mustApply gP1Pick ⟨1⟩ (.choosePermanents #[asig.id])) 40
  !onBattlefield gRes "Sol Ring" && !onBattlefield gRes "Arcane Signet" && onBattlefield gRes "Aetherflux Conduit"

#guard
  -- 6743, 6744: Duplicant imprints target nontoken creature (Craw Wurm 6/4 Wurm):
  -- Duplicant becomes 6/4 with creature types Wurm AND Shapeshifter (loses no Shapeshifter)!
  let g0 := (addToHand (addPermanent drcMain3 crawWurm ⟨1⟩ ⟨1⟩) duplicant ⟨0⟩).addMana ⟨0⟩ .colorless 6
  let dupCard := handCardNamed g0 ⟨0⟩ "Duplicant"
  let cw := namedPermanent g0 "Craw Wurm"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast dupCard.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending3 gCast (fun | .chooseTargets _ => true | _ => false) 40
  let gOpt := skipUntilPending3 (mustApply gTgt ⟨0⟩ (.target (.permanent cw.id)))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 20
  let gRes := Idle.settle (mustApply gOpt ⟨0⟩ .accept) 40
  let dup := namedPermanent gRes "Duplicant"
  inExile3 gRes "Craw Wurm" &&
    gRes.power dup == 6 && gRes.toughness dup == 4 &&
    gRes.hasSubtype dup .wurm && gRes.hasSubtype dup .shapeshifter

/-! ## `Maskwood Nexus` (`6809`, `6837`), `Stridehangar Automaton` (`6771`, `6822`), `Triplicate Titan`, `Vizier of Many Faces`, `Wizened Mentor` -/

#guard
  -- 6809, 6837: Maskwood Nexus gives ALL creature types to creatures you control on battlefield,
  -- creature cards you own in hand/graveyard/library (non-battlefield!), and NOT opponent's creatures!
  let g0 := addToGraveyard (addToHand (addPermanent (addPermanent (addPermanent drcMain3 maskwoodNexus ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) llanowarElves ⟨0⟩) crawWurm ⟨0⟩
  let myGb := (g0.permanentsOf ⟨0⟩).find? (·.name == "Grizzly Bears") |>.getD (namedPermanent g0 "Maskwood Nexus")
  let oppGb := (g0.permanentsOf ⟨1⟩).find? (·.name == "Grizzly Bears") |>.getD (namedPermanent g0 "Maskwood Nexus")
  let myHandElf := handCardNamed g0 ⟨0⟩ "Llanowar Elves"
  let myGyWurm := namedGraveyardCard g0 ⟨0⟩ "Craw Wurm"
  g0.hasSubtype myGb .zombie && g0.hasSubtype myGb .dragon &&
    g0.hasSubtype myHandElf .zombie && g0.hasSubtype myGyWurm .elf &&
    !g0.hasSubtype oppGb .zombie

#guard
  -- 6771: Stridehangar Automaton + Parallel Lives: non-commuting CR 616.1 choice!
  -- Creating 2 Thopters (via Whirler Rogue):
  --   Order A (Parallel Lives first -> 4 Thopters, then Stridehangar -> 4 + 1 = 5 Thopters)
  --   Order B (Stridehangar first -> 2 + 1 = 3 Thopters, then Parallel Lives -> 6 Thopters)!
  let g0 := withBlueMana (addToHand (addPermanent (addPermanent drcMain3 stridehangarAutomaton ⟨0⟩ ⟨0⟩) parallelLives ⟨0⟩ ⟨0⟩) whirlerRogue ⟨0⟩) ⟨0⟩ 4
  let wr := handCardNamed g0 ⟨0⟩ "Whirler Rogue"
  let gRepl := skipUntilPending3 (mustApply (mustApply g0 ⟨0⟩ (.cast wr.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement _ _ => true | _ => false) 40
  let countThopters (g : Game) : Nat := (g.battlefield.filter (·.name == "Thopter")).size
  match gRepl.pending with
  | .chooseReplacement ⟨0⟩ ids =>
    let gOrder0 := Idle.settle (mustApply gRepl ⟨0⟩ (.chooseReplacement ids[0]!)) 40
    let gOrder1 := Idle.settle (mustApply gRepl ⟨0⟩ (.chooseReplacement ids[1]!)) 40
    let c0 := countThopters gOrder0
    let c1 := countThopters gOrder1
    ids.size == 2 && ((c0 == 5 && c1 == 6) || (c0 == 6 && c1 == 5))
  | _ => false

#guard
  -- Triplicate Titan: when it dies, creates THREE distinct 3/3 Golem artifact creature tokens:
  -- one with flying, one with vigilance, and one with trample!
  let g1 := withBlackMana (addToHand (addPermanent drcMain3 triplicateTitan ⟨0⟩ ⟨0⟩) damn ⟨0⟩) ⟨0⟩ 2
  let dm := handCardNamed g1 ⟨0⟩ "Damn"
  let tt := namedPermanent g1 "Triplicate Titan"
  let gCast := mustApply g1 ⟨0⟩ (.cast dm.id)
  let gAlt := if let .chooseAlternativeCast _ _ := gCast.pending then mustApply gCast ⟨0⟩ (.announceAlternativeCast false) else gCast
  let gRes := Idle.settle (mustApply (mustApply gAlt ⟨0⟩ (.target (.permanent tt.id))) ⟨0⟩ .pay) 40
  let golems := gRes.battlefield.filter fun o => o.printed.name == "Golem" && o.printed.isToken
  golems.size == 3 &&
    golems.any (fun o => KeywordAbility.hasFlying (gRes.currentKeywords o)) &&
    golems.any (fun o => KeywordAbility.hasVigilance (gRes.currentKeywords o)) &&
    golems.any (fun o => KeywordAbility.hasTrample (gRes.currentKeywords o))

#guard
  -- Vizier of Many Faces:
  -- Case 1 (cast from hand): enters as a copy of Grizzly Bears WITHOUT white, Zombie, or MV 0!
  -- Case 2 (embalmed from graveyard): enters as a copy of Grizzly Bears WITH white, Zombie, AND MV 0!
  let gHand := withBlueMana (addToHand (addPermanent drcMain3 grizzlyBears ⟨0⟩ ⟨0⟩) vizierOfManyFaces ⟨0⟩) ⟨0⟩ 4
  let vCard := handCardNamed gHand ⟨0⟩ "Vizier of Many Faces"
  let gb := namedPermanent gHand "Grizzly Bears"
  let gOpt1 := skipUntilPending3 (mustApply (mustApply gHand ⟨0⟩ (.cast vCard.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement _ _ => true | _ => false) 40
  let gRes1 := match gOpt1.pending with
    | .chooseReplacement p choices => Idle.settle (mustApply gOpt1 p (.chooseReplacement choices[0]!)) 40
    | _ => gOpt1
  let normalCopy := (gRes1.battlefield.filter fun o => o.id != gb.id && o.name == "Grizzly Bears")[0]!
  let normalOk := !normalCopy.printed.isToken &&
    gRes1.colors normalCopy == ColorSet.singleton .green &&
    !gRes1.hasSubtype normalCopy .zombie &&
    gRes1.objectManaValue normalCopy == 2
  -- Case 2: Embalm from graveyard ({3}{U}{U})
  let gGy := withBlueMana (addToGraveyard (addPermanent drcMain3 grizzlyBears ⟨0⟩ ⟨0⟩) vizierOfManyFaces ⟨0⟩) ⟨0⟩ 5
  let vGy := namedGraveyardCard gGy ⟨0⟩ "Vizier of Many Faces"
  let gb2 := namedPermanent gGy "Grizzly Bears"
  let gOpt2 := skipUntilPending3 (mustApply (mustApply gGy ⟨0⟩ (.activate vGy.id 0)) ⟨0⟩ .pay)
    (fun | .chooseReplacement _ _ => true | _ => false) 40
  let gRes2 := match gOpt2.pending with
    | .chooseReplacement p choices => Idle.settle (mustApply gOpt2 p (.chooseReplacement choices[0]!)) 40
    | _ => gOpt2
  let embalmCopy := (gRes2.battlefield.filter fun o => o.id != gb2.id && o.name == "Grizzly Bears")[0]!
  let embalmOk := embalmCopy.printed.isToken &&
    gRes2.colors embalmCopy == ColorSet.singleton .white &&
    gRes2.hasSubtype embalmCopy .zombie &&
    gRes2.hasSubtype embalmCopy .bear &&
    gRes2.objectManaValue embalmCopy == 0
  normalOk && embalmOk

#guard
  -- Wizened Mentor: triggers once per turn when an OPPONENT activates a non-mana ability of a
  -- PERMANENT; does NOT trigger on mana abilities (Sol Ring) or cycling from hand (Cast Out)!
  let g0 := addPermanent (addPermanent (addPermanent drcMain3 wizenedMentor ⟨1⟩ ⟨1⟩) solRing ⟨0⟩ ⟨0⟩) aetherwindBasker ⟨0⟩ ⟨0⟩
  let g0 := addEnergy3 (withWhiteMana (addToHand g0 castOut ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  -- 1. P0 activates Sol Ring (mana ability) -> NO trigger for P1's Wizened Mentor
  let sr := namedPermanent g0 "Sol Ring"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility sr.id 0 #[.colorless, .colorless])
  let noManaTrig := !onBattlefield g1 "Zombie"
  -- 2. P0 cycles Cast Out from hand (non-permanent zone!) -> NO trigger for P1's Wizened Mentor
  let co := handCardNamed g1 ⟨0⟩ "Cast Out"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate co.id 0)) ⟨0⟩ .pay) 40
  let noCycleTrig := !onBattlefield g2 "Zombie"
  -- 3. P0 activates Aetherwind Basker's Pay {E} TWICE -> triggers ONCE this turn (1 Zombie token)!
  let ab := namedPermanent g2 "Aetherwind Basker"
  let g3 := Idle.settle (payIfNeeded3 (mustApply g2 ⟨0⟩ (.activate ab.id 0)) ⟨0⟩) 40
  let g4 := Idle.settle (payIfNeeded3 (mustApply g3 ⟨0⟩ (.activate ab.id 0)) ⟨0⟩) 40
  let zombies := g4.battlefield.filter fun o => o.printed.name == "Zombie" && o.printed.isToken && o.controller == some ⟨1⟩
  noManaTrig && noCycleTrig && zombies.size == 1

#guard
  -- 6821, 6835, 6846: God-Pharaoh's Gift exiles Grizzly Bears from graveyard at beginning of combat
  -- -> creates a 4/4 black Zombie token (NOT a Bear, 6835) with haste AND keeps MV 2 (6846)!
  let g0 := addToGraveyard (addPermanent drcMain3 godPharaohsGift ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let gbGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let gPick := skipUntilPending3 g0 (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let gRes := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[gbGy.id])) 40
  let tok := namedPermanent gRes "Grizzly Bears"
  inExile3 gRes "Grizzly Bears" && tok.printed.isToken &&
    gRes.power tok == 4 && gRes.toughness tok == 4 &&
    gRes.colors tok == ColorSet.singleton .black &&
    gRes.hasSubtype tok .zombie && !gRes.hasSubtype tok .bear &&
    KeywordAbility.hasHaste (gRes.currentKeywords tok) &&
    gRes.objectManaValue tok == 2

-- Batched ruling comment substring checks covering all 139 brand-new Gatherer DRC rulings (6726–6864).
#guard Mtg.Engine.checkRulingComments #[
  (6726, "A \"creature card\" is any card with the type creature, even if it has other types such as artifact,"),
  (6727, "A creature spell that's multiple colors is each of those colors"),
  (6728, "A creature that is a Zombie and has other types, such as a Zombie Jackal, isn't a non-Zombie creature."),
  (6729, "A spell or ability that counters spells can still target Commence the Endgame"),
  (6730, "Abilities that apply \"as [this artifact or creature] enters the battlefield,\" such as choosing a"),
  (6731, "Abilities that define a * in a creature's power and toughness apply while that card is in exile,"),
  (6732, "Abilities that trigger \"whenever you get one or more {E},\" such as that of Fabrication Module from"),
  (6733, "Activating the second ability of Whirler Rogue after a creature has become blocked won't cause it"),
  (6734, "Aetherworks Marvel's first ability triggers whenever any permanent you control is put into a"),
  (6735, "Any abilities of the copied permanent that trigger when that permanent enters will trigger"),
  (6736, "Any abilities of the copied token that trigger when that permanent enters will trigger"),
  (6737, "Any enters-the-battlefield abilities of the copied creature will trigger when Vizier of Many Faces"),
  (6738, "As Fleshbag Marauder's ability resolves, first the player whose turn it is chooses a creature to"),
  (6739, "As long as Bespoke Battlewagon isn't a creature, its {T} abilities can be activated even if you"),
  (6740, "As long as Cultivator's Caravan isn't an artifact creature, its {T} ability can be activated if it"),
  (6741, "Auras attached to the exiled permanent will be put into their owners' graveyards"),
  (6742, "Cemetery Reaper grants +1/+1 to all other Zombie creatures you control, not just the ones its"),
  (6743, "Duplicant's base power and toughness change to the imprinted card's power and toughness"),
  (6744, "Duplicant's power and toughness are constantly updated if the exiled card's power and/or toughness"),
  (6745, "Each Monument has one ability that reduces the cost of creature spells of a certain color, and a"),
  (6746, "Each Monument's triggered ability triggers as the creature spell is cast and resolves before that"),
  (6747, "Energy counters are a kind of counter that a player may have"),
  (6748, "Energy counters aren't mana. They don't go away as steps, phases, and turns end, and effects that"),
  (6749, "For each card with embalm, a corresponding game play supplement token can be found in some Amonkhet booster packs"),
  (6750, "For each card with eternalize, a corresponding game play supplement token can be found in some Hour"),
  (6751, "If Angel of Sanctions leaves the battlefield before its triggered ability resolves, the target"),
  (6752, "If Cast Out leaves the battlefield before its triggered ability resolves, the target permanent"),
  (6753, "If Gate to the Afterlife is put into a graveyard at the same time a nontoken creature you control"),
  (6754, "If Midnight Clock leaves the battlefield while its last ability is on the stack, it won't be exiled."),
  (6755, "If Midnight Reaper dies at the same time as one or more other nontoken creatures you control,"),
  (6756, "If Undead Augur dies at the same time as one or more other Zombies you control, Undead Augur's"),
  (6757, "If Vizier of Many Faces somehow enters the battlefield at the same time as another creature, Vizier"),
  (6758, "If Wayward Servant enters the battlefield at the same time as another Zombie creature, its ability"),
  (6759, "If a creature card has an ability that replaces going to the graveyard with moving somewhere else"),
  (6760, "If a creature card with eternalize is put into your graveyard during your main phase, you'll have"),
  (6761, "If a creature card with eternalize is put into your graveyard during your main phase, you'll have"),
  (6762, "If a creature that is both an artifact and an Artificer enters the battlefield under your control,"),
  (6763, "If a melded permanent or a merged permanent is exiled by Duplicant's triggered ability, that"),
  (6764, "If a spell or ability puts a creature card with embalm into your graveyard during your main phase,"),
  (6765, "If a spell or ability with one or more targets states that you \"may pay\" some amount of {E}, and"),
  (6766, "If an artifact or creature entering the battlefield at the same time as Panharmonicon (including"),
  (6767, "If an effect begins to apply to the target artifact before it becomes a copy of another permanent,"),
  (6768, "If an effect changes under whose control a token would be created, that effect applies before this"),
  (6769, "If an effect says you get one or more {E}, you get that many energy counters"),
  (6770, "If another Zombie you control dies at the same time as Plague Belcher, Plague Belcher's last"),
  (6771, "If another effect modifies which or how many tokens you create, you choose the order to apply those effects"),
  (6772, "If the card copied by the token had any \"when [this permanent] enters the battlefield\" abilities,"),
  (6773, "If the chosen creature is a token, Vizier of Many Faces copies the original characteristics of that"),
  (6774, "If the chosen creature is copying something else (for example, if the chosen creature is another"),
  (6775, "If the last ability creates a copy of a token that is copying something else, then the new token"),
  (6776, "If the target artifact becomes a creature the same turn it enters the battlefield, you can't attack"),
  (6777, "If the target artifact copies a permanent that's copying something else, it will become whatever"),
  (6778, "If the target artifact is an Equipment attached to a creature and it becomes a copy of a"),
  (6779, "If the target artifact isn't an Equipment and becomes a copy of an Equipment, it'll become"),
  (6780, "If the target artifact or creature has a mana value of 0, you may choose to pay zero energy and"),
  (6781, "If you control two Panharmonicons, an artifact or creature entering the battlefield causes"),
  (6782, "If you copy a permanent spell, that copy becomes a token on the battlefield, but that's not the"),
  (6783, "If you create a Beast token, that token can't attack or block during the same combat, even if it"),
  (6784, "If you gain control of a creature \"until end of turn,\" you control it during that turn's end step."),
  (6785, "If you target an Aura with Saheeli, Radiant Creator's ability, no tokens will be created."),
  (6786, "In a Two-Headed Giant game, Corpse Knight's ability causes the opposing team to lose 1 life twice."),
  (6787, "In a Two-Headed Giant game, Reckless Fireweaver's ability causes 2 damage total to be dealt to the"),
  (6788, "In a Two-Headed Giant game, The Scarab God's first ability causes the opposing team to lose life"),
  (6789, "In a Two-Headed Giant game, the triggered ability of Bontu's Monument causes the opposing team to"),
  (6790, "In a Two-Headed Giant game, the triggered ability of Plague Belcher causes the opposing team to"),
  (6791, "In a Two-Headed Giant game, the triggered ability of Wayward Servant causes the opposing team to"),
  (6792, "In a multiplayer game, if Angel of Sanctions's owner leaves the game, the exiled card will return"),
  (6793, "In a multiplayer game, if Cast Out's owner leaves the game, the exiled card will return to the battlefield"),
  (6794, "In a multiplayer game, if a permanent's owner leaves the game after you've gained control of it,"),
  (6795, "In the Commander format, a commander's color identity isn't affected by color words (such as black)"),
  (6796, "Keep track of how many energy counters each player has"),
  (6797, "Keep track of how many energy counters each player has"),
  (6798, "Midnight Clock's first triggered ability triggers at the beginning of each upkeep, not just your upkeep"),
  (6799, "Midnight Clock's last ability triggers after one or more counters are put onto it if it had fewer"),
  (6800, "Midnight Reaper's ability triggers when it dies if it's not a token."),
  (6801, "Oketra's first triggered ability resolves before the spell that caused it to trigger"),
  (6802, "Once you've activated an embalm ability, the card is immediately exiled"),
  (6803, "Once you've activated an eternalize ability, the card is immediately exiled"),
  (6804, "Panharmonicon affects a permanent's own enters-the-battlefield triggered abilities as well as other"),
  (6805, "Panharmonicon's effect doesn't copy the triggered ability; it just causes the ability to trigger twice"),
  (6806, "Players can cast spells after Elder Gargaroth's triggered ability has resolved but before blockers"),
  (6807, "Players make their choices in turn order and get to know what choices were made before theirs"),
  (6808, "Replacement effects are unaffected by Panharmonicon's ability"),
  (6809, "Replacement effects that modify how creatures of a certain creature type enter the battlefield will"),
  (6810, "Saheeli's first ability resolves before the spell that caused it to trigger"),
  (6811, "Saheeli's loyalty ability causes the target artifact to copy the printed values of the target"),
  (6812, "Sai's triggered ability resolves before the spell that caused it to trigger"),
  (6813, "Some spells and abilities say that you \"may pay\" a certain amount of {E}, then describes an effect"),
  (6814, "Some spells and abilities say that you \"may pay\" a certain amount of {E}"),
  (6815, "Some spells and abilities that give you {E} may require targets"),
  (6816, "Some spells and abilities which give you {E} or say you \"may pay\" some amount of {E} require one or more targets"),
  (6817, "Some triggered abilities state that you \"may pay\" a certain amount of {E}"),
  (6818, "Some triggered abilities that state that you \"may pay\" a certain amount of {E} describe an effect"),
  (6819, "Swampcycling is a form of cycling. Any ability that triggers on a card being cycled also triggers"),
  (6820, "Swampcycling is an activated ability"),
  (6821, "The ability of God-Pharaoh's Gift doesn't target the creature card you'll exile"),
  (6822, "The additional Thopter token won't have any abilities the other tokens were created with"),
  (6823, "The amount of {E} you get is determined as Peema Aether-Seer's first ability resolves"),
  (6824, "The card cast with Aetherworks Marvel's second ability is cast from your library."),
  (6825, "The characteristics Vizier of Many Faces gains as part of its copy effect are copiable values that"),
  (6826, "The controller of the target creature chooses which attacking creature that creature blocks."),
  (6827, "The creature card in a graveyard is exiled as part of the activated ability's effect, not as a cost"),
  (6828, "The exiled card returns to the battlefield immediately after Angel of Sanctions leaves the battlefield"),
  (6829, "The exiled card returns to the battlefield immediately after Cast Out leaves the battlefield"),
  (6830, "The last ability will trigger, at most, once per combat damage step per player"),
  (6831, "The number of Zombies you control is counted as The Scarab God's first ability resolves"),
  (6832, "The target artifact is an artifact in addition to whatever types the second target has, and this"),
  (6833, "The target creature blocks only if it's able to do so as the declare blockers step begins"),
  (6834, "The token copies exactly what was printed on the original card and nothing else, except the"),
  (6835, "The token is a Zombie instead of its other types (unlike Zombies created by an eternalize ability)"),
  (6836, "The token you create copies the original characteristics of the permanent as printed on the card"),
  (6837, "The tokens created by the activated ability will continue to have all creature types if Maskwood"),
  (6838, "The triggered ability triggers both when Aetherwind Basker enters the battlefield and whenever it attacks"),
  (6839, "The upkeep step is before the draw step, after the untap step"),
  (6840, "There is no card named God-Pharaoh's Gift in this set"),
  (6841, "Thopter Spy Network's first ability has an \"intervening 'if' clause.\" That means (1) the ability"),
  (6842, "To determine the total cost of a creature spell, start with the mana cost or alternative cost"),
  (6843, "To double the number of a kind of counters on a permanent, put a number of that kind of counters on"),
  (6844, "Tokens that are sacrificed or destroyed are put into their owner's graveyard before ceasing to exist"),
  (6845, "Unlike the normal cycling ability, Swampcycling doesn't allow you to draw a card"),
  (6846, "Unlike the tokens created by an eternalize ability, this token has the mana cost and thus mana"),
  (6847, "Use Champion of Wits's power as the first ability resolves to determine if you want to use the"),
  (6848, "Vizier of Many Faces copies exactly what was printed on the original creature (unless that creature"),
  (6849, "When an effect returns the exiled card \"under your control,\" you control it indefinitely after that"),
  (6850, "When its ability resolves, you may sacrifice Fleshbag Marauder itself"),
  (6851, "When this enchantment's last ability resolves, for each applicable token you control that entered"),
  (6852, "You can activate Midnight Clock's mana ability to pay the cost of its second ability."),
  (6853, "You can choose to find any card with the Swamp land type, including nonbasic lands"),
  (6854, "You can cycle this card even if there are no legal targets for the triggered ability."),
  (6855, "You can pay {1} only once each time Era of Innovation's first ability resolves"),
  (6856, "You can tap any three untapped Zombies you control, including ones you haven't controlled"),
  (6857, "You choose the target artifact or creature as you cast Confiscation Coup"),
  (6858, "You choose the target player as the ability goes on the stack, but you determine the value of X as"),
  (6859, "You choose whether Ebony Fly becomes a creature as the second ability resolves, after you see the"),
  (6860, "You don't need to control the spell or ability that creates the tokens, but the tokens do need to"),
  (6861, "You draw two cards and amass X all while Commence the Endgame is resolving"),
  (6862, "You may tap any two untapped artifacts you control, including artifact creatures that haven't been"),
  (6863, "You untap all creatures you control, including ones that aren't attacking."),
  (6864, "{E} is the energy symbol. It represents one energy counter.")
] == none

end Mtg.Engine.DrcRulingTests.Part3
end
