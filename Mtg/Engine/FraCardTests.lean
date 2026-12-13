import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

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
