import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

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
#guard (fraRuling 774).comment.contains "stays outside the game"
#guard (fraRuling 775).comment.contains "must come from your sideboard"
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
#guard (fraRuling 803).comment.contains "none of its other effects will happen"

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
#guard (fraRuling 806).comment.contains "you must choose 0 as the value for X"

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
#guard (fraRuling 885).comment.contains "removed in pairs"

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
#guard (fraRuling 759).comment.contains "-1/-1 counters on it when it dies"
#guard (fraRuling 760).comment.contains "-1/-1 counters are put on Graft Surgeon"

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
#guard (fraRuling 861).comment.contains "attacks a player alone"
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

end Mtg.Engine.FraCardTests2.Part2
