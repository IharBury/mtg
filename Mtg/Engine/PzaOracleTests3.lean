import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Teenage Mutant Ninja Turtles Source Material (PZA) judge rulings (part 3)

Live `Game` checks for official Gatherer PZA Oracle rulings (`4143–4170`):
- `Rhythm of the Wild` (`4143–4151`): uncounterable creature spells can still be
  targeted by counterspells whose additional effects resolve; riot choices
  persist after losing riot; noncreature becoming creature later gets no ETB
  riot; noncreature entering as creature gets riot while creature entering as
  noncreature doesn't; replacement effect (no stack response); counter
  prevention forces haste; haste persists past EOT and control change; multiple
  riot instances offer independent choices; simultaneous leave of Rhythm of the
  Wild still grants riot.
- `Waves of Aggression` (`4152–4157`): retrace casts from graveyard with land
  discard; sorcery timing enforced; returns to graveyard on resolution or
  counter; active player has immediate priority to retrace again; untaps
  creatures that attacked in earlier combats; outside main phase untaps without
  adding extra phases.
- `Arcbound Ravager` (`4158`): dying to `−1/−1` counters uses pre-departure LKI
  `+1/+1` counters for Modular before SBA 704.5q annihilation.
- `Conqueror's Flail` (`4159–4161`): continuous color count updates (lethal
  damage & 0-toughness SBA); caps at `+5/+5`; activating Equip to move doesn't
  open a window for opponent spells on your turn.
- `Shadowspear` (`4162–4164`): `{1}` usable unequipped; only affects opponent
  permanents already present with those abilities at resolution; marked damage
  destroys formerly indestructible creature after resolution.
- `Sword of Sinew and Steel` (`4165`): full protection from black and red
  (blocking, targeting, attaching, damage) while allowing non-targeted black
  board wipes, plus combat damage planeswalker/artifact destruction.
- `Umezawa's Jitte` (`4166–4170`): modal choice made on activation; `−1/−1` mode
  requires target at activation; `+2/+2` mode legal while unequipped and does
  nothing if unequipped at resolution; moving Jitte pumps the newly equipped
  creature; leaving battlefield before resolution pumps the most recently
  equipped creature via LKI.
-/

namespace Mtg.Engine.PzaRulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def pzaMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def counterAndDrawSpell : CardDef :=
  fromOracle [
    "Dismiss Test",
    "{1}{U}",
    "Instant",
    "Counter target spell. Draw a card."
  ]

private def destroyEnchantment3 : CardDef :=
  fromOracle [
    "Naturalize Test",
    "{1}{G}",
    "Instant",
    "Destroy target enchantment."
  ]

private def stealCreatureSpell : CardDef :=
  fromOracle [
    "Control Magic Test",
    "{2}{U}",
    "Sorcery",
    "Gain control of target creature."
  ]

private def animateArtifactsEnchantment : CardDef :=
  fromOracle [
    "Animate Gears",
    "{2}{U}",
    "Enchantment",
    "Each noncreature artifact is a 2/2 artifact creature."
  ]

private def animateEnchantmentsStatic : CardDef :=
  fromOracle [
    "Opalesce Test",
    "{2}{W}",
    "Enchantment",
    "Each other enchantment is a creature in addition to its other types and has base power and toughness 2/2."
  ]

private def animateArtifactSpell : CardDef :=
  fromOracle [
    "Wake Artifact",
    "{U}",
    "Instant",
    "Target artifact becomes a 2/2 artifact creature until end of turn."
  ]

private def plainArtifact : CardDef :=
  fromOracle [
    "Brass Bauble",
    "{1}",
    "Artifact"
  ]

private def impendingCreature : CardDef :=
  fromOracle [
    "Slumbering Giant",
    "{4}{R}",
    "Enchantment Creature — Giant",
    "5/5",
    "Impending 3—{1}{R}"
  ]

private def cantHavePlusOneEnchantment : CardDef :=
  { name := "No Counters Aura"
    manaCost := { symbols := #[.generic 2, .colored .white] }
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.game (.cantHaveCountersPutOn
      { zones := .battlefield, pred := .hasType .creature } (some .plusOnePlusOne)))] }

private def devourCreature : CardDef :=
  fromOracle [
    "Ravenous Devourer",
    "{2}{G}",
    "Creature — Beast",
    "2/2",
    "Devour 1"
  ]

private def giveFlashEnchantment : CardDef :=
  fromOracle [
    "Sorcery Flash Ward",
    "{2}{U}",
    "Enchantment",
    "You may cast sorcery spells as though they had flash."
  ]

private def minusCountersSpell : CardDef :=
  fromOracle [
    "Blight Drop",
    "{1}{B}",
    "Instant",
    "Put two -1/-1 counters on target creature."
  ]

private def artifactBear3 : CardDef :=
  fromOracle [
    "Chrome Bear",
    "{2}",
    "Artifact Creature — Bear",
    "2/2"
  ]

private def fiveColorPermanents : Array CardDef := #[
  fromOracle ["White Relic", "{W}", "Artifact"],
  fromOracle ["Blue Relic", "{U}", "Artifact"],
  fromOracle ["Black Relic", "{B}", "Artifact"],
  fromOracle ["Red Relic", "{R}", "Artifact"],
  fromOracle ["Green Relic", "{G}", "Artifact"]
]

private def goldMulticolorPerm : CardDef :=
  fromOracle ["Gold Idol", "{W}{U}{B}{R}{G}", "Artifact"]

private def indestructibleBear : CardDef :=
  fromOracle [
    "Steel Bear",
    "{2}{W}",
    "Creature — Bear",
    "2/2",
    "Indestructible"
  ]

private def hexproofBear : CardDef :=
  fromOracle [
    "Veiled Bear",
    "{2}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof"
  ]

private def grantIndestructibleSpell : CardDef :=
  fromOracle [
    "Shield Up",
    "{W}",
    "Instant",
    "Target creature gains indestructible until end of turn."
  ]

private def blackBlocker : CardDef :=
  fromOracle [
    "Black Knight Test",
    "{B}",
    "Creature — Knight",
    "2/2"
  ]

private def blackAura : CardDef :=
  fromOracle [
    "Dark Curse",
    "{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets -1/-1."
  ]

private def redSweepSpell : CardDef :=
  fromOracle [
    "Red Wave",
    "{1}{R}",
    "Sorcery",
    "Red Wave deals 2 damage to each creature."
  ]

private def blackKillSpell : CardDef :=
  fromOracle [
    "Dark Bolt",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testWalker3 : CardDef :=
  fromOracle [
    "Target Walker",
    "{2}{W}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3"
  ]

private def instantAttachSpell : CardDef :=
  fromOracle [
    "Magnetic Shift",
    "{R}",
    "Instant",
    "Attach target Equipment you control to target creature you control."
  ]

private def destroyArtifactSpell : CardDef :=
  fromOracle [
    "Shatter Test",
    "{1}{R}",
    "Instant",
    "Destroy target artifact."
  ]

private def toDeclareAttackers3 (g : Game) : Game :=
  passBoth (skipTo g .beginningOfCombat 80)

private def chooseRiotPlusOne (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c => match c.kind with | .riotPlusOneCounter _ => true | _ => false) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def chooseRiotHaste (g : Game) (p : PlayerId) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? (fun c => match c.kind with | .riotHaste _ => true | _ => false) with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

/-! ## `4143–4151` — `Rhythm of the Wild` (uncounterable creatures; Riot replacement semantics) -/

#guard (pzaRuling 4143).comment.contains "additional effects of that spell or ability will still happen"
#guard (pzaRuling 4144).comment.contains "keeps its +1/+1 counter or haste even if it loses riot"
#guard (pzaRuling 4145).comment.contains "too late for the replacement effect to have any effect"
#guard (pzaRuling 4146).comment.contains "entering the battlefield as a creature will have riot"
#guard (pzaRuling 4147).comment.contains "Players can't respond to your choice"
#guard (pzaRuling 4148).comment.contains "can't have a +1/+1 counter put onto it, it gains haste"
#guard (pzaRuling 4149).comment.contains "gains haste indefinitely"
#guard (pzaRuling 4150).comment.contains "two instances of riot"
#guard (pzaRuling 4151).comment.contains "leaves the battlefield at the same time"

#guard
  -- 4143: Opponent can target P0's creature spell with Dismiss Test ("Counter target spell. Draw a card.");
  -- the creature spell isn't countered, resolves onto the battlefield, AND opponent still draws a card!
  let g0 := addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 6) ⟨1⟩ 6) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  let gCast := castFra g0 grizzlyBears [] ⟨0⟩
  let bearSpellId := gCast.stack.back!.objectId
  let hOpp0 := handSize gCast ⟨1⟩
  let gPass := mustApply gCast ⟨0⟩ .pass
  let gCtr := castFra gPass counterAndDrawSpell [.target (.card bearSpellId)] ⟨1⟩
  -- Resolve Dismiss Test -> P1 draws a card, Grizzly Bears stays on stack -> resolve Grizzly Bears -> choose Riot!
  let gAfterDismiss := passBoth gCtr
  let oppDrew := handSize gAfterDismiss ⟨1⟩ == hOpp0 + 1
  let bearStillOnStack := gAfterDismiss.stack.size == 1
  let gBearPrompt := passBoth gAfterDismiss
  let gBearIn := chooseRiotPlusOne gBearPrompt ⟨0⟩
  oppDrew && bearStillOnStack && onBattlefield gBearIn "Grizzly Bears" &&
    (namedPermanent gBearIn "Grizzly Bears").status.plusOnePlusOne == 1

#guard
  -- 4144, 4147, 4149: Riot is a replacement effect (no stack object for the choice; creature enters
  -- directly with +1/+1 counter or haste). After Rhythm of the Wild is destroyed (creature loses riot),
  -- it keeps its +1/+1 counter or haste, AND haste persists past end of turn and across control change!
  let g0 := addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 10) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  -- Creature 1 chooses +1/+1 counter; no stack trigger created (4147)
  let gC1 := chooseRiotPlusOne (passBoth (castFra g0 grizzlyBears [] ⟨0⟩)) ⟨0⟩
  let noStackAfterRiot := gC1.stack.isEmpty && gC1.waitingTriggers.isEmpty
  -- Creature 2 chooses haste
  let gC2 := chooseRiotHaste (passBoth (castFra gC1 hillGiant [] ⟨0⟩)) ⟨0⟩
  -- Destroy Rhythm of the Wild -> both lose Riot, yet Bear keeps +1/+1 counter and Giant keeps haste (4144)
  let rotwId := (namedPermanent gC2 "Rhythm of the Wild").id
  let gNoRotw := resolved (castFra gC2 destroyEnchantment3 [.target (.permanent rotwId)] ⟨0⟩)
  let bearKeptCounter := (namedPermanent gNoRotw "Grizzly Bears").status.plusOnePlusOne == 1
  let giantKeptHaste := gNoRotw.hasHaste (namedPermanent gNoRotw "Hill Giant") &&
    !gNoRotw.hasSimpleKeyword (namedPermanent gNoRotw "Hill Giant") (.mechanic .riot)
  -- Advance to P1's main phase (past end of turn) and have P1 steal Hill Giant -> STILL has haste (4149)!
  let gP1 := skipTo (passBoth gNoRotw) .precombatMain 60
  let giantId := (namedPermanent gP1 "Hill Giant").id
  let gStolen := resolved (castFra (everyColor gP1 ⟨1⟩ 6) stealCreatureSpell [.target (.permanent giantId)] ⟨1⟩)
  let stillHasteAfterEotAndSteal :=
    gStolen.controllerOf (namedPermanent gStolen "Hill Giant") == some ⟨1⟩ &&
    gStolen.hasHaste (namedPermanent gStolen "Hill Giant")
  noStackAfterRiot && bearKeptCounter && giantKeptHaste && stillHasteAfterEotAndSteal

#guard
  -- 4145 & 4146:
  -- (a) Plain artifact entering while Rhythm of the Wild is out gets NO riot; animating it later
  --     gives it riot in Layer 6, but too late for any counter or haste (4145).
  -- (b) With Animate Gears out, plain artifact enters AS A CREATURE -> DOES get riot (4146a)!
  -- (c) Impending creature cast for impending cost enters as noncreature enchantment -> NO riot (4146b)!
  let g0 := addPermanent (everyColor pzaMain3 ⟨0⟩ 10) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  -- (a) Brass Bauble enters as noncreature -> no prompt, no counter, no haste
  let gA1 := resolved (castFra g0 plainArtifact [] ⟨0⟩)
  let baubleId := (namedPermanent gA1 "Brass Bauble").id
  let gA2 := resolved (castFra gA1 animateArtifactSpell [.target (.permanent baubleId)] ⟨0⟩)
  let baubleAfter := namedPermanent gA2 "Brass Bauble"
  let lateAnimateOk := gA2.hasSimpleKeyword baubleAfter (.mechanic .riot) &&
    baubleAfter.status.plusOnePlusOne == 0 && !gA2.hasHaste baubleAfter
  -- (b) Animate Gears makes noncreature artifacts enter as creatures -> Brass Bauble gets Riot!
  let gB0 := addPermanent g0 animateArtifactsEnchantment ⟨0⟩ ⟨0⟩
  let gB1 := passBoth (castFra gB0 plainArtifact [] ⟨0⟩)
  let promptedForAnimated := match gB1.pending with | .chooseReplacement .. => true | _ => false
  let gB2 := chooseRiotPlusOne gB1 ⟨0⟩
  let animatedGotCounter := (namedPermanent gB2 "Brass Bauble").status.plusOnePlusOne == 1
  -- (c) Slumbering Giant cast with Impending 3 enters as noncreature -> NO Riot prompt!
  let gC0 := addToHand g0 impendingCreature ⟨0⟩
  let slId := (handCardNamed gC0 ⟨0⟩ "Slumbering Giant").id
  let gC1 := passBoth (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast slId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)
  let impendingNoRiot := gC1.pending == .none &&
    !gC1.isCreature (namedPermanent gC1 "Slumbering Giant") &&
    (namedPermanent gC1 "Slumbering Giant").status.plusOnePlusOne == 0 &&
    !gC1.hasHaste (namedPermanent gC1 "Slumbering Giant")
  lateAnimateOk && promptedForAnimated && animatedGotCounter && impendingNoRiot

#guard
  -- 4148: When creatures can't have +1/+1 counters put on them, Riot automatically grants haste!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 6) rhythmOfTheWild ⟨0⟩ ⟨0⟩) cantHavePlusOneEnchantment ⟨1⟩ ⟨1⟩
  let g1 := passBoth (castFra g0 grizzlyBears [] ⟨0⟩)
  g1.pending == .none &&
    (namedPermanent g1 "Grizzly Bears").status.plusOnePlusOne == 0 &&
    g1.hasHaste (namedPermanent g1 "Grizzly Bears")

#guard
  -- 4150: Two Rhythm of the Wilds grant two instances of Riot ->
  -- (a) 2 +1/+1 counters, (b) 1 +1/+1 counter + haste, (c) haste twice.
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) rhythmOfTheWild ⟨0⟩ ⟨0⟩) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  let gPrompt := passBoth (castFra g0 grizzlyBears [] ⟨0⟩)
  let gTwoCnt := chooseRiotPlusOne (chooseRiotPlusOne gPrompt ⟨0⟩) ⟨0⟩
  let gOneEach := chooseRiotHaste (chooseRiotPlusOne gPrompt ⟨0⟩) ⟨0⟩
  let gTwoHaste := chooseRiotHaste (chooseRiotHaste gPrompt ⟨0⟩) ⟨0⟩
  (namedPermanent gTwoCnt "Grizzly Bears").status.plusOnePlusOne == 2 &&
    !gTwoCnt.hasHaste (namedPermanent gTwoCnt "Grizzly Bears") &&
    (namedPermanent gOneEach "Grizzly Bears").status.plusOnePlusOne == 1 &&
    gOneEach.hasHaste (namedPermanent gOneEach "Grizzly Bears") &&
    (namedPermanent gTwoHaste "Grizzly Bears").status.plusOnePlusOne == 0 &&
    gTwoHaste.hasHaste (namedPermanent gTwoHaste "Grizzly Bears")

#guard
  -- 4151: Rhythm of the Wild (animated as a creature via Opalesce Test) leaves the battlefield
  -- as part of the entering creature's Devour replacement effect -> entering creature STILL gets Riot!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) animateEnchantmentsStatic ⟨0⟩ ⟨0⟩) rhythmOfTheWild ⟨0⟩ ⟨0⟩
  let rotwId := (namedPermanent g0 "Rhythm of the Wild").id
  let gPrompt := passBoth (castFra g0 devourCreature [] ⟨0⟩)
  -- First choose to devour Rhythm of the Wild (the only other creature -> devour finishes automatically),
  -- then choose Riot! Rhythm of the Wild leaves as part of the ETB replacement, yet Devourer STILL gets Riot!
  let gDevSac := mustApply gPrompt ⟨0⟩ (.choosePermanents #[rotwId])
  let gFinal := chooseRiotHaste gDevSac ⟨0⟩
  !onBattlefield gFinal "Rhythm of the Wild" &&
    onBattlefield gFinal "Ravenous Devourer" &&
    (namedPermanent gFinal "Ravenous Devourer").status.plusOnePlusOne == 1 &&
    gFinal.hasHaste (namedPermanent gFinal "Ravenous Devourer")

/-! ## `4152–4157` — `Waves of Aggression` (retrace cost/timing/repeat/priority; untap earlier attackers; non-main phase) -/

#guard (pzaRuling 4152).comment.contains "discard a land card in addition to any other costs"
#guard (pzaRuling 4153).comment.contains "follows the normal timing rules for its card type"
#guard (pzaRuling 4154).comment.contains "put back into your graveyard. You may use the retrace ability to cast it again"
#guard (pzaRuling 4155).comment.contains "active player has priority after the spell resolves"
#guard (pzaRuling 4156).comment.contains "not just those that attacked during the most recent combat phase"
#guard (pzaRuling 4157).comment.contains "No new phases are created"

#guard
  -- 4152 & 4153: Retrace casts Waves of Aggression from graveyard by discarding a land card;
  -- rejected without a land card in hand (4152), and rejected on opponent's turn (sorcery timing, 4153).
  let g0 := addToGraveyard (everyColor pzaMain3 ⟨0⟩ 10) wavesOfAggression ⟨0⟩
  let wId := (namedGraveyardCard g0 ⟨0⟩ "Waves of Aggression").id
  let noLandRejected := isErr3 (g0.apply ⟨0⟩ (.cast wId))
  let gWithLand := addToHand g0 mountain ⟨0⟩
  let landId := (handCardNamed gWithLand ⟨0⟩ "Mountain").id
  let gCast := mustApply (mustApply (mustApply gWithLand ⟨0⟩ (.cast wId)) ⟨0⟩ .pay) ⟨0⟩ (.discard landId)
  let castFromGyOk := gCast.stack.size == 1 && inGraveyard gCast ⟨0⟩ "Mountain"
  -- 4153: On opponent's turn, P0 cannot cast Waves of Aggression from graveyard via retrace
  let gOppTurn := skipTo (passBoth gWithLand) .precombatMain 60
  let gOppPass := mustApply (everyColor gOppTurn ⟨0⟩ 10) ⟨1⟩ .pass
  let wIdOpp := (namedGraveyardCard gOppPass ⟨0⟩ "Waves of Aggression").id
  let sorceryTimingBlocked := isErr3 (gOppPass.apply ⟨0⟩ (.cast wIdOpp))
  noLandRejected && castFromGyOk && sorceryTimingBlocked

#guard
  -- 4154 & 4155: After Waves of Aggression cast via retrace resolves, it returns to graveyard and
  -- active player P0 immediately has priority to retrace it again before P1 can act!
  let g0 := addToHand (addToHand (addToGraveyard (everyColor pzaMain3 ⟨0⟩ 15) wavesOfAggression ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩
  let wId1 := (namedGraveyardCard g0 ⟨0⟩ "Waves of Aggression").id
  let mtnId := (handCardNamed g0 ⟨0⟩ "Mountain").id
  let gCast1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast wId1)) ⟨0⟩ .pay) ⟨0⟩ (.discard mtnId)
  let gRes1 := passBoth gCast1
  -- Active player P0 immediately holds priority AND Waves is back in P0's graveyard!
  let activeHasPriority := gRes1.priority == ⟨0⟩ && inGraveyard gRes1 ⟨0⟩ "Waves of Aggression"
  -- P0 immediately retraces it a second time discarding Forest!
  let wId2 := (namedGraveyardCard gRes1 ⟨0⟩ "Waves of Aggression").id
  let forId := (handCardNamed gRes1 ⟨0⟩ "Forest").id
  let gCast2 := mustApply (mustApply (mustApply gRes1 ⟨0⟩ (.cast wId2)) ⟨0⟩ .pay) ⟨0⟩ (.discard forId)
  let retracedAgain := gCast2.stack.size == 1 && !inGraveyard gCast2 ⟨0⟩ "Waves of Aggression"
  activeHasPriority && retracedAgain

#guard
  -- 4156: Bear attacks in Combat 1 (tapped). Waves #1 untaps Bear and grants Combat 2 + Main 3.
  -- Bear taps again (e.g., stays tapped via attack/tap) and does NOT attack in Combat 2 (Giant attacks instead).
  -- Waves #2 in Main 3 STILL untaps Bear because Bear attacked earlier this turn!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 20) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let gAtk1 := toDeclareAttackers3 g0
  let bearId := (namedPermanent gAtk1 "Grizzly Bears").id
  let giantId := (namedPermanent gAtk1 "Hill Giant").id
  let gC1 := Idle.settle (mustApply gAtk1 ⟨0⟩ (.declareAttackers #[bearId])) 20
  let gMain2 := skipTo gC1 .postcombatMain 40
  let gW1 := resolved (castFra gMain2 wavesOfAggression [] ⟨0⟩)
  -- Tap Bear manually before Combat 2, then attack ONLY with Giant in Combat 2
  let gTapBear := tapped gW1 "Grizzly Bears"
  let gAtk2 := toDeclareAttackers3 gTapBear
  let gC2 := Idle.settle (mustApply gAtk2 ⟨0⟩ (.declareAttackers #[giantId])) 20
  let gMain3 := skipTo gC2 .postcombatMain 40
  let bearTappedBeforeW2 := (namedPermanent gMain3 "Grizzly Bears").status.tapped
  let gW2 := resolved (castFra gMain3 wavesOfAggression [] ⟨0⟩)
  bearTappedBeforeW2 &&
    !(namedPermanent gW2 "Grizzly Bears").status.tapped &&
    !(namedPermanent gW2 "Hill Giant").status.tapped

#guard
  -- 4157: Casting Waves of Aggression during combat (not a main phase, via flash permission)
  -- untaps attackers that attacked this turn, but creates NO extra combat/main phases!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 15) grizzlyBears ⟨0⟩ ⟨0⟩) giveFlashEnchantment ⟨0⟩ ⟨0⟩
  let gAtk := toDeclareAttackers3 g0
  let bearId := (namedPermanent gAtk "Grizzly Bears").id
  let gDeclared := mustApply gAtk ⟨0⟩ (.declareAttackers #[bearId])
  let gW := resolved (castFra gDeclared wavesOfAggression [] ⟨0⟩)
  !(namedPermanent gW "Grizzly Bears").status.tapped && !gW.nextStepIsExtraCombat

/-! ## `4158` — `Arcbound Ravager` (Modular uses pre-departure +1/+1 counters when dying to −1/−1 counters) -/

#guard (pzaRuling 4158).comment.contains "equal to the number of +1/+1 counters on this creature before it left"

#guard
  -- 4158: Arcbound Ravager (0/0 with 2 +1/+1 counters) gets two -1/-1 counters put on it ->
  -- dies to 0 toughness + SBA 704.5q annihilation simultaneously -> Modular STILL puts 2 +1/+1 counters
  -- on target artifact creature (Chrome Bear)!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) arcboundRavager ⟨0⟩ ⟨0⟩) artifactBear3 ⟨0⟩ ⟨0⟩
  let g0 := plusOnes g0 "Arcbound Ravager" 2
  let ravId := (namedPermanent g0 "Arcbound Ravager").id
  let bearId := (namedPermanent g0 "Chrome Bear").id
  let g1 := passBoth (castFra g0 minusCountersSpell [.target (.permanent ravId)] ⟨0⟩)
  let g2 :=
    match g1.pending with
    | .chooseTargets p => mustApply g1 p (.target (.permanent bearId))
    | _ => g1
  let g3 := passBoth g2
  let g4 :=
    match g3.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g3 ⟨0⟩ .accept) 20
    | _ => Idle.settle g3 20
  !onBattlefield g4 "Arcbound Ravager" &&
    (namedPermanent g4 "Chrome Bear").status.plusOnePlusOne == 2

/-! ## `4159–4161` — `Conqueror's Flail` (dynamic color pump & SBA; +5/+5 cap; Equip never detaches) -/

#guard (pzaRuling 4159).comment.contains "constantly updates as the number of colors"
#guard (pzaRuling 4160).comment.contains "can't give a creature more than +5/+5"
#guard (pzaRuling 4161).comment.contains "no time in between activating that ability and the resolution"

#guard
  -- 4159: Bear (2/2) equipped with Conqueror's Flail + White Relic + Blue Relic = +2/+2 -> 4/4.
  -- Bolt deals 3 damage (non-lethal on 4/4). Destroying White Relic drops Bear to 3/3 ->
  -- previously marked 3 damage is now lethal -> Bear is destroyed by SBA!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) grizzlyBears ⟨0⟩ ⟨0⟩) conquerorsFlail ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 fiveColorPermanents[0]! ⟨0⟩ ⟨0⟩) fiveColorPermanents[1]! ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Conqueror's Flail" "Grizzly Bears"
  -- Note: Grizzly Bears is green (1) + White Relic (2) + Blue Relic (3) -> +3/+3 = 5/5!
  let p5 := power g0 "Grizzly Bears" == 5 && toughness g0 "Grizzly Bears" == 5
  -- Mark 4 damage (2 bolts? Or 2 + 2 = 4 damage: 2x Shock) -> non-lethal on 5/5!
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := resolved (castFra (resolved (castFra g0 shock [.target (.permanent bearId)] ⟨0⟩)) shock [.target (.permanent bearId)] ⟨0⟩)
  let aliveAt5 := onBattlefield g1 "Grizzly Bears"
  -- Destroy White Relic -> colors drop from 3 (G,W,U) to 2 (G,U) -> Bear becomes 4/4 with 4 marked damage -> dies!
  let wId := (namedPermanent g1 "White Relic").id
  let g2 := resolved (castFra g1 destroyArtifactSpell [.target (.permanent wId)] ⟨0⟩)
  p5 && aliveAt5 && !onBattlefield g2 "Grizzly Bears"

#guard
  -- 4160: All 5 colors + a 5-color gold artifact + colorless artifact -> cap is strictly +5/+5!
  let g0 := addPermanent (addPermanent pzaMain3 artifactBear3 ⟨0⟩ ⟨0⟩) conquerorsFlail ⟨0⟩ ⟨0⟩
  let g0 := fiveColorPermanents.foldl (fun g c => addPermanent g c ⟨0⟩ ⟨0⟩) g0
  let g0 := addPermanent (addPermanent g0 goldMulticolorPerm ⟨0⟩ ⟨0⟩) plainArtifact ⟨0⟩ ⟨0⟩
  let g1 := equip g0 "Conqueror's Flail" "Chrome Bear"
  power g1 "Chrome Bear" == 7 && toughness g1 "Chrome Bear" == 7

#guard
  -- 4161: Conqueror's Flail attached to Bear; P0 activates Equip targeting Giant;
  -- in response on P0's turn, P1 STILL cannot cast Lightning Bolt because Flail is still attached!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 6) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) conquerorsFlail ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Conqueror's Flail" "Grizzly Bears"
  let flailId := (namedPermanent g0 "Conqueror's Flail").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate flailId 0)) ⟨0⟩ (.target (.permanent giantId))) ⟨0⟩ .pay
  let gP1Prio := addToHand (mustApply gAct ⟨0⟩ .pass) lightningBolt ⟨1⟩
  let boltId := (handCardNamed gP1Prio ⟨1⟩ "Lightning Bolt").id
  isErr3 (gP1Prio.apply ⟨1⟩ (.cast boltId))

/-! ## `4162–4164` — `Shadowspear` (unequipped activation; snapshot semantics; previously marked lethal damage) -/

#guard (pzaRuling 4162).comment.contains "whether or not it's equipped to a creature"
#guard (pzaRuling 4163).comment.contains "won't lose that ability unless you activate Shadowspear's second ability again"
#guard (pzaRuling 4164).comment.contains "damage previously dealt to a creature with indestructible may cause it to be destroyed"

#guard
  -- 4162 & 4164: Unequipped Shadowspear's {1} ability can be activated; Steel Bear (2/2 indestructible)
  -- that already took 3 damage from Lightning Bolt earlier this turn is destroyed once {1} resolves!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 10) shadowspear ⟨0⟩ ⟨0⟩) indestructibleBear ⟨1⟩ ⟨1⟩
  let sbId := (namedPermanent g0 "Steel Bear").id
  let spearId := (namedPermanent g0 "Shadowspear").id
  let g1 := resolved (castFra g0 lightningBolt [.target (.permanent sbId)] ⟨0⟩)
  let survivedBolt := onBattlefield g1 "Steel Bear" && (namedPermanent g1 "Shadowspear").attachedTo.isNone
  -- Activate Shadowspear's {1} ability (index 0) while unequipped -> Steel Bear loses indestructible and dies!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate spearId 0)) ⟨0⟩ .pay) 20
  survivedBolt && !onBattlefield g2 "Steel Bear"

#guard
  -- 4163: Permanent entering under opponent's control AFTER Shadowspear's {1} resolves keeps hexproof,
  -- AND an opponent's creature gaining indestructible AFTER Shadowspear's {1} resolves keeps indestructible!
  let g0 := addPermanent (addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 10) shadowspear ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let spearId := (namedPermanent g0 "Shadowspear").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate spearId 0)) ⟨0⟩ .pay) 20
  -- Opponent's Veiled Bear (hexproof) enters AFTER resolution -> keeps hexproof!
  let g2 := addPermanent g1 hexproofBear ⟨1⟩ ⟨1⟩
  let newPermKeepsHexproof := g2.hasHexproof (namedPermanent g2 "Veiled Bear")
  -- Opponent gives Grizzly Bears indestructible AFTER resolution -> keeps indestructible!
  let g3 := resolved (castFra (mustApply g2 ⟨0⟩ .pass) grantIndestructibleSpell [.target (.permanent bearId)] ⟨1⟩)
  let laterGrantKeepsIndest := g3.hasIndestructible (namedPermanent g3 "Grizzly Bears")
  newPermKeepsHexproof && laterGrantKeepsIndest

/-! ## `4165` — `Sword of Sinew and Steel` (protection from black & red; non-targeted wipes; combat damage trigger) -/

#guard (pzaRuling 4165).comment.contains "Nothing other than these events is prevented or illegal"

#guard
  -- 4165: Equipped Grizzly Bears (+2/+2 = 4/4, pro black & red):
  -- (a) cannot be targeted by black spell (Dark Bolt),
  -- (b) red damage (Red Wave) is prevented,
  -- (c) cannot be blocked by black creature (Black Knight Test),
  -- (d) black Aura cannot enchant it,
  -- (e) combat damage to P1 triggers destruction of P1's planeswalker and artifact,
  -- (f) non-targeted black board wipe (Damnation) STILL destroys it!
  let g0 := addPermanent (addPermanent (everyColor (everyColor pzaMain3 ⟨0⟩ 10) ⟨1⟩ 10) grizzlyBears ⟨0⟩ ⟨0⟩) swordOfSinewAndSteel ⟨0⟩ ⟨0⟩
  let g0 := withLoyalty (addPermanent (addPermanent (addPermanent g0 blackBlocker ⟨1⟩ ⟨1⟩) testWalker3 ⟨1⟩ ⟨1⟩) plainArtifact ⟨1⟩ ⟨1⟩) "Target Walker" 3
  let g0 := equip g0 "Sword of Sinew and Steel" "Grizzly Bears"
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  -- (a) Cannot target with black kill spell
  let cantTargetBlack := castRejected g0 blackKillSpell [.target (.permanent bearId)] ⟨0⟩
  -- (b) Red non-targeting damage spell (Red Wave, 2 dmg) is prevented (0 damage marked)
  let gWave := resolved (castFra g0 redSweepSpell [] ⟨0⟩)
  let redDmgPrevented := (namedPermanent gWave "Grizzly Bears").status.damage == 0
  -- (d) Black Aura cannot legally enchant equipped creature
  let cantAttachBlackAura := castRejected g0 blackAura [.target (.permanent bearId)] ⟨0⟩
  -- (c) & (e) Black Knight cannot block equipped Bear; unblocked Bear hits P1 and destroys Target Walker & Brass Bauble!
  let gAtk := toDeclareAttackers3 g0
  let blkId := (namedPermanent gAtk "Black Knight Test").id
  let gBlk := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[bearId]))
  let blackBlockRejected := isErr3 (gBlk.apply ⟨1⟩ (.declareBlockers #[(blkId, bearId)]))
  let gDmg := passBoth (mustApply gBlk ⟨1⟩ (.declareBlockers #[]))
  let pwId := (namedPermanent gDmg "Target Walker").id
  let artId := (namedPermanent gDmg "Brass Bauble").id
  let gAfterT1 := match gDmg.pending with
    | .chooseTargets p => mustApply gDmg p (.target (.permanent pwId))
    | _ => gDmg
  let gAfterTrig := Idle.settle (match gAfterT1.pending with
    | .chooseTargets p => mustApply gAfterT1 p (.target (.permanent artId))
    | _ => gAfterT1) 20
  let trigDestroyedBoth := !onBattlefield gAfterTrig "Target Walker" && !onBattlefield gAfterTrig "Brass Bauble"
  -- (f) Damnation (non-targeting black destroy all creatures) STILL destroys equipped Bear!
  let gDamned := resolved (castFra g0 damnation [] ⟨0⟩)
  let nonTargetedBlackDestroys := !onBattlefield gDamned "Grizzly Bears"
  cantTargetBlack && redDmgPrevented && cantAttachBlackAura &&
    blackBlockRejected && trigDestroyedBoth && nonTargetedBlackDestroys

/-! ## `4166–4170` — `Umezawa's Jitte` (modal choice on activation; target required for −1/−1; unequipped/moved/LKI +2/+2) -/

#guard (pzaRuling 4166).comment.contains "choice is made when the ability is activated"
#guard (pzaRuling 4167).comment.contains "target creature must also be announced"
#guard (pzaRuling 4168).comment.contains "does nothing if the Jitte isn't equipped to a creature when the ability resolves"
#guard (pzaRuling 4169).comment.contains "bonus is given to the creature that is equipped when the ability resolves"
#guard (pzaRuling 4170).comment.contains "creature that was most recently equipped once the ability resolves"

#guard
  -- 4166, 4167, 4168: Jitte (unequipped, 2 charge counters):
  -- (a) Activating prompts modal choice immediately at activation (4166).
  -- (b) Choosing mode 1 ("-1/-1") requires announcing a target creature at activation (4167).
  -- (c) Choosing mode 0 ("+2/+2") is legal while unequipped and does nothing on resolution (4168).
  let g0 := addPermanent (addPermanent pzaMain3 umezawasJitte ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let jitteId := (namedPermanent g0 "Umezawa's Jitte").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.recordPutCounters jitteId .charge 2
  -- (a) & (b): Mode 1 (-1/-1) announces target Grizzly Bears -> reduces it to 1/1
  let gAct1 := mustApply g0 ⟨0⟩ (.activate jitteId 0)
  let promptsModeOnAct := match gAct1.pending with | .chooseMode _ => true | _ => false
  let gMode1 := mustApply gAct1 ⟨0⟩ (.chooseMode 1)
  let promptsTgtForMinus := match gMode1.pending with | .chooseTargets .. => true | _ => false
  let gRes1 := Idle.settle (mustApply gMode1 ⟨0⟩ (.target (.permanent bearId))) 20
  let minusWorked := power gRes1 "Grizzly Bears" == 1 && toughness gRes1 "Grizzly Bears" == 1
  -- (c): Mode 0 (+2/+2) while unequipped resolves legally and does nothing
  let gAct0 := mustApply gRes1 ⟨0⟩ (.activate jitteId 0)
  let gRes0 := Idle.settle (mustApply gAct0 ⟨0⟩ (.chooseMode 0)) 20
  let unequippedNoop := (namedPermanent gRes0 "Umezawa's Jitte").status.charge == 0 &&
    power gRes0 "Grizzly Bears" == 1
  promptsModeOnAct && promptsTgtForMinus && minusWorked && unequippedNoop

#guard
  -- 4169: Jitte equipped to Bear activates "+2/+2" mode; in response, Magnetic Shift moves Jitte
  -- to Hill Giant -> when "+2/+2" resolves, Hill Giant gets +2/+2 (5/5) and Bear stays 2/2!
  let g0 := addPermanent (addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 6) umezawasJitte ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Umezawa's Jitte" "Grizzly Bears"
  let jitteId := (namedPermanent g0 "Umezawa's Jitte").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let g0 := g0.recordPutCounters jitteId .charge 2
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate jitteId 0)) ⟨0⟩ (.chooseMode 0)
  -- In response, attach Jitte to Hill Giant
  let gMoved := resolved (castFra gAct instantAttachSpell [.target (.permanent jitteId), .target (.permanent giantId)] ⟨0⟩)
  power gMoved "Hill Giant" == 5 && toughness gMoved "Hill Giant" == 5 &&
    power gMoved "Grizzly Bears" == 2 && toughness gMoved "Grizzly Bears" == 2

#guard
  -- 4170: Jitte equipped to Bear activates "+2/+2" mode; in response, Shatter Test destroys Jitte ->
  -- when "+2/+2" resolves, Bear (the creature most recently equipped via LKI) STILL gets +2/+2 (4/4)!
  let g0 := addPermanent (addPermanent (everyColor pzaMain3 ⟨0⟩ 6) umezawasJitte ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := equip g0 "Umezawa's Jitte" "Grizzly Bears"
  let jitteId := (namedPermanent g0 "Umezawa's Jitte").id
  let g0 := g0.recordPutCounters jitteId .charge 2
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate jitteId 0)) ⟨0⟩ (.chooseMode 0)
  -- In response, destroy Jitte before "+2/+2" resolves
  let gDone := resolved (castFra gAct destroyArtifactSpell [.target (.permanent jitteId)] ⟨0⟩)
  !onBattlefield gDone "Umezawa's Jitte" &&
    power gDone "Grizzly Bears" == 4 && toughness gDone "Grizzly Bears" == 4

end Mtg.Engine.PzaRulingTests
