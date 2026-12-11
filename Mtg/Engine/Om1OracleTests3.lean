import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.ThroughTheOmenpaths
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Engine behavior for Through the Omenpaths (OM1) judge rulings (part 3)

Live `Game` checks for the remaining 22 of the 43 new official Gatherer OM1
Oracle rulings:
- **`Phenomena Recorder` & `Qoneus, Horizon Splicer`** (`5059`, `5062`, `5075`):
  copying Qoneus's ETB trigger on the stack without granting an ability to
  Qoneus (`5075`) links all 4 exiled cards so they all return when Qoneus dies
  (`5062`), while a token Qoneus cannot move from graveyard so exiled cards stay
  exiled (`5059`).
- **`Nia, Skysail Storyteller` // `Nia, Fabled Skyclimber`** (`5070`, `5085`):
  transforming Nia keeps her exiled card playable (`5085`), and casting a
  non-card copy of an exiled card (via `Panoptic Mirror`) triggers `Nia, Fabled
  Skyclimber` (`5070`).
- **`Kavaero, Mind-Bitten`** (`5086`): enters as a copy of a graveyard creature
  card (named `Kavaero, Mind-Bitten`, 4/4 Spider Human Hero), runs the copied
  card's enters-with and ETB abilities, and exiles the copied card.
- **`The Watcher on the Road`** (`5061`): if `The Watcher on the Road` leaves
  before its ETB trigger resolves, created Illusion Villain tokens stay
  permanently.
- **`The Infernus`** (`5060`): leaving before its ETB resolves causes the LTB
  land-sacrifice trigger to resolve first, followed by the ETB Mountain search.
- **`Belion, the Parched`** (`5081`): end-step land animation ends as your turn
  begins (no opportunity to tap Belion for `{U}` once your turn starts).
- **`The Scouring Stormsoul`** (`5077`, `5078`): CDA P/T works in all zones
  (`5077`), and its blocking restriction applies only when blockers are declared
  (shrinking a 4-power blocker afterward does not un-block it, `5078`).
- **`Merata, Neuron Hacker`** (`5083`, `5092`): artifact spell is cast as the
  ability resolves (`5083`, cannot wait until later) and is optional (`5092`).
- **`Rizna, the Spider-Crowned`** (`5076`): triggers when two other Spiders
  attack without Rizna attacking.
- **`King of the Coldblood Curse`** (`5080`): Lizard transformation persists
  past end of turn.
- **`Nu and Sumi, Career Criminals`** (`5071`): counts prior discards from
  earlier this turn (even before Nu and Sumi entered) plus its own discard.
- **`Rhilex the Accursed`** (`5065`): triggers for other nontoken creatures
  dying simultaneously with Rhilex.
- **`Perfected Pastry`** (`5089`): first ability can be activated with no target
  and still draws a card.
- **`Fire-Brained Scheme`** (`5064`): second mode supports choosing either one
  or two targets at cast time.
- **`Lazlo, Enthusiastic Accuser`** (`5084`): suspecting a new creature leaves
  previously suspected creatures suspected.
- **`Aggressive Symbiosis`** (`5093`): casting from graveyard obeys normal Aura
  sorcery timing rules.
- **`Reality Fulcrum`** (`5069`): exile-restricted mana works for spells cast
  from exile via other cards (not only `Reality Fulcrum`).
-/

namespace Mtg.Engine.Om1RulingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def om1Main3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrOm13 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingOm13 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingOm13 (mustApply g g.priority .pass) n

private def readyCreaturesOm13 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def pickReplOm13 (g : Game) (p : PlayerId) (pred : ReplacementId → Bool) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? pred with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def discardCardOm13 (g : Game) (p : PlayerId) (id : ObjectId) : Game :=
  (g.move id (.graveyard p) none (verb := some .discard) (actor := some p)).1

private def advanceToOwnMainOm13 (g : Game) (p : PlayerId) (turns : Nat) : Game :=
  let rec go : Nat → Nat → Game → Game
    | 0, _, cur => cur
    | _, 0, cur => cur
    | fuel + 1, rem, cur =>
      let cur1 := skipTo (passBoth cur) .precombatMain 200
      if cur1.activePlayer == p then go fuel (rem - 1) cur1
      else go fuel rem cur1
  go (turns * 4 + 4) turns g

/-! ## 5059, 5062, 5075 — `Phenomena Recorder` & `Qoneus, Horizon Splicer` -/

#guard (om1Ruling 5059).comment.contains "If Qoneus is a token, you can't move him from the graveyard when he dies"
#guard (om1Ruling 5062).comment.contains "if Qoneus, Horizon Splicer's enters-the-battlefield ability is copied and four cards are exiled"
#guard (om1Ruling 5075).comment.contains "Phenomena Recorder's ability targets an ability that is on the stack and creates another instance"

#guard
  -- 5062 & 5075: Phenomena Recorder copies Qoneus's ETB trigger on the stack (creating a second
  -- stack instance without adding an ability to Qoneus), retargeted to exile 4 cards total; when
  -- Qoneus dies, ALL 4 exiled cards return to their owners' hands!
  let permA : CardDef := fromOracle ["Test Relic A", "{1}", "Artifact"]
  let permB : CardDef := fromOracle ["Test Relic B", "{1}", "Artifact"]
  let gyA : CardDef := fromOracle ["Grave Relic A", "{1}", "Artifact"]
  let gyB : CardDef := fromOracle ["Grave Relic B", "{1}", "Artifact"]
  let g0 := addPermanent (addPermanent om1Main3 permA ⟨1⟩ ⟨1⟩) permB ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard (addToGraveyard g0 gyA ⟨1⟩) gyB ⟨1⟩
  let g0 := withMana (addToHand g0 phenomenaRecorder ⟨0⟩) ⟨0⟩ .white 1
  let recHand := handCardNamed g0 ⟨0⟩ "Phenomena Recorder"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast recHand.id)) ⟨0⟩ .pay) 40
  let has3Film := (namedPermanent g1 "Phenomena Recorder").status.counterCount .film == 3
  let g1 := everyColor (addToHand g1 qoneusHorizonSplicer ⟨0⟩) ⟨0⟩ 6
  let qCard := handCardNamed g1 ⟨0⟩ "Qoneus, Horizon Splicer"
  let g2 := passUntilPendingOm13 (mustApply (mustApply g1 ⟨0⟩ (.cast qCard.id)) ⟨0⟩ .pay) 10
  let pAId := (namedPermanent g2 "Test Relic A").id
  let pBId := (namedPermanent g2 "Test Relic B").id
  let gAId := (namedGraveyardCard g2 ⟨1⟩ "Grave Relic A").id
  let gBId := (namedGraveyardCard g2 ⟨1⟩ "Grave Relic B").id
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.permanent pAId))) ⟨0⟩ (.target (.card gAId))
  let origTrigId := g3.stack.back!.objectId
  let qAbilitiesBefore := (g3.triggeredAbilities (namedPermanent g3 "Qoneus, Horizon Splicer")).size
  let recPerm := namedPermanent g3 "Phenomena Recorder"
  let g4 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate recPerm.id 0))
    ⟨0⟩ (.target (.card origTrigId))) ⟨0⟩ .pay
  let g5 := passUntilPendingOm13 g4 10
  let g6 := mustApply g5 ⟨0⟩ (.choosePermanents #[pBId, gBId])
  -- 5075: Two instances on stack, and Qoneus did NOT gain any new ability!
  let twoOnStackNoGrant := g6.stack.size == 2 &&
    (g6.triggeredAbilities (namedPermanent g6 "Qoneus, Horizon Splicer")).size == qAbilitiesBefore
  let g7 := Idle.settle g6 60
  let all4Exiled := inExile g7 "Test Relic A" && inExile g7 "Test Relic B" &&
    inExile g7 "Grave Relic A" && inExile g7 "Grave Relic B"
  let g8 := Idle.settle (g7.destroyPermanent (namedPermanent g7 "Qoneus, Horizon Splicer")) 60
  let all4Returned := inHand g8 ⟨1⟩ "Test Relic A" && inHand g8 ⟨1⟩ "Test Relic B" &&
    inHand g8 ⟨1⟩ "Grave Relic A" && inHand g8 ⟨1⟩ "Grave Relic B"
  has3Film && twoOnStackNoGrant && all4Exiled && all4Returned

#guard
  -- 5059: Token Qoneus dies and ceases to exist -> cannot move to bottom of library -> exiled
  -- cards remain in exile!
  let tokenQ : CardDef := { qoneusHorizonSplicer with isToken := true }
  let g0 := addToGraveyard (addPermanent om1Main3 grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩
  let (g0, tok) := g0.allocObject tokenQ ⟨0⟩ .battlefield (some ⟨0⟩)
  let bearsId := (namedPermanent g0 "Grizzly Bears").id
  let giantId := (namedGraveyardCard g0 ⟨1⟩ "Hill Giant").id
  let g1 := (g0.putTriggeredAbilityOnStack ⟨0⟩ tok tok.printed.triggeredAbilities[0]! "Qoneus ETB").promptTriggerTargetsIfNeeded
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent bearsId))) ⟨0⟩ (.target (.card giantId))) 40
  let bothExiled := inExile g2 "Grizzly Bears" && inExile g2 "Hill Giant"
  let g3 := Idle.settle (g2.destroyPermanent (namedPermanent g2 "Qoneus, Horizon Splicer")) 60
  bothExiled && inExile g3 "Grizzly Bears" && inExile g3 "Hill Giant"

/-! ## 5070, 5085 — `Nia, Skysail Storyteller` // `Nia, Fabled Skyclimber` -/

#guard (om1Ruling 5070).comment.contains "Nia, Fabled Skyclimber's triggered ability will trigger even if the spell you cast isn't represented by a card"
#guard (om1Ruling 5085).comment.contains "Transforming Nia, Skysail Storyteller doesn't cause her to leave the battlefield"

#guard
  -- 5085: Nia enters and exiles top Mountain -> transforms into Nia, Fabled Skyclimber ->
  -- exiled Mountain stays playable, and playing it puts a +1/+1 counter on Nia!
  let g0 := addToLibraryTop om1Main3 mountain ⟨0⟩
  let g0 := everyColor (addToHand g0 niaSkysailStoryteller ⟨0⟩) ⟨0⟩ 6
  let niaCard := handCardNamed g0 ⟨0⟩ "Nia, Skysail Storyteller"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast niaCard.id)) ⟨0⟩ .pay) 40
  let niaPerm := namedPermanent g1 "Nia, Skysail Storyteller"
  let tfIdx := abIdx g1 niaPerm "Transform"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate niaPerm.id tfIdx)) ⟨0⟩ .pay) 40
  let exiledMtn := (g2.objects.find? fun o => o.zone == .exile && o.name == "Mountain").get!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.playLand exiledMtn.id)) 40
  onBattlefield g3 "Mountain" && (namedPermanent g3 "Nia, Fabled Skyclimber").status.plusOnePlusOne == 1

#guard
  -- 5070: Panoptic Mirror copies an imprinted Lightning Bolt in exile and casts the copy
  -- (not represented by a card!) -> Nia, Fabled Skyclimber triggers and gets a +1/+1 counter!
  let g0 := addPermanent (addPermanent (addToHand (withMana om1Main3 ⟨0⟩ .red 2) lightningBolt ⟨0⟩)
    panopticMirror ⟨0⟩ ⟨0⟩) niaFabledSkyclimber ⟨0⟩ ⟨0⟩
  let pm := namedPermanent g0 "Panoptic Mirror"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate pm.id 0))
    ⟨0⟩ (.chooseX 1)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 20
  let gUp := passBoth (skipTo (skipTo (skipTo g2 .upkeep 60) .precombatMain 60) .upkeep 60)
  let gCopy := mustApply gUp ⟨0⟩ .accept
  let gCast := mustApply gCopy ⟨0⟩ .accept
  let gDone := Idle.settle (mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))) 40
  (gDone.player ⟨1⟩).life == 17 &&
    (namedPermanent gDone "Nia, Fabled Skyclimber").status.plusOnePlusOne == 1

/-! ## 5086 — `Kavaero, Mind-Bitten` -/

#guard (om1Ruling 5086).comment.contains "Treat Kavaero as though he were the chosen card entering"

#guard
  -- 5086: Kavaero copies a graveyard creature with an enters-with counter ability AND an ETB
  -- trigger -> enters named Kavaero, Mind-Bitten, 4/4 Spider Human Hero + copied types, gets
  -- the copied +1/+1 counter (becoming 5/5), triggers ETB life gain, and exiles the card!
  let lifeBeast : CardDef := fromOracle [
    "Vitality Beast", "{2}{G}", "Creature — Beast", "2/2",
    "This creature enters with a +1/+1 counter on it.",
    "When this creature enters, you gain 3 life."
  ]
  let g0 := addToGraveyard om1Main3 lifeBeast ⟨1⟩
  let g0 := everyColor (addToHand g0 kavaeroMindBitten ⟨0⟩) ⟨0⟩ 4
  let kav := handCardNamed g0 ⟨0⟩ "Kavaero, Mind-Bitten"
  let g1 := passUntilPendingOm13 (mustApply (mustApply g0 ⟨0⟩ (.cast kav.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (pickReplOm13 g1 ⟨0⟩ (fun rid => rid.kind == .entersAsCopy)) 60
  let perm := namedPermanent g2 "Kavaero, Mind-Bitten"
  perm.status.plusOnePlusOne == 1 &&
    g2.power perm == 5 && g2.toughness perm == 5 &&
    g2.hasSubtype perm .spider && g2.hasSubtype perm .beast &&
    (g2.player ⟨0⟩).life == 23 &&
    inExile g2 "Vitality Beast"

/-! ## 5061 — `The Watcher on the Road` -/

#guard (om1Ruling 5061).comment.contains "If The Watcher on the Road leaves the battlefield before the tokens are created"

#guard
  -- 5061: Normal leave exiles created tokens; leaving BEFORE ETB resolves creates tokens that
  -- stay on the battlefield permanently!
  let g0 := everyColor (addToHand om1Main3 theWatcherOnTheRoad ⟨0⟩) ⟨0⟩ 4
  let w0 := handCardNamed g0 ⟨0⟩ "The Watcher on the Road"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast w0.id)) ⟨0⟩ .pay) 40
  let hasTok := (g1.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g1.hasSubtype o .illusion)
  let g2 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "The Watcher on the Road")) 40
  let tokExiled := !(g2.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g2.hasSubtype o .illusion)
  -- 5061 early-leave case (with another nontoken Villain on board so 1 token is created):
  let gA := addPermanent (everyColor (addToHand om1Main3 theWatcherOnTheRoad ⟨0⟩) ⟨0⟩ 4)
    bayoIrritableInstructor ⟨0⟩ ⟨0⟩
  let wA := handCardNamed gA ⟨0⟩ "The Watcher on the Road"
  let gB := passBoth (mustApply (mustApply gA ⟨0⟩ (.cast wA.id)) ⟨0⟩ .pay)
  let gC := Idle.settle (gB.destroyPermanent (namedPermanent gB "The Watcher on the Road")) 60
  let stayedTok := (gC.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && gC.hasSubtype o .illusion)
  hasTok && tokExiled && stayedTok

/-! ## 5060 — `The Infernus` -/

#guard (om1Ruling 5060).comment.contains "If The Infernus leaves the battlefield before his enters triggered ability resolves"

#guard
  -- 5060: Player 0 controls 1 Plains and has 1 Mountain in library. Cast The Infernus (0/0 ->
  -- dies to 0-toughness SBA before ETB resolves, stacking LTB sacrifice-a-land ABOVE ETB search!):
  -- LTB resolves first sacrificing Plains, THEN ETB resolves putting Mountain onto battlefield!
  let g0 := addPermanent (addToLibraryTop om1Main3 mountain ⟨0⟩) plains ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 theInfernus ⟨0⟩) ⟨0⟩ .red 3
  let inf := handCardNamed g0 ⟨0⟩ "The Infernus"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast inf.id)) ⟨0⟩ .pay)
  -- Infernus died to 0-toughness SBA immediately after entering -> LTB trigger is on top of ETB!
  let g2 := Idle.settle g1 60
  !onBattlefield g2 "The Infernus" && !onBattlefield g2 "Plains" && onBattlefield g2 "Mountain"

/-! ## 5081 — `Belion, the Parched` -/

#guard (om1Ruling 5081).comment.contains "The effect of Belion's last ability ends as your turn begins"

#guard
  -- 5081: At end step Belion becomes a noncreature land tapping for {U} on opponent's turn;
  -- as soon as your next turn begins (upkeep!), the land effect has already ended and Belion
  -- cannot be tapped for {U}!
  let g0 := addPermanent om1Main3 belionTheParched ⟨0⟩ ⟨0⟩
  let g1 := skipTo (skipTo g0 .end 60) .precombatMain 80
  let belOpp := namedPermanent g1 "Belion, the Parched"
  let isLandOpp := g1.isLand belOpp && !g1.isCreature belOpp
  let g1p := mustApply g1 ⟨1⟩ .pass
  let g2 := mustApply g1p ⟨0⟩ (.tapForMana belOpp.id (.colored .blue))
  let tappedOpp := (g2.player ⟨0⟩).manaPool.blue == 1
  -- Advance to start of player 0's next turn (upkeep)
  let gUp0 := skipTo (passBoth g1) .upkeep 200
  let gUp := if gUp0.activePlayer == ⟨0⟩ then gUp0 else skipTo (passBoth gUp0) .upkeep 200
  let belMine := namedPermanent gUp "Belion, the Parched"
  let cantTapAtUpkeep := isErrOm13 (gUp.apply ⟨0⟩ (.tapForMana belMine.id (.colored .blue)))
  isLandOpp && tappedOpp && gUp.isCreature belMine && !gUp.isLand belMine && cantTapAtUpkeep

/-! ## 5077, 5078 — `The Scouring Stormsoul` -/

#guard (om1Ruling 5077).comment.contains "The Scouring Stormsoul's first ability works in all zones, not only the battlefield"
#guard (om1Ruling 5078).comment.contains "The Scouring Stormsoul's second ability applies only at the time blockers are declared"

#guard
  -- 5077: With 3 Forests on battlefield, The Scouring Stormsoul is 3/3 in hand, graveyard, and library!
  let g0 := addForests (addToLibraryTop (addToGraveyard (addToHand om1Main3
    theScouringStormsoul ⟨0⟩) theScouringStormsoul ⟨0⟩) theScouringStormsoul ⟨0⟩) ⟨0⟩ 3
  let hObj := handCardNamed g0 ⟨0⟩ "The Scouring Stormsoul"
  let gyObj := namedGraveyardCard g0 ⟨0⟩ "The Scouring Stormsoul"
  let libObj := g0.object! (g0.player ⟨0⟩).library.back!
  g0.power hObj == 3 && g0.toughness hObj == 3 &&
    g0.power gyObj == 3 && g0.toughness gyObj == 3 &&
    g0.power libObj == 3 && g0.toughness libObj == 3

#guard
  -- 5078: Blocked by 4/4 Rumbling Baloth (legal, power 4 > 2); then shrink Baloth with -3/-0
  -- after blockers are declared -> Baloth REMAINS blocking (player 1 takes 0 combat damage)!
  let shrinkSpell : CardDef := fromOracle [
    "Chilling Gust", "{U}", "Instant", "Target creature gets -3/-0 until end of turn."
  ]
  let g0 := readyCreaturesOm13 (addPermanent (addPermanent (addForests om1Main3 ⟨0⟩ 3)
    theScouringStormsoul ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩)
  let g0 := addToHand g0 shrinkSpell ⟨0⟩
  let ss := namedPermanent g0 "The Scouring Stormsoul"
  let baloth := namedPermanent g0 "Rumbling Baloth"
  let g1 := skipToPending (mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[ss.id] (some ⟨1⟩))) .declareBlockers 40
  let g2 := withMana (mustApply g1 ⟨1⟩ (.declareBlockers #[(baloth.id, ss.id)])) ⟨0⟩ .blue 1
  -- Shrink Rumbling Baloth to 1/4 after blockers are declared
  let gust := handCardNamed g2 ⟨0⟩ "Chilling Gust"
  let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ gust.id (.permanent baloth.id)) ⟨0⟩ .pay) 40
  let shrunkOk := g3.power (namedPermanent g3 "Rumbling Baloth") == 1
  let g4 := skipTo g3 .postcombatMain 60
  shrunkOk && (g4.player ⟨1⟩).life == 20

/-! ## 5083, 5092 — `Merata, Neuron Hacker` -/

#guard (om1Ruling 5083).comment.contains "The spell is cast as Merata's last ability resolves. You can't wait and cast it later"
#guard (om1Ruling 5092).comment.contains "You don't have to cast a spell as that ability resolves"

#guard
  -- 5083 & 5092: Give Merata 1 ingenuity counter (via draw), activate {T} with Perfected Pastry
  -- (MV 1) in hand:
  -- 1) 5092: Can decline casting during resolution -> Perfected Pastry stays in hand.
  -- 2) 5083: After declining, cannot cast Perfected Pastry for free later in the turn (0 mana ->
  --    reverses back to hand); accepting DURING resolution casts it for free onto battlefield!
  let g0 := addToLibraryTop (addPermanent om1Main3 merataNeuronHacker ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g1 := advanceToOwnMainOm13 g0 ⟨0⟩ 1
  let g1 := addToHand g1 perfectedPastry ⟨0⟩
  let mer := namedPermanent g1 "Merata, Neuron Hacker"
  let has1Ing := mer.status.counterCount .ingenuity == 1
  -- Branch A (5092 + 5083): decline during resolution, then verify cannot cast for free later
  let gA1 := passUntilPendingOm13 (mustApply g1 ⟨0⟩ (.activate mer.id 0)) 10
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ .decline) 20
  let declinedStayed := inHand gA2 ⟨0⟩ "Perfected Pastry" && !onBattlefield gA2 "Perfected Pastry"
  let pHand := handCardNamed gA2 ⟨0⟩ "Perfected Pastry"
  let gA3 := mustApply (mustApply gA2 ⟨0⟩ (.cast pHand.id)) ⟨0⟩ .pay
  let cantCastLaterFree := inHand gA3 ⟨0⟩ "Perfected Pastry" && !onBattlefield gA3 "Perfected Pastry"
  -- Branch B (5083): cast during resolution -> casts for free onto battlefield!
  let gB1 := passUntilPendingOm13 (mustApply g1 ⟨0⟩ (.activate mer.id 0)) 10
  let pHandB := handCardNamed gB1 ⟨0⟩ "Perfected Pastry"
  let gB2 := Idle.settle (mustApply gB1 ⟨0⟩ (.cast pHandB.id)) 40
  has1Ing && declinedStayed && cantCastLaterFree && onBattlefield gB2 "Perfected Pastry"

/-! ## 5076 — `Rizna, the Spider-Crowned` -/

#guard (om1Ruling 5076).comment.contains "Rizna doesn't have to be one of the two or more Spiders you attack with"

#guard
  -- 5076: Attack with two OTHER Spiders (Darval + Kraza) while Rizna stays back -> Rizna triggers!
  let g0 := readyCreaturesOm13 (addPermanent (addPermanent (addPermanent om1Main3
    riznaTheSpiderCrowned ⟨0⟩ ⟨0⟩) darvalWhoseWebProtects ⟨0⟩ ⟨0⟩) krazaTheSwarmAsOne ⟨0⟩ ⟨0⟩)
  let s1 := namedPermanent g0 "Darval, Whose Web Protects"
  let s2 := namedPermanent g0 "Kraza, the Swarm as One"
  let g1 := skipTo (mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[s1.id, s2.id] (some ⟨1⟩))) .postcombatMain 60
  (namedPermanent g1 "Rizna, the Spider-Crowned").status.plusOnePlusOne == 1

/-! ## 5080 — `King of the Coldblood Curse` -/

#guard (om1Ruling 5080).comment.contains "The effect from King of the Coldblood Curse's triggered ability doesn't end at the end of the turn"

#guard
  -- 5080: King of the Coldblood Curse turns Kraza into a 4/4 green Lizard with no abilities,
  -- persisting into the next turn!
  let g0 := addPermanent om1Main3 krazaTheSwarmAsOne ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 kingOfTheColdbloodCurse ⟨0⟩) ⟨0⟩ .green 4
  let king := handCardNamed g0 ⟨0⟩ "King of the Coldblood Curse"
  let krId := (namedPermanent g0 "Kraza, the Swarm as One").id
  let g1 := passUntilPendingOm13 (mustApply (mustApply g0 ⟨0⟩ (.cast king.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent krId))) 40
  let g3 := advanceToOwnMainOm13 g2 ⟨0⟩ 1
  let krAfter := namedPermanent g3 "Kraza, the Swarm as One"
  g3.power krAfter == 4 && g3.toughness krAfter == 4 &&
    g3.hasSubtype krAfter .lizard && (g3.staticAbilities krAfter).isEmpty

/-! ## 5071 — `Nu and Sumi, Career Criminals` -/

#guard (om1Ruling 5071).comment.contains "Nu and Sumi's last ability counts the number of cards you have discarded previously this turn"

#guard
  -- 5071: Discard 1 card BEFORE Nu and Sumi enters, then put Nu and Sumi on board and attack
  -- (discarding a 2nd card to its trigger) -> draws 2 cards total (counting both discards)!
  let g0 := addToLibraryTop (addToLibraryTop (addToHand om1Main3 mountain ⟨0⟩) plains ⟨0⟩) forest ⟨0⟩
  let g1 := discardCardOm13 g0 ⟨0⟩ (handCardNamed g0 ⟨0⟩ "Mountain").id
  let g2 := readyCreaturesOm13 (addToHand (addPermanent g1 nuAndSumiCareerCriminals ⟨0⟩ ⟨0⟩) island ⟨0⟩)
  let ns := namedPermanent g2 "Nu and Sumi, Career Criminals"
  let g3 := mustApply (skipToPending g2 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[ns.id] (some ⟨1⟩))
  let g4 := Idle.settle g3 40
  -- Hand had 1 card (Island), discarded it to Nu and Sumi (now 2 discards this turn), then drew 2!
  (g4.player ⟨0⟩).hand.size == 2 && !inHand g4 ⟨0⟩ "Island"

/-! ## 5065 — `Rhilex the Accursed` -/

#guard (om1Ruling 5065).comment.contains "If your Rhilex the Accursed dies at the same time as one or more other nontoken creatures"

#guard
  -- 5065: Rhilex the Accursed and Grizzly Bears die simultaneously -> Rhilex triggers once
  -- (draw 1, lose 1 life)!
  let wrath : CardDef := fromOracle ["Test Wrath", "{2}{W}{W}", "Sorcery", "Destroy all creatures."]
  let g0 := addToLibraryTop (addPermanent (addPermanent om1Main3 rhilexTheAccursed ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g0 := withMana (addToHand g0 wrath ⟨0⟩) ⟨0⟩ .white 4
  let w := handCardNamed g0 ⟨0⟩ "Test Wrath"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast w.id)) ⟨0⟩ .pay) 60
  (g1.player ⟨0⟩).hand.size == 1 && (g1.player ⟨0⟩).life == 19

/-! ## 5089 — `Perfected Pastry` -/

#guard (om1Ruling 5089).comment.contains "You can activate Perfected Pastry's first ability with no target"

#guard
  -- 5089: Activate Perfected Pastry's first ability with 0 targets -> resolves and draws 1 card!
  let g0 := addToLibraryTop (addPermanent om1Main3 perfectedPastry ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g0 := withMana g0 ⟨0⟩ .white 1
  let pp := namedPermanent g0 "Perfected Pastry"
  let ab0 := abIdx g0 pp "Put a +1/+1 counter"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate pp.id ab0))
    ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).hand.size == 1

/-! ## 5064 — `Fire-Brained Scheme` -/

#guard (om1Ruling 5064).comment.contains "If you choose the second mode, you choose whether Fire-Brained Scheme has one or two targets"

#guard
  -- 5064: Choose second mode of Fire-Brained Scheme with TWO targets -> both get +1/+0 and first
  -- strike; or with ONE target -> only that target gets +1/+0 and first strike!
  let g0 := addPermanent (addPermanent om1Main3 grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 fireBrainedScheme ⟨0⟩) ⟨0⟩ .red 1
  let fbs := handCardNamed g0 ⟨0⟩ "Fire-Brained Scheme"
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast fbs.id)) ⟨0⟩ (.chooseMode 1)
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.targets #[.permanent bearId, .permanent giantId]))
    ⟨0⟩ .pay) 40
  let b := namedPermanent g2 "Grizzly Bears"
  let hg := namedPermanent g2 "Hill Giant"
  let twoTargetsOk := g2.power b == 3 && g2.hasKeyword b (· == Keyword.firstStrike) &&
    g2.power hg == 4 && g2.hasKeyword hg (· == Keyword.firstStrike)
  let gOne := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.targets #[.permanent bearId])) ⟨0⟩ .pay) 40
  let b1 := namedPermanent gOne "Grizzly Bears"
  let hg1 := namedPermanent gOne "Hill Giant"
  let oneTargetOk := gOne.power b1 == 3 && gOne.hasKeyword b1 (· == Keyword.firstStrike) &&
    gOne.power hg1 == 3 && !gOne.hasKeyword hg1 (· == Keyword.firstStrike)
  twoTargetsOk && oneTargetOk

/-! ## 5084 — `Lazlo, Enthusiastic Accuser` -/

#guard (om1Ruling 5084).comment.contains "Suspecting a new creature doesn't cause other creatures to stop being suspected"

#guard
  -- 5084: Suspect Grizzly Bears with Lazlo, then suspect Hill Giant via a second Lazlo ETB ->
  -- BOTH Grizzly Bears and Hill Giant remain suspected simultaneously!
  let g0 := addPermanent (addPermanent om1Main3 grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 lazloEnthusiasticAccuser ⟨0⟩) ⟨0⟩ .red 3
  let laz := handCardNamed g0 ⟨0⟩ "Lazlo, Enthusiastic Accuser"
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let g1 := passUntilPendingOm13 (mustApply (mustApply g0 ⟨0⟩ (.cast laz.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bearId))) 40
  -- Fire Lazlo's ETB trigger a second time targeting Hill Giant
  let lazPerm := namedPermanent g2 "Lazlo, Enthusiastic Accuser"
  let g3 := (g2.putTriggeredAbilityOnStack ⟨0⟩ lazPerm lazPerm.printed.triggeredAbilities[0]! "Lazlo ETB 2").promptTriggerTargetsIfNeeded
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.permanent giantId))) 40
  (g4.object! bearId).status.suspected && (g4.object! giantId).status.suspected

/-! ## 5093 — `Aggressive Symbiosis` -/

#guard (om1Ruling 5093).comment.contains "You must follow all normal timing rules when casting Aggressive Symbiosis using its last ability"

#guard
  -- 5093: Casting Aggressive Symbiosis from graveyard obeys sorcery timing: rejected while a spell
  -- is on the stack, accepted during your main phase with empty stack (discarding a card as cost)!
  let g0 := addPermanent (addToGraveyard om1Main3 aggressiveSymbiosis ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withMana (withMana (addToHand (addToHand g0 shock ⟨0⟩) plains ⟨0⟩) ⟨0⟩ .black 2) ⟨0⟩ .red 1
  let symGy := namedGraveyardCard g0 ⟨0⟩ "Aggressive Symbiosis"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gStack := mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let blockedOnStack := isErrOm13 (gStack.apply ⟨0⟩ (.cast symGy.id))
  -- Empty stack in main phase: cast Aggressive Symbiosis from graveyard targeting Grizzly Bears
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let plId := (handCardNamed g0 ⟨0⟩ "Plains").id
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast symGy.id))
    ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[plId])
  let g2 := Idle.settle g1 40
  let bearAfter := namedPermanent g2 "Grizzly Bears"
  blockedOnStack && onBattlefield g2 "Aggressive Symbiosis" &&
    g2.power bearAfter == 3 && g2.hasSubtype bearAfter .symbiote

/-! ## 5069 — `Reality Fulcrum` -/

#guard (om1Ruling 5069).comment.contains "Mana from Reality Fulcrum's last ability may be spent on any spells cast from exile"

#guard
  -- 5069: Exile-only mana from Reality Fulcrum cannot pay for Grizzly Bears from hand, and CAN
  -- pay for Grizzly Bears exiled by a different card (Nia, Skysail Storyteller)!
  let g0 := addPermanent (addToLibraryTop om1Main3 grizzlyBears ⟨0⟩) realityFulcrum ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 niaSkysailStoryteller ⟨0⟩) ⟨0⟩ .red 2
  let nia := handCardNamed g0 ⟨0⟩ "Nia, Skysail Storyteller"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast nia.id)) ⟨0⟩ .pay) 40
  let rf := namedPermanent g1 "Reality Fulcrum"
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility rf.id 0 #[.colored .green, .colored .green])
  let g2h := addToHand g2 grizzlyBears ⟨0⟩
  let handBears := handCardNamed g2h ⟨0⟩ "Grizzly Bears"
  let gHandFail := mustApply (mustApply g2h ⟨0⟩ (.cast handBears.id)) ⟨0⟩ .pay
  let handBlocked := inHand gHandFail ⟨0⟩ "Grizzly Bears"
  let exBears := (g2.objects.find? fun o => o.zone == .exile && o.name == "Grizzly Bears").get!
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast exBears.id)) ⟨0⟩ .pay) 40
  handBlocked && onBattlefield g3 "Grizzly Bears"

end Mtg.Engine.Om1RulingTests
