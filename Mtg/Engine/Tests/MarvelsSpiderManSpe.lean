import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelsSpiderManSpe
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures

/-!
# Magic: The Gathering | Marvel's Spider-Man (SPE) card & mechanic smoke tests

Live `Game` checks exercising signature SPE cards and mechanics beyond the
ruling-specific checks in `Mtg.Engine.SpeOracleTests2`:
- **`The Mary Janes`** (`TurnEventCountKind.attacked`): costs `{1}` less for
  each distinct creature that attacked this turn, even if an attacking creature
  died in combat before casting.
- **`Venom, Deadly Devourer`**: `{3}` exiles target creature card from a
  graveyard and queues a CR 603.12 reflexive trigger reading THAT specific
  exiled card's toughness (ignoring other cards in exile); if the target leaves
  the graveyard before resolution, the reflexive trigger does not fire.
- **`Amazing Alliance`**: gives creatures you control `+1/+1` and gains life
  equal to the number of legendary creatures you attacked with (ignoring
  non-legendary attackers).
- **`Doc Ock, Evil Inventor`**: indefinitely animates target noncreature
  artifact you control into an `8/8` Robot Villain artifact creature in addition
  to its other types.
- **`Grasping Tentacles`**: mills target opponent 8 cards and optionally puts an
  artifact card from that player's graveyard onto the battlefield under your
  control.
- **`Venom, Eddie Brock`** & **`Symbiote Spawn`**: dying non-Villain gives a
  `+1/+1` counter without drawing; dying Villain (`Symbiote Spawn`) gives a
  `+1/+1` counter AND draws a card (while draining 2 life).
- **`Green Goblin, Nemesis`**: discarding a nonland card puts a `+1/+1` counter
  on target Goblin you control; discarding a land card creates a tapped Treasure
  token.
- **`Venom Blast`**: puts two `+1/+1` counters on target creature you control
  and has it deal its updated power to another target creature (forbidding the
  same target for both slots).
- **`Spider-Man, Peter Parker`**, **`Amateur Hero`**, **`Twisted Spider-Clone`**,
  **`Alchemax Slayer-Bots`**, **`Future Flight`**, **`Lyla, Holographic Assistant`**,
  **`Lethal Protection`**, and **`Rampaging Classmate`**.
-/

namespace Mtg.Engine.Tests.MarvelsSpiderManSpe

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def speCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrSpeCard {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesCard (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def passUntilPendingCard (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingCard (mustApply g g.priority .pass) n

/-! ### `The Mary Janes` (`TurnEventCountKind.attacked` cost reduction) -/

#guard
  -- Attack with Grizzly Bears and Hill Giant (2 attackers); Bears dies to Lightning Bolt in combat.
  -- In postcombat main phase, The Mary Janes ({3}{R}) costs only {1}{R} (dead attacker still counts!).
  let g0 := readyCreaturesCard
    (addPermanent (addPermanent speCardMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 theMaryJanes ⟨0⟩
  let g0 := addToHand g0 lightningBolt ⟨1⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bears.id, giant.id] (some ⟨1⟩) #[] #[] #[])
  -- Player 1 bolts Grizzly Bears during declare attackers
  let g3 := withMana (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ .red 1
  let bolt := handCardNamed g3 ⟨1⟩ "Lightning Bolt"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast bolt.id))
    ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay) 40
  let g5 := skipTo g4 .postcombatMain 80
  let mjHand := handCardNamed g5 ⟨0⟩ "The Mary Janes"
  -- With only {R} (1 red mana), paying {1}{R} fails and reverses the casting (CR 601.2 / 734.1)!
  let gTooLittle := withMana g5 ⟨0⟩ .red 1
  let gRev := mustApply (mustApply gTooLittle ⟨0⟩ (.cast mjHand.id)) ⟨0⟩ .pay
  let reversed1 := gRev.stack.isEmpty && inHand gRev ⟨0⟩ "The Mary Janes"
  -- With {1}{R} (2 red mana), The Mary Janes is castable (both attackers counted, including dead Bears)!
  let gEnough := withMana g5 ⟨0⟩ .red 2
  let g6 := Idle.settle (mustApply (mustApply gEnough ⟨0⟩ (.cast mjHand.id)) ⟨0⟩ .pay) 40
  !onBattlefield g5 "Grizzly Bears" && reversed1 && onBattlefield g6 "The Mary Janes"

/-! ### `Venom, Deadly Devourer` (reflexive graveyard exile reading THAT exiled card's toughness) -/

#guard
  -- Grizzly Bears (2/2) is ALREADY in exile; Craw Wurm (6/4) is in graveyard.
  -- Activate Venom, Deadly Devourer's {3} exiling Craw Wurm -> reflexive trigger targets Venom
  -- and puts 4 +1/+1 counters (Craw Wurm's toughness, NOT Bears's 2) on Venom!
  let g0 := addPermanent speCardMain venomDeadlyDevourer ⟨0⟩ ⟨0⟩
  let g0 := insertObject g0 grizzlyBears ⟨0⟩ .exile
  let g0 := addToGraveyard g0 crawWurm ⟨1⟩
  let g0 := withMana g0 ⟨0⟩ .black 3
  let venom := namedPermanent g0 "Venom, Deadly Devourer"
  let wurmGy := namedGraveyardCard g0 ⟨1⟩ "Craw Wurm"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate venom.id 0))
    ⟨0⟩ (.target (.card wurmGy.id))) ⟨0⟩ .pay
  -- Resolve the activated ability -> exiles Craw Wurm and prompts for target Symbiote on reflexive trigger!
  let g2 := passUntilPendingCard g1 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent venom.id))) 40
  inExile g3 "Craw Wurm" && (namedPermanent g3 "Venom, Deadly Devourer").status.plusOnePlusOne == 4

#guard
  -- Negative guard: if targeted creature card leaves graveyard before {3} resolves,
  -- exile fails and the reflexive trigger does NOT fire!
  let g0 := addPermanent speCardMain venomDeadlyDevourer ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard g0 crawWurm ⟨1⟩
  let g0 := withMana g0 ⟨0⟩ .black 3
  let venom := namedPermanent g0 "Venom, Deadly Devourer"
  let wurmGy := namedGraveyardCard g0 ⟨1⟩ "Craw Wurm"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate venom.id 0))
    ⟨0⟩ (.target (.card wurmGy.id))) ⟨0⟩ .pay
  -- Move Craw Wurm out of graveyard to hand before resolution
  let (g2, _) := g1.move wurmGy.id (.hand ⟨1⟩) none
  let g3 := Idle.settle g2 40
  (namedPermanent g3 "Venom, Deadly Devourer").status.plusOnePlusOne == 0

/-! ### `Amazing Alliance` (static +1/+1 & legendary attacker batch life gain) -/

#guard
  -- Control Amazing Alliance + 2 legendary creatures (Grendel, Venom) + 1 non-legendary (Grizzly Bears).
  -- All creatures get +1/+1; attacking with all 3 gains exactly 2 life (only the 2 legendaries)!
  let g0 := readyCreaturesCard
    (addPermanent (addPermanent (addPermanent (addPermanent speCardMain amazingAlliance ⟨0⟩ ⟨0⟩)
      grendelSpawnOfKnull ⟨0⟩ ⟨0⟩) prowlerMisguidedMentor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let bears := namedPermanent g0 "Grizzly Bears"
  let grendel := namedPermanent g0 "Grendel, Spawn of Knull"
  let prowler := namedPermanent g0 "Prowler, Misguided Mentor"
  let pumpedOk := g0.power bears == 3 && g0.toughness bears == 3
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := Idle.settle (mustApply g1 ⟨0⟩
    (.declareAttackers #[grendel.id, prowler.id, bears.id] (some ⟨1⟩) #[] #[] #[])) 40
  pumpedOk && (g2.player ⟨0⟩).life == 22

/-! ### `Doc Ock, Evil Inventor` (indefinite 8/8 Robot Villain artifact creature animation) -/

#guard
  -- At beginning of combat on your turn, target Pumpkin Bombs (noncreature artifact) ->
  -- becomes an 8/8 Robot Villain artifact creature indefinitely (persists into next turn)!
  let g0 := addPermanent (addPermanent speCardMain docOckEvilInventor ⟨0⟩ ⟨0⟩) pumpkinBombs ⟨0⟩ ⟨0⟩
  let pb := namedPermanent g0 "Pumpkin Bombs"
  let g1 := skipToPending g0 (.chooseTargets ⟨0⟩) 40
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent pb.id))) 40
  let pbNow := namedPermanent g2 "Pumpkin Bombs"
  let animatedNow :=
    g2.isArtifact pbNow && g2.isCreature pbNow &&
    g2.hasSubtype pbNow .robot && g2.hasSubtype pbNow .villain &&
    g2.power pbNow == 8 && g2.toughness pbNow == 8
  -- Advance to Player 1's precombatMain -> still an 8/8 Robot Villain artifact creature!
  let g3 := skipTo g2 .precombatMain 120
  let pbLater := namedPermanent g3 "Pumpkin Bombs"
  animatedNow && g3.activePlayer == ⟨1⟩ &&
    g3.isCreature pbLater && g3.power pbLater == 8 && g3.toughness pbLater == 8

/-! ### `Grasping Tentacles` (mill 8 & reanimate artifact from opponent's graveyard) -/

#guard
  -- Put Pumpkin Bombs on top of Player 1's library, cast Grasping Tentacles ->
  -- Player 1 mills 8 cards (including Pumpkin Bombs), Player 0 accepts putting Pumpkin Bombs
  -- onto the battlefield under Player 0's control!
  let g0 := addToLibraryTop speCardMain pumpkinBombs ⟨1⟩
  let g0 := withMana (withMana (withMana (addToHand g0 graspingTentacles ⟨0⟩) ⟨0⟩ .blue 1) ⟨0⟩ .black 1) ⟨0⟩ .red 1
  let gt := handCardNamed g0 ⟨0⟩ "Grasping Tentacles"
  let g1 := passUntilPendingCard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gt.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 40
  onBattlefield g2 "Pumpkin Bombs" &&
    g2.controllerOf (namedPermanent g2 "Pumpkin Bombs") == some ⟨0⟩

/-! ### `Venom, Eddie Brock` & `Symbiote Spawn` -/

#guard
  -- Non-Villain (Grizzly Bears) dies -> Venom gets +1/+1 counter, 0 cards drawn.
  -- Villain (Symbiote Spawn) dies -> Venom gets +1/+1 counter AND draws 1 card, and opp loses 2 / you gain 2!
  let g0 := addPermanent (addPermanent (addPermanent speCardMain venomEddieBrock ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) symbioteSpawn ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (g0.destroyPermanent bears) 40
  let afterBear :=
    (namedPermanent g1 "Venom, Eddie Brock").status.plusOnePlusOne == 1 &&
    (g1.player ⟨0⟩).hand.size == 0
  let spawn := namedPermanent g1 "Symbiote Spawn"
  let g2 := Idle.settle (g1.destroyPermanent spawn) 40
  afterBear &&
    (namedPermanent g2 "Venom, Eddie Brock").status.plusOnePlusOne == 2 &&
    (g2.player ⟨0⟩).hand.size == 1 &&
    (g2.player ⟨1⟩).life == 18 &&
    (g2.player ⟨0⟩).life == 22

/-! ### `Green Goblin, Nemesis` (discard nonland vs land triggers) -/

#guard
  let g0 := addPermanent speCardMain greenGoblinNemesis ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand g0 grizzlyBears ⟨0⟩) mountain ⟨0⟩
  let gg := namedPermanent g0 "Green Goblin, Nemesis"
  let bearHand := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let (g1, _) := g0.move bearHand.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let g2 := passUntilPendingCard (g1.receivePriority g1.activePlayer) 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent gg.id))) 40
  let nonlandOk := (namedPermanent g3 "Green Goblin, Nemesis").status.plusOnePlusOne == 1
  let mtnHand := handCardNamed g3 ⟨0⟩ "Mountain"
  let (g4, _) := g3.move mtnHand.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let g5 := Idle.settle (g4.receivePriority g4.activePlayer) 40
  let treas := namedPermanent g5 "Treasure"
  nonlandOk && treas.status.tapped && g5.controllerOf treas == some ⟨0⟩

/-! ### `Venom Blast` (+2/+2 counters then updated-power bite to another creature) -/

#guard
  -- Target 2/2 Grizzly Bears and 4/4 Rumbling Baloth -> Bears becomes 4/4 and deals 4 lethal damage to Baloth!
  let g0 := addPermanent (addPermanent speCardMain grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 venomBlast ⟨0⟩) ⟨0⟩ .green 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let baloth := namedPermanent g0 "Rumbling Baloth"
  let vb := handCardNamed g0 ⟨0⟩ "Venom Blast"
  let gCast := mustApply g0 ⟨0⟩ (.cast vb.id)
  let gT1 := mustApply gCast ⟨0⟩ (.target (.permanent bears.id))
  -- Same creature for second slot must be rejected ("other target creature")
  let sameRejected := isErrSpeCard (gT1.apply ⟨0⟩ (.target (.permanent bears.id)))
  let g1 := Idle.settle (mustApply (mustApply gT1 ⟨0⟩
    (.target (.permanent baloth.id))) ⟨0⟩ .pay) 40
  sameRejected &&
    (namedPermanent g1 "Grizzly Bears").status.plusOnePlusOne == 2 &&
    !onBattlefield g1 "Rumbling Baloth"

/-! ### `Spider-Man, Peter Parker`, `Amateur Hero`, `Twisted Spider-Clone`, `Lyla`, `Future Flight`, `Lethal Protection`, `Rampaging Classmate` -/

#guard
  -- Amateur Hero gains 2 life -> Spider-Man, Peter Parker puts +1/+1 counter + indestructible on Amateur Hero ->
  -- Twisted Spider-Clone enters and puts another +1/+1 counter ONLY on Amateur Hero (not Peter Parker)!
  let g0 := addPermanent speCardMain spiderManPeterParker ⟨0⟩ ⟨0⟩
  let g0 := withMana (withMana (addToHand (addToHand g0 amateurHero ⟨0⟩) twistedSpiderClone ⟨0⟩) ⟨0⟩ .white 3) ⟨0⟩ .green 4
  let ahHand := handCardNamed g0 ⟨0⟩ "Amateur Hero"
  let g1 := passUntilPendingCard (mustApply (mustApply g0 ⟨0⟩ (.cast ahHand.id)) ⟨0⟩ .pay) 15
  let ahPerm := namedPermanent g1 "Amateur Hero"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent ahPerm.id))) 40
  let afterHero :=
    (namedPermanent g2 "Amateur Hero").status.plusOnePlusOne == 1 &&
    g2.hasIndestructible (namedPermanent g2 "Amateur Hero")
  let tscHand := handCardNamed g2 ⟨0⟩ "Twisted Spider-Clone"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast tscHand.id)) ⟨0⟩ .pay) 40
  afterHero &&
    (namedPermanent g3 "Amateur Hero").status.plusOnePlusOne == 2 &&
    (namedPermanent g3 "Spider-Man, Peter Parker").status.plusOnePlusOne == 0

#guard
  -- Future Flight draws 2 cards (triggering Lyla twice -> 2 +1/+1 counters) and grants +2/+0 and flying;
  -- Alchemax Slayer-Bots taps opp creature with a stun counter; Lethal Protection destroys + returns creature from GY;
  -- Rampaging Classmate gets +1/+0 per other attacking creature.
  let g0 := addPermanent (addPermanent speCardMain lylaHolographicAssistant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩
  let g0 := withMana (addToHand g0 futureFlight ⟨0⟩) ⟨0⟩ .blue 4
  let lyla := namedPermanent g0 "Lyla, Holographic Assistant"
  let ff := handCardNamed g0 ⟨0⟩ "Future Flight"
  let g1 := passUntilPendingCard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ff.id))
    ⟨0⟩ (.target (.permanent lyla.id))) ⟨0⟩ .pay) 15
  -- Two Lyla draw triggers: target Lyla twice!
  let g2 := passUntilPendingCard (mustApply g1 ⟨0⟩ (.target (.permanent lyla.id))) 15
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent lyla.id))) 40
  let lylaAfter := namedPermanent g3 "Lyla, Holographic Assistant"
  let ffOk :=
    (g3.player ⟨0⟩).hand.size == 2 &&
    lylaAfter.status.plusOnePlusOne == 2 &&
    g3.power lylaAfter == 6 && g3.toughness lylaAfter == 4 &&
    g3.hasFlying lylaAfter
  -- Rampaging Classmate attacking alongside 2 other creatures gets +2/+0 (5/2)
  let gR0 := readyCreaturesCard
    (addPermanent (addPermanent (addPermanent speCardMain rampagingClassmate ⟨0⟩ ⟨0⟩)
      grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let rc := namedPermanent gR0 "Rampaging Classmate"
  let rBears := namedPermanent gR0 "Grizzly Bears"
  let rGiant := namedPermanent gR0 "Hill Giant"
  let gR1 := skipToPending gR0 .declareAttackers 40
  let gR2 := Idle.settle (mustApply gR1 ⟨0⟩
    (.declareAttackers #[rc.id, rBears.id, rGiant.id] (some ⟨1⟩) #[] #[] #[])) 40
  let rcOk := gR2.power (namedPermanent gR2 "Rampaging Classmate") == 5
  -- Lethal Protection destroys opp creature and returns creature card from own graveyard
  let gL0 := addToGraveyard (addPermanent speCardMain hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩
  let gL0 := withMana (addToHand gL0 lethalProtection ⟨0⟩) ⟨0⟩ .black 4
  let lp := handCardNamed gL0 ⟨0⟩ "Lethal Protection"
  let oppGiant := namedPermanent gL0 "Hill Giant"
  let gyBear := namedGraveyardCard gL0 ⟨0⟩ "Grizzly Bears"
  let gL1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gL0 ⟨0⟩ (.cast lp.id))
    ⟨0⟩ (.target (.permanent oppGiant.id))) ⟨0⟩ (.target (.card gyBear.id))) ⟨0⟩ .pay) 40
  let lpOk := !onBattlefield gL1 "Hill Giant" && inHand gL1 ⟨0⟩ "Grizzly Bears"
  -- Alchemax Slayer-Bots taps an opponent's creature and puts a stun counter on it
  let gA0 := withMana (addToHand (addPermanent speCardMain grizzlyBears ⟨1⟩ ⟨1⟩) alchemaxSlayerBots ⟨0⟩) ⟨0⟩ .blue 3
  let asb := handCardNamed gA0 ⟨0⟩ "Alchemax Slayer-Bots"
  let oppBear := namedPermanent gA0 "Grizzly Bears"
  let gA1 := passUntilPendingCard (mustApply (mustApply gA0 ⟨0⟩ (.cast asb.id)) ⟨0⟩ .pay) 15
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ (.target (.permanent oppBear.id))) 40
  let oppBearAfter := namedPermanent gA2 "Grizzly Bears"
  let asbOk := oppBearAfter.status.tapped && oppBearAfter.status.stun == 1
  ffOk && rcOk && lpOk && asbOk

end Mtg.Engine.Tests.MarvelsSpiderManSpe
