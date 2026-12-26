import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.JurassicWorldCollection
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Deck
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Jurassic World Collection (REX) Oracle rulings table invariants & gameplay checks

Every official Gatherer judge ruling for *Jurassic World Collection* (REX) is
recorded in `uniqueOracleRulings` (85 unique comments across 19 ruled cards / 94
card-ruling pairs: 25 new REX rulings `12799–12823` plus 60 shared with earlier
sets). Full REX catalog-to-ruling card-name coverage and `modellingError?` checks
run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks in `Part2` exercise official Gatherer REX rulings across:
- **Indominus Rex, Alpha** (`12804`, `12810`, `12812`): discarding 0 cards,
  discarding multiple cards with overlapping keywords and hexproof-from-quality
  (CR 702.11f) producing at most one counter of each kind (`12812`), extra
  counters placed before ETB draw resolves (`12810`), and LKI counters when
  removed before ETB draw resolves (`12804`).
- **Blue, Loyal Raptor** (`12802`, `12811`) & **Owen Grady, Raptor Trainer**
  (`12811`): combined Partner With Commander color identity `{G, U, R}` (`12811`),
  Owen putting keyword counters on Blue, Blue granting one counter of each kind on
  it to entering Dinosaurs, and simultaneous entry not granting counters (`12802`).
- **Ian Malcolm, Chaotician** (`12801`, `12815`, `12818`): triggers on second draw
  even when entering after first draw and not on third draw (`12801`), opponent
  casting a non-owned exiled spell with off-color mana once per turn on their turn
  while honoring timing rules (`12815`) and refusing owned cards, and refusing to
  pay `{S}` snow cost with nonsnow mana while allowing snow mana (`12818`).
- **Swooping Pteranodon** (`12817`): ETB targets only opponent's creature (not a
  land yet), untaps & grants flying/haste until EOT, and delayed end-step trigger
  targets a land to deal 3 damage to that creature; flying Dinosaurs trigger it
  while non-flying Dinosaurs do not.
- **Henry Wu, InGen Geneticist** (`12807`, `12823`): grants exploit to Henry Wu
  and other Human creatures, exploiting a non-Human creature draws a card (and
  creates a Treasure if its LKI battlefield power was 3 or greater), exploiting a
  Human (including Henry Wu sacrificing itself, `12823`) does not trigger (`12807`).
- **Ellie and Alan, Paleontologists**: `{T}`, exiling a creature card from your
  graveyard discovers X equal to the exiled card's mana value (including MV 0), at
  sorcery speed only.
- **Dino DNA** (`12799`, `12819`): imprints a creature card from a graveyard and
  creates a 6/6 green Dinosaur creature token with trample that loses other card
  types like Artifact (`12819`), sets X = 0, and triggers copied ETB abilities (`12799`).
- **Welcome to . . . // Jurassic Park** (`12806`): Chapter I turns opponent's
  noncreature artifact into a 0/4 Wall artifact creature with defender (doing
  nothing if the Saga left before Chapter I resolved, `12806`), Chapter II makes a
  3/3 trample Dinosaur with haste until EOT, Chapter III destroys Walls and
  transforms into Jurassic Park (granting Dinosaur escape and `{T}: Add {G}` per
  Dinosaur).
- **Indoraptor, the Perfect Hybrid** (`12808`, `12813`): Bloodthirst X counts
  damage dealt to opponents by any source (`12813`), and lethal damage triggers
  Enrage using LKI power unless a random opponent sacrifices a nontoken creature
  (`12808`).
- **Compy Swarm** (`12803`, `12820`, `12821`): end-step tapped copy token when a
  creature died, not copying counters/pumps (`12821`), token copy also triggering
  (`12820`), and LKI copy if Compy Swarm leaves before trigger resolves (`12803`).
- **Cresting Mosasaurus** (`12800`): cast (including Emerge) bounces non-Dinosaur
  creatures, while direct non-cast entry does not trigger (`12800`).
- **Permission Denied** (`12805`, `12809`, `12814`): counters noncreature spell
  and locks all opponents out of noncreature spells (`12814`), still locks on an
  uncounterable target (`12805`), and fizzles without locking if target becomes
  illegal (`12809`).
- **Hunting Velociraptor** (`12816`, `12822`): grants `prowl {2}{R}` to Dinosaur
  spells, persisting after the combat-damage creature leaves the battlefield
  (`12822`) and matching additional creature types on Dinosaur spells (`12816`).
- **Grim Giganotosaurus**, **Life Finds a Way**, **Savage Order**, and
  **Spitting Dilophosaurus**.
-/

namespace Mtg.Engine.RexRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14853
#guard uniqueRexOracleRulingCount == 85
#guard uniqueRexOracleRulings.all (fun r => (rexRuling r.id).id == r.id)
#guard uniqueRexOracleRulings.all (fun r => r.sets.any (· == "rex"))
#guard (uniqueRexOracleRulings.filter (fun r => r.id ≥ 12799)).size == 25

/-! ### Complete verbatim check for all 25 new REX rulings (12799–12823) -/

#guard (checkRulingComments #[
  (12799, "Any enters-the-battlefield abilities of the copied card will trigger when the to"),
  (12800, "Cresting Mosasaurus's last ability triggers if you cast it from any zone. It doe"),
  (12801, "Ian Malcolm, Chaotician's first ability can trigger only once each turn for each"),
  (12802, "If Blue, Loyal Raptor enters the battlefield with one or more kinds of counters "),
  (12803, "If Compy Swarm leaves the battlefield before its triggered ability resolves, the"),
  (12804, "If Indominus Rex isn't on the battlefield as its last ability resolves, use the "),
  (12805, "If Permission Denied resolves but the spell isn't countered (perhaps because it "),
  (12806, "If Welcome to… leaves the battlefield before its first chapter ability resolves,"),
  (12807, "If a creature you control exploits a Human creature with power 3 or greater, Hen"),
  (12808, "If lethal damage is dealt to Indoraptor, its enrage ability triggers. Use Indora"),
  (12809, "If the spell is an illegal target as Permission Denied tries to resolve, it won'"),
  (12810, "If you put counters on Indominus Rex before its last ability resolves, those cou"),
  (12811, "If your Commander deck has two commanders, you can only include cards whose own "),
  (12812, "Indominus Rex's first ability will give it only one of each kind of counter, eve"),
  (12813, "Indoraptor, the Perfect Hybrid's bloodthirst ability counts all damage dealt to "),
  (12814, "Permission Denied's effect applies to all opponents, not just the player who con"),
  (12815, "Players must follow all applicable timing rules for casting spells with the perm"),
  (12816, "Prowl compares the creature types of the spell with the creature types of the cr"),
  (12817, "Swooping Pteranodon's triggered ability targets only the creature an opponent co"),
  (12818, "The six types of mana are white, blue, black, red, green, and colorless. Snow ma"),
  (12819, "The token copies exactly what was printed on the original card and nothing else,"),
  (12820, "The token copy will have Compy Swarm's ability. It will also be able to create c"),
  (12821, "The token copy won't copy counters or damage marked on Compy Swarm, nor will it "),
  (12822, "You can cast a spell for its prowl cost any time in a turn after a creature you "),
  (12823, "You can sacrifice the creature with exploit if it's still on the battlefield.")
]).isNone

end Mtg.Engine.RexRulingTests.Part1

namespace Mtg.Engine.RexRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def rexMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def rexThreePlayerMain : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfRex (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentRex (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermanentsRex (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def isErrRex {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def totalCountersRex (s : Status) : Nat :=
  s.counters.foldl (fun acc (_, n) => acc + n) 0

private def clearLibRex (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def addExiledByRex (g : Game) (card : CardDef) (owner : PlayerId) (srcId : ObjectId) : Game × GameObject :=
  let (g1, obj) := g.allocObject card owner .exile none
  let obj' := { obj with exiledBy := some srcId }
  let objs := g1.objects.map fun o => if o.id == obj.id then obj' else o
  ({ g1 with objects := objs, stateIndex := g1.stateIndex.rebuildObjects objs }, obj')

private def passToPlayerRex (g : Game) (p : PlayerId) : Game :=
  let rec go (cur : Game) : Nat → Game
    | 0 => cur
    | n + 1 =>
      if cur.priority == p || cur.over then cur
      else go (mustApply cur cur.priority .pass) n
  go g 8

private def advanceToPlayerMainRex (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let startTurn := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => cur
    | k + 1 =>
      if cur.turnNumber > startTurn && cur.activePlayer == p && cur.step == .precombatMain &&
          cur.pending == .none && cur.stack.isEmpty then cur
      else
        let next :=
          match cur.pending with
          | .none =>
            match cur.apply cur.priority .pass with
            | .ok g' => g'
            | .error _ => cur
          | .declareAttackers => mustApply cur cur.activePlayer (.declareAttackers #[])
          | .declareBlockers => mustApply cur ⟨1 - cur.activePlayer.idx⟩ (.declareBlockers #[])
          | _ => Idle.settle cur 10
        go next k
  go g fuel

/-! ### Synthetic helper cards for isolated REX ruling tests -/

private def testFlyHexBlueRex : CardDef :=
  fromOracle [
    "Sky Shielder REX",
    "{2}{W}",
    "Creature — Bird",
    "2/2",
    "Flying, hexproof from blue"
  ]

private def testFlyTrampleVigRex : CardDef :=
  fromOracle [
    "Horizon Charger REX",
    "{3}{G}",
    "Creature — Beast",
    "3/3",
    "Flying, trample, vigilance"
  ]

private def testInstantCounterRex : CardDef :=
  fromOracle [
    "Instant Bolster REX",
    "{G}",
    "Instant",
    "Put a +1/+1 counter on target creature."
  ]

private def testInstantDestroyRex : CardDef :=
  fromOracle [
    "Instant Doom REX",
    "{B}",
    "Instant",
    "Destroy target creature."
  ]

private def testDinoPlainRex : CardDef :=
  fromOracle [
    "Plain Dino REX",
    "{2}{G}",
    "Creature — Dinosaur",
    "3/3"
  ]

private def testDinoFlyingRex : CardDef :=
  fromOracle [
    "Winged Dino REX",
    "{2}{W}",
    "Creature — Dinosaur",
    "2/2",
    "Flying"
  ]

private def testDinoElfRex : CardDef :=
  fromOracle [
    "Sylvan Dino REX",
    "{3}{G}{G}",
    "Creature — Dinosaur Elf",
    "4/4"
  ]

private def testElfVanillaRex : CardDef :=
  fromOracle [
    "Scout Elf REX",
    "{G}",
    "Creature — Elf",
    "1/1"
  ]

private def testHumanVanillaRex : CardDef :=
  fromOracle [
    "Field Intern REX",
    "{1}{W}",
    "Creature — Human",
    "3/3"
  ]

private def testArtCreatureEtbRex : CardDef :=
  fromOracle [
    "Clockwork Golem REX",
    "{X}{2}",
    "Artifact Creature — Golem",
    "2/2",
    "When this creature enters, you gain 3 life."
  ]

private def testZeroMvCreatureRex : CardDef :=
  fromOracle [
    "Tiny Hatchling REX",
    "{0}",
    "Creature — Lizard",
    "0/1"
  ]

private def testThreeMvCreatureRex : CardDef :=
  fromOracle [
    "Amber Fossil REX",
    "{2}{G}",
    "Creature — Beast",
    "3/3"
  ]

private def testSnowSpellRex : CardDef :=
  fromOracle [
    "Frost Bite REX",
    "{S}",
    "Sorcery",
    "Draw a card."
  ]

private def testSnowForestRex : CardDef :=
  fromOracle [
    "Snow-Covered Forest REX",
    "Basic Snow Land — Forest",
    "({T}: Add {G}.)"
  ]

private def testBlueSorceryRex : CardDef :=
  fromOracle [
    "Blue Study REX",
    "{U}",
    "Sorcery",
    "Draw a card."
  ]

private def testUncounterableSpellRex : CardDef :=
  fromOracle [
    "Steady Insight REX",
    "{1}{U}",
    "Instant",
    "This spell can't be countered.",
    "Draw a card."
  ]

private def testNoncreatureArtifactRex : CardDef :=
  fromOracle [
    "Park Fence REX",
    "{2}",
    "Artifact"
  ]

private def testVanillaFourFourRex : CardDef :=
  fromOracle [
    "Heavy Beast REX",
    "{3}{G}",
    "Creature — Beast",
    "4/4"
  ]

private def testFiveDamageInstantRex : CardDef :=
  fromOracle [
    "Lava Blast REX",
    "{R}",
    "Instant",
    "Lava Blast REX deals 5 damage to any target."
  ]

private def testBounceSpellRex : CardDef :=
  fromOracle [
    "Unsummon Spell REX",
    "{U}",
    "Instant",
    "Return target spell to its owner's hand."
  ]

private def testLegendCounterEnchRex : CardDef :=
  fromOracle [
    "Apex Hatchery REX",
    "{1}{G}",
    "Enchantment",
    "Each legendary creature you control enters with an additional +1/+1 counter on it."
  ]

private def testMassReanimateRex : CardDef :=
  fromOracle [
    "Mass Revival REX",
    "{1}{B}",
    "Sorcery",
    "Return all creature cards from your graveyard to the battlefield."
  ]

private def testCantPayGenericDorkRex : CardDef :=
  fromOracle [
    "Restricted Conduit REX",
    "{G}",
    "Creature — Elf",
    "1/1",
    "{T}: Add {R}. This mana can't be spent to pay generic mana costs."
  ]

private def testGenericSorceryRex : CardDef :=
  fromOracle [
    "Generic Study REX",
    "{1}",
    "Sorcery",
    "Draw a card."
  ]

private def testColorlessSorceryRex : CardDef :=
  fromOracle [
    "Colorless Study REX",
    "{C}",
    "Sorcery",
    "Draw a card."
  ]

private def testEnchCreatureRex : CardDef :=
  fromOracle [
    "Sylvan Nymph REX",
    "{1}{G}",
    "Enchantment Creature — Nymph",
    "2/2"
  ]

private def testCopyAsArtifactCreatureRex : CardDef :=
  fromOracle [
    "Artisan Copy REX",
    "{2}{U}",
    "Sorcery",
    "Create a token that's a copy of target creature you control, except it's an artifact creature."
  ]

private def testCopyAsArtifactCreatureLosesTypesRex : CardDef :=
  fromOracle [
    "Pure Construct Copy REX",
    "{2}{U}",
    "Sorcery",
    "Create a token that's a copy of target creature you control, except it's an artifact creature and it loses all other card types."
  ]

/-! ### 1. Indominus Rex, Alpha (12804, 12810, 12812) -/

#guard
  -- Discard 0 creature cards -> enters with 0 counters, draws 0 cards.
  let g0 :=
    withGreenMana
      (withBlueMana
        (addToHand (addToHand (rexMain.addMana ⟨0⟩ .colorless 1) indominusRexAlpha ⟨0⟩) testFlyHexBlueRex ⟨0⟩)
        ⟨0⟩ 2)
      ⟨0⟩ 2
  let rex := handCardNamed g0 ⟨0⟩ "Indominus Rex, Alpha"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rex.id)) ⟨0⟩ .pay)
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ .decline) 30
  let p := namedPermanent gDone "Indominus Rex, Alpha"
  totalCountersRex p.status == 0 && (gDone.player ⟨0⟩).hand.size == 1

#guard
  -- 12812 + CR 702.11f: discard 2 creatures sharing flying + one having hexproof from blue ->
  -- enters with 1 flying (dedup!), 1 hexproof, 1 trample, 1 vigilance = 4 counters -> draws 4!
  let g0 :=
    withGreenMana
      (withBlueMana
        (addToHand
          (addToHand
            (addToHand (rexMain.addMana ⟨0⟩ .colorless 1) indominusRexAlpha ⟨0⟩)
            testFlyHexBlueRex ⟨0⟩)
          testFlyTrampleVigRex ⟨0⟩)
        ⟨0⟩ 2)
      ⟨0⟩ 2
  let rex := handCardNamed g0 ⟨0⟩ "Indominus Rex, Alpha"
  let bird := handCardNamed g0 ⟨0⟩ "Sky Shielder REX"
  let beast := handCardNamed g0 ⟨0⟩ "Horizon Charger REX"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rex.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bird.id])
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[beast.id])
  let g4 :=
    match g3.pending with
    | .chooseReplacement ⟨0⟩ _ => mustApply g3 ⟨0⟩ .decline
    | _ => g3
  let gDone := Idle.settle g4 40
  let p := namedPermanent gDone "Indominus Rex, Alpha"
  p.status.counterCount .flying == 1 &&
    p.status.counterCount .hexproof == 1 &&
    p.status.counterCount .trample == 1 &&
    p.status.counterCount .vigilance == 1 &&
    totalCountersRex p.status == 4 &&
    (gDone.player ⟨0⟩).hand.size == 4 &&
    (gDone.player ⟨0⟩).graveyard.size == 2

#guard
  -- 12810: putting an extra +1/+1 counter on Indominus Rex before ETB resolves counts toward cards drawn!
  let g0 :=
    withGreenMana
      (withBlueMana
        (addToHand
          (addToHand
            (addToHand (rexMain.addMana ⟨0⟩ .colorless 1) indominusRexAlpha ⟨0⟩)
            testFlyHexBlueRex ⟨0⟩)
          testInstantCounterRex ⟨0⟩)
        ⟨0⟩ 2)
      ⟨0⟩ 3
  let rex := handCardNamed g0 ⟨0⟩ "Indominus Rex, Alpha"
  let bird := handCardNamed g0 ⟨0⟩ "Sky Shielder REX"
  let bolster := handCardNamed g0 ⟨0⟩ "Instant Bolster REX"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rex.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bird.id])
  let g3 :=
    match g2.pending with
    | .chooseReplacement ⟨0⟩ _ => mustApply g2 ⟨0⟩ .decline
    | _ => g2
  -- ETB draw trigger is now on the stack; respond by putting a +1/+1 counter on Indominus Rex!
  let p := namedPermanent g3 "Indominus Rex, Alpha"
  let g4 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast bolster.id)) ⟨0⟩ (.target (.permanent p.id))) ⟨0⟩ .pay
  let gDone := Idle.settle g4 40
  -- 2 keyword counters (flying + hexproof) + 1 (+1/+1) counter = 3 cards drawn!
  (gDone.player ⟨0⟩).hand.size == 3

#guard
  -- 12804: destroying Indominus Rex before ETB resolves uses LKI counters on battlefield (2 cards drawn)!
  let g0 :=
    withBlackMana
      (withGreenMana
        (withBlueMana
          (addToHand
            (addToHand
              (addToHand (rexMain.addMana ⟨0⟩ .colorless 1) indominusRexAlpha ⟨0⟩)
              testFlyHexBlueRex ⟨0⟩)
            testInstantDestroyRex ⟨0⟩)
          ⟨0⟩ 2)
        ⟨0⟩ 2)
      ⟨0⟩ 1
  let rex := handCardNamed g0 ⟨0⟩ "Indominus Rex, Alpha"
  let bird := handCardNamed g0 ⟨0⟩ "Sky Shielder REX"
  let doom := handCardNamed g0 ⟨0⟩ "Instant Doom REX"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rex.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bird.id])
  let g3 :=
    match g2.pending with
    | .chooseReplacement ⟨0⟩ _ => mustApply g2 ⟨0⟩ .decline
    | _ => g2
  let p := namedPermanent g3 "Indominus Rex, Alpha"
  let g4 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast doom.id)) ⟨0⟩ (.target (.permanent p.id))) ⟨0⟩ .pay
  let gDone := Idle.settle g4 40
  !hasPermanentRex gDone ⟨0⟩ "Indominus Rex, Alpha" && (gDone.player ⟨0⟩).hand.size == 2

#guard
  -- CR 701.9c + Library of Leng: putting Indominus Rex onto the battlefield with a resolving effect
  -- while controlling Library of Leng pauses the discard replacement before finalizing counters.
  -- Accepting Library of Leng puts the discarded flyer on top of library unrevealed (characteristics
  -- undefined -> 0 flying/hexproof counters & 0 ETB draws); declining puts it in the graveyard
  -- (grants flying & hexproof counters -> 2 ETB draws).
  let g0 := clearLibRex (addPermanent rexMain libraryOfLeng ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) plains ⟨0⟩
  let g0 :=
    withBlackMana
      (addToHand
        (addToHand
          (addToGraveyard (g0.addMana ⟨0⟩ .colorless 1) indominusRexAlpha ⟨0⟩)
          testFlyHexBlueRex ⟨0⟩)
        testMassReanimateRex ⟨0⟩)
      ⟨0⟩ 1
  let rev := handCardNamed g0 ⟨0⟩ "Mass Revival REX"
  let bird := handCardNamed g0 ⟨0⟩ "Sky Shielder REX"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rev.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bird.id])
  let gLengPrompt :=
    match g2.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      if cs.any (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.discardToLibraryTop) then g2
      else mustApply g2 ⟨0⟩ .decline
    | _ => g2
  let lengPromptOk :=
    match gLengPrompt.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      cs.any (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.discardToLibraryTop) &&
        cs.any (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.discardToGraveyardDeclineLeng)
    | _ => false
  -- Branch A: accept Library of Leng -> bird goes to top of library unrevealed -> 0 counters, 0 draws!
  let gTop :=
    match gLengPrompt.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.discardToLibraryTop) with
      | some rid => Idle.settle (mustApply gLengPrompt ⟨0⟩ (.chooseReplacement rid)) 40
      | none => gLengPrompt
    | _ => gLengPrompt
  let rexTop := namedPermanent gTop "Indominus Rex, Alpha"
  let topLibName? := (gTop.player ⟨0⟩).library.back?.bind gTop.findObject? |>.map gTop.name
  let topBranchOk :=
    hasPermanentRex gTop ⟨0⟩ "Indominus Rex, Alpha" &&
      rexTop.status.counterCount .flying == 0 &&
      rexTop.status.counterCount .hexproof == 0 &&
      totalCountersRex rexTop.status == 0 &&
      (gTop.player ⟨0⟩).hand.isEmpty &&
      topLibName? == some "Sky Shielder REX"
  -- Branch B: decline Library of Leng -> bird goes to graveyard -> flying + hexproof counters & 2 draws!
  let gGy :=
    match gLengPrompt.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.discardToGraveyardDeclineLeng) with
      | some rid => Idle.settle (mustApply gLengPrompt ⟨0⟩ (.chooseReplacement rid)) 40
      | none => gLengPrompt
    | _ => gLengPrompt
  let rexGy := namedPermanent gGy "Indominus Rex, Alpha"
  let gyBranchOk :=
    hasPermanentRex gGy ⟨0⟩ "Indominus Rex, Alpha" &&
      rexGy.status.counterCount .flying == 1 &&
      rexGy.status.counterCount .hexproof == 1 &&
      totalCountersRex rexGy.status == 2 &&
      (gGy.player ⟨0⟩).hand.size == 2 &&
      (gGy.player ⟨0⟩).graveyard.any (fun id => (gGy.findObject? id).any (fun o => gGy.name o == "Sky Shielder REX"))
  lengPromptOk && topBranchOk && gyBranchOk

#guard
  -- CR 701.9c + CR 616.1g: mixed 2-card discard with Library of Leng and Doubling Season.
  -- First card (flying, hexproof from blue) goes to top of library via Library of Leng -> contributes
  -- NO counters (not even hexproof). Second card (flying, trample, vigilance) goes to graveyard ->
  -- finalized into rawCounters BEFORE Doubling Season doubles each (1 -> 2), yielding 6 counters & 6 draws.
  let g0 := addPermanent (addPermanent rexMain libraryOfLeng ⟨0⟩ ⟨0⟩) doublingSeason ⟨0⟩ ⟨0⟩
  let g0 :=
    withGreenMana
      (withBlueMana
        (addToHand
          (addToHand
            (addToHand (g0.addMana ⟨0⟩ .colorless 1) indominusRexAlpha ⟨0⟩)
            testFlyHexBlueRex ⟨0⟩)
          testFlyTrampleVigRex ⟨0⟩)
        ⟨0⟩ 2)
      ⟨0⟩ 2
  let rex := handCardNamed g0 ⟨0⟩ "Indominus Rex, Alpha"
  let bird := handCardNamed g0 ⟨0⟩ "Sky Shielder REX"
  let beast := handCardNamed g0 ⟨0⟩ "Horizon Charger REX"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast rex.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bird.id])
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[beast.id])
  -- First discard (Sky Shielder REX): accept Library of Leng -> top of library unrevealed.
  let g4 :=
    match g3.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.discardToLibraryTop) with
      | some rid => mustApply g3 ⟨0⟩ (.chooseReplacement rid)
      | none => g3
    | _ => g3
  -- Second discard (Horizon Charger REX): decline Library of Leng -> graveyard.
  let g5 :=
    match g4.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      match cs.find? (fun (r : ReplacementId) => r.kind == ReplacementEffectKind.discardToGraveyardDeclineLeng) with
      | some rid => mustApply g4 ⟨0⟩ (.chooseReplacement rid)
      | none => g4
    | _ => g4
  let gDone := Idle.settle g5 40
  let p := namedPermanent gDone "Indominus Rex, Alpha"
  p.status.counterCount .hexproof == 0 &&
    p.status.counterCount .flying == 2 &&
    p.status.counterCount .trample == 2 &&
    p.status.counterCount .vigilance == 2 &&
    totalCountersRex p.status == 6 &&
    (gDone.player ⟨0⟩).hand.size == 6

/-! ### 2. Blue, Loyal Raptor (12802, 12811) & Owen Grady, Raptor Trainer (12811) -/

#guard
  -- 12811: combined Partner With Commander color identity for Blue + Owen is {G, U, R} (not W or B).
  let ci := commanderColorIdentity #[blueLoyalRaptor, owenGradyRaptorTrainer]
  ci.contains .green && ci.contains .blue && ci.contains .red &&
    !ci.contains .white && !ci.contains .black &&
    #[forest, island, mountain, huntingVelociraptor, crestingMosasaurus].all
      (cardDirectlyAllowedInCommanderCI ci false #[]) &&
    !cardDirectlyAllowedInCommanderCI ci false #[] plains &&
    !cardDirectlyAllowedInCommanderCI ci false #[] swamp

#guard
  -- Owen puts a trample counter on Blue; Blue also has TWO +1/+1 counters ->
  -- another Dinosaur entering gets ONE +1/+1 counter and ONE trample counter!
  let g0 := readyBfRex (addPermanent (addPermanent rexMain blueLoyalRaptor ⟨0⟩ ⟨0⟩) owenGradyRaptorTrainer ⟨0⟩ ⟨0⟩)
  let blue := namedPermanent g0 "Blue, Loyal Raptor"
  let g0 := g0.addCounters blue .plusOnePlusOne 2
  let owen := namedPermanent g0 "Owen Grady, Raptor Trainer"
  -- Activate Owen targeting Blue, choose trample counter
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.activate owen.id 0)) ⟨0⟩ (.target (.permanent blue.id)))
  let g2 :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.counterModify _ kinds _)) =>
      let idx := (kinds.findIdx? (· == CounterKind.trample)).getD 2
      Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode idx)) 20
    | _ => Idle.settle g1 20
  let g3 := withGreenMana (addToHand (g2.addMana ⟨0⟩ .colorless 2) testDinoPlainRex ⟨0⟩) ⟨0⟩ 1
  let d := handCardNamed g3 ⟨0⟩ "Plain Dino REX"
  let gDone := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast d.id)) ⟨0⟩ .pay) 30
  let dino := namedPermanent gDone "Plain Dino REX"
  (namedPermanent gDone "Blue, Loyal Raptor").status.counterCount .trample == 1 &&
    dino.status.counterCount .plusOnePlusOne == 1 &&
    dino.status.counterCount .trample == 1 &&
    totalCountersRex dino.status == 2

#guard
  -- 12802: Blue entering WITH a +1/+1 counter at the SAME time as another Dinosaur does NOT
  -- give the other Dinosaur counters!
  let g0 :=
    withBlackMana
      (addToHand
        (addToGraveyard
          (addToGraveyard
            (addPermanent (rexMain.addMana ⟨0⟩ .colorless 1) testLegendCounterEnchRex ⟨0⟩ ⟨0⟩)
            blueLoyalRaptor ⟨0⟩)
          testDinoPlainRex ⟨0⟩)
        testMassReanimateRex ⟨0⟩)
      ⟨0⟩ 1
  let rev := handCardNamed g0 ⟨0⟩ "Mass Revival REX"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rev.id)) ⟨0⟩ .pay) 40
  let blue := namedPermanent gDone "Blue, Loyal Raptor"
  let dino := namedPermanent gDone "Plain Dino REX"
  blue.status.counterCount .plusOnePlusOne == 1 && totalCountersRex dino.status == 0

/-! ### 3. Ian Malcolm, Chaotician (12801, 12815, 12818) -/

#guard
  -- 12801 + 12815: P0 draws 1st card BEFORE Ian enters, then Ian enters, then P0 draws 2nd card ->
  -- Ian triggers & exiles top card (Blue Study REX); P0 draws 3rd card -> no 2nd trigger!
  -- On P1's turn, P1 casts P0's exiled Blue Study REX using RED mana; P1 can't cast a 2nd exiled spell
  -- or P1's own exiled card, and can't cast a sorcery during combat (12815)!
  let g0 := clearLibRex (clearLibRex rexMain ⟨0⟩) ⟨1⟩
  -- Top of library is the back: draw #1 = plains, draw #2 = forest, trigger exiles testBlueSorceryRex, draw #3 = mountain
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) testBlueSorceryRex ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩
  -- P0 draws 1st card before Ian enters
  let g1 := g0.drawOneCard ⟨0⟩
  let g1 := addPermanent g1 ianMalcolmChaotician ⟨0⟩ ⟨0⟩
  -- P0 draws 2nd card -> triggers Ian! Exiles top card (testBlueSorceryRex) linked to Ian!
  let g2 := Idle.settle ((g1.drawOneCard ⟨0⟩).receivePriority ⟨0⟩) 30
  let ex1 := g2.objects.filter (fun o => o.zone == .exile && o.owner == ⟨0⟩)
  -- P0 draws 3rd card -> does NOT trigger again!
  let g3 := Idle.settle ((g2.drawOneCard ⟨0⟩).receivePriority ⟨0⟩) 30
  let exAfter3rd := g3.objects.filter (fun o => o.zone == .exile && o.owner == ⟨0⟩)
  -- P0 cannot cast P0's own exiled card!
  let p0OwnRejected :=
    match ex1[0]? with
    | some o => isErrRex ((withRedMana g3 ⟨0⟩ 2).apply ⟨0⟩ (.cast o.id))
    | none => false
  -- Also put another P0 card and a P1 card exiled by Ian so we can verify once-per-turn cap & ownership check
  let ian := namedPermanent g3 "Ian Malcolm, Chaotician"
  let (g3, extraEx) := addExiledByRex g3 testBlueSorceryRex ⟨0⟩ ian.id
  let (g3, p1OwnEx) := addExiledByRex g3 testBlueSorceryRex ⟨1⟩ ian.id
  -- Advance to P1's main phase (with library cards for P1's draw step + Blue Study draw)
  let g3 := addToLibraryTop (addToLibraryTop (addToLibraryTop g3 mountain ⟨1⟩) mountain ⟨1⟩) mountain ⟨1⟩
  let gP1 := advanceToPlayerMainRex g3 ⟨1⟩
  let gP1 := withRedMana gP1 ⟨1⟩ 3
  -- P1 cannot cast P1's own exiled card
  let p1OwnRejected := isErrRex (gP1.apply ⟨1⟩ (.cast p1OwnEx.id))
  -- Check sorcery timing restriction during combat (12815)
  let gCombat := withRedMana (skipTo gP1 .beginningOfCombat 30) ⟨1⟩ 2
  let sorceryCombatRejected :=
    match ex1[0]? with
    | some o => isErrRex (gCombat.apply ⟨1⟩ (.cast o.id))
    | none => false
  -- In P1's main phase, P1 casts P0's exiled Blue Study REX using RED mana!
  let handBefore := (gP1.player ⟨1⟩).hand.size
  let (castOk, secondRejected) :=
    match ex1[0]? with
    | some o =>
      let gCast := Idle.settle (mustApply (mustApply gP1 ⟨1⟩ (.cast o.id)) ⟨1⟩ .pay) 30
      let drew := (gCast.player ⟨1⟩).hand.size == handBefore + 1
      -- Second spell exiled with Ian in the same turn is rejected (once per turn)!
      let secRej := isErrRex (gCast.apply ⟨1⟩ (.cast extraEx.id))
      (drew, secRej)
    | none => (false, false)
  ex1.size == 1 && exAfter3rd.size == 1 &&
    p0OwnRejected && p1OwnRejected && sorceryCombatRejected && castOk && secondRejected

#guard
  -- 12818: Snow mana {S} CANNOT be paid using nonsnow mana via Ian Malcolm,
  -- and the flow solver (`canPayFromSources` / `canPaySpellCostFromSources` / `planStandaloneManaPayment`)
  -- itself rejects nonsnow mana & nonsnow lands rather than offering an impossible cast;
  -- while a Snow Basic Land CAN pay {S} (both via solver plan and live cast)!
  let g0 := addPermanent rexMain ianMalcolmChaotician ⟨0⟩ ⟨0⟩
  let ian := namedPermanent g0 "Ian Malcolm, Chaotician"
  -- Exiled card owned by P1 so P0 can cast it on P0's turn
  let (g0, snowEx) := addExiledByRex g0 testSnowSpellRex ⟨1⟩ ian.id
  let g0 := addToLibraryTop g0 forest ⟨0⟩
  -- Nonsnow red mana (no tap sources) -> pool.canPay, canPayFromSources, canPaySpellCostFromSources,
  -- planStandaloneManaPayment, and Agent ALL reject directly, and a forced cast+pay reverses to exile!
  let gNonSnow := withRedMana g0 ⟨0⟩ 1
  let redPool := (gNonSnow.player ⟨0⟩).manaPool
  let anySpend : ManaSpend := { spendAsAnyType := true }
  let nonSnowSolverRejected :=
    !redPool.canPay testSnowSpellRex.manaCost anySpend &&
    !gNonSnow.canPayFromSources redPool testSnowSpellRex.manaCost [] anySpend &&
    !gNonSnow.canPayFromSources redPool { symbols := #[.legendary] } [] anySpend &&
    !gNonSnow.canPaySpellCostFromSources ⟨0⟩ snowEx testSnowSpellRex.manaCost &&
    (gNonSnow.planStandaloneManaPayment ⟨0⟩ testSnowSpellRex.manaCost anySpend).isNone &&
    (match Agent.choose gNonSnow ⟨0⟩ with | some (.cast id) => id != snowEx.id | _ => true) &&
    match gNonSnow.apply ⟨0⟩ (.cast snowEx.id) with
    | .error _ => true
    | .ok gP =>
      match gP.apply ⟨0⟩ .pay with
      | .error _ => true
      | .ok gRev => gRev.stack.isEmpty && (gRev.findObject? snowEx.id).map (·.zone) == some .exile
  -- Adding an ordinary non-snow Mountain still fails `canPayFromSources` and `canPaySpellCostFromSources`!
  let gNonSnowMtn := addPermanent gNonSnow mountain ⟨0⟩ ⟨0⟩
  let nonSnowMtnRejected :=
    !gNonSnowMtn.canPayFromSources (gNonSnowMtn.player ⟨0⟩).manaPool testSnowSpellRex.manaCost
      (gNonSnowMtn.manaSources ⟨0⟩).toList anySpend &&
    !gNonSnowMtn.canPaySpellCostFromSources ⟨0⟩ snowEx testSnowSpellRex.manaCost &&
    (gNonSnowMtn.planStandaloneManaPayment ⟨0⟩ testSnowSpellRex.manaCost anySpend).isNone &&
    (match Agent.choose gNonSnowMtn ⟨0⟩ with | some (.cast id) => id != snowEx.id | _ => true)
  -- Adding a Snow Basic Land alongside an ordinary Mountain -> solver accepts and plans tapping ONLY the Snow land!
  let gSnow := addPermanent (addPermanent g0 mountain ⟨0⟩ ⟨0⟩) testSnowForestRex ⟨0⟩ ⟨0⟩
  let sForest := namedPermanent gSnow "Snow-Covered Forest REX"
  let snowPlanOk :=
    gSnow.canPayFromSources (gSnow.player ⟨0⟩).manaPool testSnowSpellRex.manaCost
      (gSnow.manaSources ⟨0⟩).toList anySpend &&
    gSnow.canPaySpellCostFromSources ⟨0⟩ snowEx testSnowSpellRex.manaCost &&
    match gSnow.planStandaloneManaPayment ⟨0⟩ testSnowSpellRex.manaCost anySpend with
    | some pl => pl.steps.size == 1 && pl.steps.all (fun (o, _) => o.id == sForest.id)
    | none => false
  -- Tapping the Snow Basic Land produces snow mana -> CAN pay {S}!
  let gSnowTapped := mustApply gSnow ⟨0⟩ (.tapForMana sForest.id (.colored .green))
  let handBefore := (gSnowTapped.player ⟨0⟩).hand.size
  let gDone := Idle.settle (mustApply (mustApply gSnowTapped ⟨0⟩ (.cast snowEx.id)) ⟨0⟩ .pay) 30
  nonSnowSolverRejected && nonSnowMtnRejected && snowPlanOk &&
    (gDone.player ⟨0⟩).hand.size == handBefore + 1

#guard
  -- CR 107.4h optimal `{S}` + `{L}` allocation across single-qualification vs dual-qualification units:
  -- Pool with 1 unrestricted `{C}` from a snow legendary source + 1 unrestricted `{G}` from a snow-only
  -- source pays AND fully covers BOTH `{S}{L}` and `{L}{S}` (under both `spendAsAnyType` and default spend),
  -- and symmetrically for `{C}` snow+legendary + `{G}` legendary-only, as well as `{S}{L}{1}` with `.cantPayGeneric`.
  let costSL : ManaCost := { symbols := #[.snow, .legendary] }
  let costLS : ManaCost := { symbols := #[.legendary, .snow] }
  let anySpend : ManaSpend := { spendAsAnyType := true }
  let anyColSpend : ManaSpend := { spendAsAnyColor := true }
  let poolSnowOnly : ManaPool :=
    ((ManaPool.empty.add .colorless 1 (fromSnow := true) (fromLegendary := true)).add
      (.colored .green) 1 (fromSnow := true) (fromLegendary := false))
  let poolLegOnly : ManaPool :=
    ((ManaPool.empty.add .colorless 1 (fromSnow := true) (fromLegendary := true)).add
      (.colored .green) 1 (fromSnow := false) (fromLegendary := true))
  let bothOrdersOk (pl : ManaPool) (sp : ManaSpend) : Bool :=
    pl.canPay costSL sp && pl.canPay costLS sp &&
    pl.coveredMana costSL sp == 2 && pl.coveredMana costLS sp == 2
  -- Also test `.cantPayGeneric` dual-qualified unit + two unrestricted single-qualified units paying `{S}{L}{1}` / `{L}{S}{1}`:
  let costSL1 : ManaCost := { symbols := #[.snow, .legendary, .generic 1] }
  let costLS1 : ManaCost := { symbols := #[.legendary, .snow, .generic 1] }
  let poolCantGen : ManaPool :=
    (((ManaPool.empty.add (.colored .red) 1 (restriction := some .cantPayGeneric) (fromSnow := true) (fromLegendary := true)).add
      (.colored .green) 1 (fromSnow := true)).add
      (.colored .white) 1 (fromLegendary := true))
  let cantGenOk :=
    poolCantGen.canPay costSL1 anySpend && poolCantGen.canPay costLS1 anySpend &&
    poolCantGen.coveredMana costSL1 anySpend == 3 && poolCantGen.coveredMana costLS1 anySpend == 3 &&
    poolCantGen.canPay costSL1 {} && poolCantGen.canPay costLS1 {} &&
    poolCantGen.coveredMana costSL1 {} == 3 && poolCantGen.coveredMana costLS1 {} == 3
  -- Also verify the flow/plan solver handles `{S}{L}` / `{L}{S}` with a Legendary Snow Land + Snow-Only Land:
  let legSnowLand : CardDef := fromOracle [
    "Frozen Shrine REX",
    "Legendary Snow Land",
    "{T}: Add {C}."
  ]
  let gSL := addPermanent (addPermanent rexMain legSnowLand ⟨0⟩ ⟨0⟩) testSnowForestRex ⟨0⟩ ⟨0⟩
  let gSLSources := (gSL.manaSources ⟨0⟩).toList
  let solverSLOk :=
    gSL.canPayFromSources ManaPool.empty costSL gSLSources anySpend &&
    gSL.canPayFromSources ManaPool.empty costLS gSLSources anySpend &&
    (gSL.planStandaloneManaPayment ⟨0⟩ costSL anySpend).isSome &&
    (gSL.planStandaloneManaPayment ⟨0⟩ costLS anySpend).isSome &&
    !gSL.canPayFromSources ManaPool.empty { symbols := #[.legendary, .legendary] } gSLSources anySpend
  bothOrdersOk poolSnowOnly anySpend && bothOrdersOk poolSnowOnly {} && bothOrdersOk poolSnowOnly anyColSpend &&
    bothOrdersOk poolLegOnly anySpend && bothOrdersOk poolLegOnly {} && bothOrdersOk poolLegOnly anyColSpend &&
    cantGenOk && solverSLOk

#guard
  -- Mixed `{S}` + colored/colorless/twobrid costs in `ManaPool` and `ManaSolver`:
  -- 1) `{S}{U}` with `[snow U, ordinary U]` vs `[ordinary U, snow U]` (both pool orders):
  --    payment, `coveredMana == 2`, and empty-plan consistency with `planStandaloneManaPayment`.
  -- 2) `{S}{C}` under `spendAsAnyColor` with `[snow C, ordinary C]` vs `[ordinary C, snow C]`.
  -- 3) `{S}{U}{G}` with floating `[snow U, snow G]` and 1 untapped ordinary Forest (or Island):
  --    `canPayFromSources` and `planStandaloneManaPayment` search alternative residual pools
  --    instead of getting stuck on the `{U}` tie-break, and prefer tapping a land over a creature.
  -- 4) `{S}` with Snow-Covered Forest + ready snow creature producing `{U}` (or `{G}`), in BOTH
  --    source orders: `planStandaloneManaPayment` preserves creature-avoidance and taps the land.
  let costSU : ManaCost := { symbols := #[.snow, .colored .blue] }
  let costSC : ManaCost := { symbols := #[.snow, .colorless] }
  let costSUG : ManaCost := { symbols := #[.snow, .colored .blue, .colored .green] }
  let costS : ManaCost := { symbols := #[.snow] }
  let costSTwobrid : ManaCost := { symbols := #[.snow, .twobrid .blue] }
  let anySpend : ManaSpend := { spendAsAnyType := true }
  let anyColSpend : ManaSpend := { spendAsAnyColor := true }
  -- 1) Both pool orders for `{S}{U}`
  let poolSnowFirst : ManaPool :=
    (ManaPool.empty.add (.colored .blue) 1 (fromSnow := true)).add (.colored .blue) 1
  let poolOrdFirst : ManaPool :=
    (ManaPool.empty.add (.colored .blue) 1).add (.colored .blue) 1 (fromSnow := true)
  let poolSnowCantGen : ManaPool :=
    (ManaPool.empty.add (.colored .blue) 1 (restriction := some .cantPayGeneric) (fromSnow := true)).add
      (.colored .blue) 1
  let poolOneSnowU : ManaPool := ManaPool.empty.add (.colored .blue) 1 (fromSnow := true)
  let poolOneSnowR : ManaPool := ManaPool.empty.add (.colored .red) 1 (fromSnow := true)
  let suOk :=
    poolSnowFirst.canPay costSU {} && poolSnowFirst.coveredMana costSU {} == 2 &&
    poolOrdFirst.canPay costSU {} && poolOrdFirst.coveredMana costSU {} == 2 &&
    poolSnowCantGen.canPay costSU {} && poolSnowCantGen.coveredMana costSU {} == 2 &&
    poolOneSnowU.coveredMana costSTwobrid {} == 2 &&
    poolOneSnowU.coveredMana costSTwobrid anySpend == 2 &&
    poolOneSnowU.coveredMana costSTwobrid anyColSpend == 2 &&
    poolOneSnowR.coveredMana costSTwobrid anySpend == 2 &&
    poolOneSnowR.coveredMana costSTwobrid anyColSpend == 2
  -- 2) Both pool orders for `{S}{C}` under `spendAsAnyColor`
  let poolSC1 : ManaPool := (ManaPool.empty.add .colorless 1 (fromSnow := true)).add .colorless 1
  let poolSC2 : ManaPool := (ManaPool.empty.add .colorless 1).add .colorless 1 (fromSnow := true)
  let scOk :=
    poolSC1.canPay costSC anyColSpend && poolSC1.coveredMana costSC anyColSpend == 2 &&
    poolSC2.canPay costSC anyColSpend && poolSC2.coveredMana costSC anyColSpend == 2
  -- 3) `{S}{U}{G}` with floating `[snow U, snow G]` and 1 ordinary Forest (or Island), plus pool-only `[snow U, snow G, ord G]`
  let poolSUG : ManaPool :=
    (ManaPool.empty.add (.colored .blue) 1 (fromSnow := true)).add (.colored .green) 1 (fromSnow := true)
  let poolSUGPlusG : ManaPool := poolSUG.add (.colored .green) 1
  let gBaseForest := addPermanent rexMain forest ⟨0⟩ ⟨0⟩
  let gForestWithPool : Game :=
    { gBaseForest with players := gBaseForest.players.map fun pl =>
        if pl.id == ⟨0⟩ then { pl with manaPool := poolSUG } else pl }
  let ordForest := namedPermanent gForestWithPool "Forest"
  let gBaseIsland := addPermanent rexMain island ⟨0⟩ ⟨0⟩
  let gIslandWithPool : Game :=
    { gBaseIsland with players := gBaseIsland.players.map fun pl =>
        if pl.id == ⟨0⟩ then { pl with manaPool := poolSUG } else pl }
  let ordIsland := namedPermanent gIslandWithPool "Island"
  let ordBlueDork : CardDef := fromOracle [
    "Blue Dork REX",
    "{U}",
    "Creature — Wizard",
    "1/1",
    "{T}: Add {U}."
  ]
  let gDorkAndForest0 := readyBfRex (addPermanent (addPermanent rexMain ordBlueDork ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩)
  let gDorkAndForest : Game :=
    { gDorkAndForest0 with players := gDorkAndForest0.players.map fun pl =>
        if pl.id == ⟨0⟩ then { pl with manaPool := poolSUG } else pl }
  let ordForest2 := namedPermanent gDorkAndForest "Forest"
  let sugOk :=
    poolSUGPlusG.canPay costSUG {} && poolSUGPlusG.coveredMana costSUG {} == 3 &&
    gForestWithPool.canPayFromSources poolSUG costSUG (gForestWithPool.manaSources ⟨0⟩).toList {} &&
    (match gForestWithPool.planStandaloneManaPayment ⟨0⟩ costSUG {} with
     | some pl => pl.steps.size == 1 && pl.steps.all (fun (o, _) => o.id == ordForest.id)
     | none => false) &&
    gIslandWithPool.canPayFromSources poolSUG costSUG (gIslandWithPool.manaSources ⟨0⟩).toList {} &&
    (match gIslandWithPool.planStandaloneManaPayment ⟨0⟩ costSUG {} with
     | some pl => pl.steps.size == 1 && pl.steps.all (fun (o, _) => o.id == ordIsland.id)
     | none => false) &&
    (gDorkAndForest.manaSources ⟨0⟩).size == 2 &&
    (match gDorkAndForest.planStandaloneManaPayment ⟨0⟩ costSUG {} with
     | some pl => pl.steps.size == 1 && pl.steps.all (fun (o, _) => o.id == ordForest2.id)
     | none => false)
  -- 4) Creature-avoidance preference in BOTH source orders for `{S}` (different colors AND same color)
  let snowBlueDork : CardDef := fromOracle [
    "Frost Mystic REX",
    "{U}",
    "Snow Creature — Wizard",
    "1/1",
    "{T}: Add {U}."
  ]
  let snowGreenDork : CardDef := fromOracle [
    "Boreal Druid REX",
    "{G}",
    "Snow Creature — Elf Druid",
    "1/1",
    "{T}: Add {G}."
  ]
  let gLandFirst := readyBfRex (addPermanent (addPermanent rexMain testSnowForestRex ⟨0⟩ ⟨0⟩) snowBlueDork ⟨0⟩ ⟨0⟩)
  let sf1 := namedPermanent gLandFirst "Snow-Covered Forest REX"
  let gCreatFirst := readyBfRex (addPermanent (addPermanent rexMain snowBlueDork ⟨0⟩ ⟨0⟩) testSnowForestRex ⟨0⟩ ⟨0⟩)
  let sf2 := namedPermanent gCreatFirst "Snow-Covered Forest REX"
  let gSameColorCreatFirst := readyBfRex (addPermanent (addPermanent rexMain snowGreenDork ⟨0⟩ ⟨0⟩) testSnowForestRex ⟨0⟩ ⟨0⟩)
  let sf3 := namedPermanent gSameColorCreatFirst "Snow-Covered Forest REX"
  let tapsOnly (g : Game) (targetId : ObjectId) (sp : ManaSpend) : Bool :=
    (g.manaSources ⟨0⟩).size == 2 &&
    match g.planStandaloneManaPayment ⟨0⟩ costS sp with
    | some pl => pl.steps.size == 1 && pl.steps.all (fun (o, _) => o.id == targetId)
    | none => false
  let prefOk :=
    tapsOnly gLandFirst sf1.id {} && tapsOnly gLandFirst sf1.id anySpend &&
    tapsOnly gCreatFirst sf2.id {} && tapsOnly gCreatFirst sf2.id anySpend &&
    tapsOnly gSameColorCreatFirst sf3.id {} && tapsOnly gSameColorCreatFirst sf3.id anySpend
  suOk && scOk && sugOk && prefOk

#guard
  -- Two-Headed Giant shared team turn (CR 805.4 / 810.2): Ian Malcolm's "once during each of their turns"
  -- permission tracks usage per player + Ian, so BOTH teammates on the active team can each cast one
  -- non-owned exiled spell on the same shared turn, and neither can cast a second.
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 60
  let h0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != h0 && g2h0.areTeammates h0 pl.id).get!.id
  let opp0 := (g2h0.livingPlayers.find? fun pl => pl.id != h0 && !g2h0.areTeammates h0 pl.id).get!.id
  let g2h0 := addPermanent g2h0 ianMalcolmChaotician opp0 opp0
  let ian := namedPermanent g2h0 "Ian Malcolm, Chaotician"
  let (g2h0, ex1) := addExiledByRex g2h0 testBlueSorceryRex opp0 ian.id
  let (g2h0, ex2) := addExiledByRex g2h0 testBlueSorceryRex opp0 ian.id
  let (g2h0, ex3) := addExiledByRex g2h0 testBlueSorceryRex opp0 ian.id
  let g2h0 := withRedMana (withRedMana g2h0 h0 3) mate 3
  let g2h0 := addToLibraryTop (addToLibraryTop g2h0 forest h0) mountain mate
  let turn0 := g2h0.turnNumber
  let h0Hand0 := (g2h0.player h0).hand.size
  -- Head 0 casts first exiled spell (succeeds) and cannot cast a second on the same turn.
  let gAfterH0 := Idle.settle (mustApply (mustApply g2h0 h0 (.cast ex1.id)) h0 .pay) 40
  let h0CastOk := (gAfterH0.player h0).hand.size == h0Hand0 + 1
  let h0SecondRejected := isErrRex (gAfterH0.apply h0 (.cast ex2.id))
  -- Advance to teammate's active seat within the SAME shared turn (`turnNumber == turn0`):
  -- teammate casts one exiled spell (succeeds) and cannot cast a second on the same turn.
  let gMateTurn := withRedMana (skipTo (gAfterH0.beginStep .cleanup) .precombatMain 40) mate 3
  let mateHand0 := (gMateTurn.player mate).hand.size
  let gAfterMate := Idle.settle (mustApply (mustApply gMateTurn mate (.cast ex2.id)) mate .pay) 40
  let mateCastOk :=
    gMateTurn.activePlayer == mate &&
      gMateTurn.turnNumber == turn0 &&
      gAfterMate.turnNumber == turn0 &&
      (gAfterMate.player mate).hand.size == mateHand0 + 1
  let mateSecondRejected := isErrRex (gAfterMate.apply mate (.cast ex3.id))
  h0CastOk && h0SecondRejected && mateCastOk && mateSecondRejected

#guard
  -- CR 106.6 / 609.4b (`spendAsAnyType` preserves generic vs non-generic pips):
  -- The exact same red mana unit with `.cantPayGeneric` CAN pay for an exiled `{U}` spell
  -- (and an exiled `{C}` spell) under Ian Malcolm, yet CANNOT pay for an exiled `{1}` spell!
  let g0 := readyBfRex (addPermanent (addPermanent rexMain ianMalcolmChaotician ⟨0⟩ ⟨0⟩) testCantPayGenericDorkRex ⟨0⟩ ⟨0⟩)
  let ian := namedPermanent g0 "Ian Malcolm, Chaotician"
  let dork := namedPermanent g0 "Restricted Conduit REX"
  let g0 := addToLibraryTop g0 forest ⟨0⟩
  let gWithUnit := mustApply g0 ⟨0⟩ (.tapForMana dork.id (.colored .red))
  let hasRestrictedUnit :=
    (gWithUnit.player ⟨0⟩).manaPool.units.any (fun u => u.mana == .colored .red && u.restriction == some .cantPayGeneric)
  -- Case A: exiled `{U}` spell paid with the restricted `{R}` unit -> succeeds!
  let (gU0, exU) := addExiledByRex gWithUnit testBlueSorceryRex ⟨1⟩ ian.id
  let gUDone := Idle.settle (mustApply (mustApply gU0 ⟨0⟩ (.cast exU.id)) ⟨0⟩ .pay) 30
  let blueOk := (gUDone.player ⟨0⟩).hand.size == 1 && (gUDone.player ⟨0⟩).manaPool.isEmpty
  -- Case B: exiled `{C}` spell paid with the same restricted `{R}` unit -> succeeds!
  let (gC0, exC) := addExiledByRex gWithUnit testColorlessSorceryRex ⟨1⟩ ian.id
  let gCDone := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.cast exC.id)) ⟨0⟩ .pay) 30
  let colorlessOk := (gCDone.player ⟨0⟩).hand.size == 1 && (gCDone.player ⟨0⟩).manaPool.isEmpty
  -- Case C: exiled `{1}` spell with the same restricted `{R}` unit -> rejected or reversed under CR 734.1!
  let (gGen0, exGen) := addExiledByRex gWithUnit testGenericSorceryRex ⟨1⟩ ian.id
  let genericRejected :=
    match gGen0.apply ⟨0⟩ (.cast exGen.id) with
    | .error _ => true
    | .ok gProp =>
      match gProp.apply ⟨0⟩ .pay with
      | .error _ => true
      | .ok gRev =>
        gRev.stack.isEmpty &&
          (gRev.findObject? exGen.id).any (·.zone == .exile) &&
          (gRev.player ⟨0⟩).hand.isEmpty
  hasRestrictedUnit && blueOk && colorlessOk && genericRejected

/-! ### 4. Swooping Pteranodon (12817) -/

#guard
  -- 12817: ETB targets ONLY opponent's creature (not a land yet); gains control, untaps,
  -- grants flying & haste until EOT; at next end step delayed trigger targets a land -> deals 3 damage!
  let g0 := addPermanent (addPermanent (addPermanent rexMain grizzlyBears ⟨1⟩ ⟨1⟩) mountain ⟨0⟩ ⟨0⟩) forest ⟨1⟩ ⟨1⟩
  let oppBear := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.becomeTapped oppBear
  let g0 := withWhiteMana (withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) swoopingPteranodon ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let ptero := handCardNamed g0 ⟨0⟩ "Swooping Pteranodon"
  -- Cast Swooping Pteranodon -> enters -> ETB triggers needing ONLY 1 target (opponent's creature)
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ptero.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent oppBear.id))) 30
  let stolen := namedPermanent g2 "Grizzly Bears"
  let stolenOk :=
    g2.controlledBy stolen ⟨0⟩ && !stolen.status.tapped &&
      g2.hasSimpleKeyword stolen .flying && g2.hasSimpleKeyword stolen .haste
  -- Advance to end step delayed trigger target choice -> choose target LAND, then deals 3 lethal damage to Bear!
  let gEnd := skipToPending g2 (.chooseTargets ⟨0⟩) 40
  let mtn := namedPermanent gEnd "Mountain"
  let gAfterEnd := Idle.settle (mustApply gEnd ⟨0⟩ (.target (.permanent mtn.id))) 30
  gEnd.step == .end && stolenOk && !onBattlefield gAfterEnd "Grizzly Bears"

#guard
  -- Another flying Dinosaur entering triggers Swooping Pteranodon; non-flying Dinosaur does NOT!
  let g0 := addPermanent (addPermanent rexMain swoopingPteranodon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let oppBear := namedPermanent g0 "Grizzly Bears"
  -- Non-flying Dinosaur enters -> no trigger
  let gPlain := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) testDinoPlainRex ⟨0⟩) ⟨0⟩ 1
  let pd := handCardNamed gPlain ⟨0⟩ "Plain Dino REX"
  let gAfterPlain := Idle.settle (mustApply (mustApply gPlain ⟨0⟩ (.cast pd.id)) ⟨0⟩ .pay) 30
  let plainNoSteal := gAfterPlain.controlledBy (namedPermanent gAfterPlain "Grizzly Bears") ⟨1⟩
  -- Flying Dinosaur enters -> triggers Swooping Pteranodon!
  let gFly := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) testDinoFlyingRex ⟨0⟩) ⟨0⟩ 1
  let fd := handCardNamed gFly ⟨0⟩ "Winged Dino REX"
  let gFly1 := passBoth (mustApply (mustApply gFly ⟨0⟩ (.cast fd.id)) ⟨0⟩ .pay)
  let gAfterFly := Idle.settle (mustApply gFly1 ⟨0⟩ (.target (.permanent oppBear.id))) 30
  plainNoSteal && gAfterFly.controlledBy (namedPermanent gAfterFly "Grizzly Bears") ⟨0⟩

/-! ### 5. Henry Wu, InGen Geneticist (12807, 12823) -/

#guard
  -- Exploiting a non-Human power 2 creature -> draw 1, 0 Treasures.
  -- Exploiting a non-Human power 3 creature (2/2 + +1/+1 counter = LKI power 3!) -> draw 1, 1 Treasure!
  let g0 := addPermanent (addPermanent rexMain henryWuInGenGeneticist ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) testHumanVanillaRex ⟨0⟩) ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let intern := handCardNamed g0 ⟨0⟩ "Field Intern REX"
  -- Case A: bear has power 2 -> draw 1, 0 Treasures
  let gA1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast intern.id)) ⟨0⟩ .pay))
  let gADone := Idle.settle (mustApply gA1 ⟨0⟩ (.choosePermanents #[bear.id])) 40
  let caseAOk := (gADone.player ⟨0⟩).hand.size == 1 && countPermanentsRex gADone ⟨0⟩ "Treasure" == 0
  -- Case B: bear has a +1/+1 counter (LKI battlefield power 3!) -> draw 1, 1 Treasure!
  let gB0 := g0.addCounters bear .plusOnePlusOne 1
  let gB1 := passBoth (passBoth (mustApply (mustApply gB0 ⟨0⟩ (.cast intern.id)) ⟨0⟩ .pay))
  let gBDone := Idle.settle (mustApply gB1 ⟨0⟩ (.choosePermanents #[bear.id])) 40
  let caseBOk := (gBDone.player ⟨0⟩).hand.size == 1 && countPermanentsRex gBDone ⟨0⟩ "Treasure" == 1
  caseAOk && caseBOk

#guard
  -- 12807 + 12823: Henry Wu can sacrifice himself to his own exploit (12823), and exploiting
  -- a Human creature with power 3+ does NOT trigger Henry Wu's draw/Treasure ability (12807)!
  let g0 := addPermanent rexMain testHumanVanillaRex ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (withGreenMana (withBlackMana (addToHand g0 henryWuInGenGeneticist ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let hw := handCardNamed g0 ⟨0⟩ "Henry Wu, InGen Geneticist"
  let intern := namedPermanent g0 "Field Intern REX"
  -- Case A: Henry Wu exploits the 3/3 Human -> 0 draws, 0 Treasures (12807)
  let gA1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast hw.id)) ⟨0⟩ .pay))
  let gADone := Idle.settle (mustApply gA1 ⟨0⟩ (.choosePermanents #[intern.id])) 40
  let humanNoTrig :=
    !onBattlefield gADone "Field Intern REX" &&
      (gADone.player ⟨0⟩).hand.size == 0 && countPermanentsRex gADone ⟨0⟩ "Treasure" == 0
  -- Case B: Henry Wu sacrifices HIMSELF to exploit (12823) -> leaves battlefield, 0 draws, 0 Treasures
  let hwPerm := namedPermanent gA1 "Henry Wu, InGen Geneticist"
  let gBDone := Idle.settle (mustApply gA1 ⟨0⟩ (.choosePermanents #[hwPerm.id])) 40
  let selfSacOk :=
    !onBattlefield gBDone "Henry Wu, InGen Geneticist" &&
      (gBDone.player ⟨0⟩).hand.size == 0 && countPermanentsRex gBDone ⟨0⟩ "Treasure" == 0
  humanNoTrig && selfSacOk

/-! ### 6. Ellie and Alan, Paleontologists -/

#guard
  -- {T}, exile MV 3 creature from graveyard -> Discover 3 (exiles until MV <= 3 nonland, casts free)!
  -- Exiling MV 0 creature -> Discover 0 (hits Tiny Hatchling MV 0, skips Grizzly Bears MV 2)!
  -- Sorcery speed only (rejected in combat).
  let g0 := clearLibRex (readyBfRex (addPermanent rexMain ellieAndAlanPaleontologists ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let g0 := addToGraveyard g0 testThreeMvCreatureRex ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) forest ⟨0⟩
  let ea := namedPermanent g0 "Ellie and Alan, Paleontologists"
  let fossil := namedGraveyardCard g0 ⟨0⟩ "Amber Fossil REX"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate ea.id 0)) ⟨0⟩ (.choosePermanents #[fossil.id])
  let gDone := Idle.settle g1 50
  -- MV 0 discover test
  let gZ0 := clearLibRex (readyBfRex (addPermanent rexMain ellieAndAlanPaleontologists ⟨0⟩ ⟨0⟩)) ⟨0⟩
  let gZ0 := addToGraveyard gZ0 testZeroMvCreatureRex ⟨0⟩
  let gZ0 := addToLibraryTop (addToLibraryTop gZ0 testZeroMvCreatureRex ⟨0⟩) grizzlyBears ⟨0⟩
  let eaZ := namedPermanent gZ0 "Ellie and Alan, Paleontologists"
  let hatchGy := namedGraveyardCard gZ0 ⟨0⟩ "Tiny Hatchling REX"
  let gZ1 := mustApply (mustApply gZ0 ⟨0⟩ (.activate eaZ.id 0)) ⟨0⟩ (.choosePermanents #[hatchGy.id])
  let gZDone := Idle.settle gZ1 50
  -- Sorcery speed restriction (rejected in combat)
  let gCombat := skipTo g0 .beginningOfCombat 30
  let combatRejected := isErrRex (gCombat.apply ⟨0⟩ (.activate ea.id 0))
  hasPermanentRex gDone ⟨0⟩ "Grizzly Bears" &&
    hasPermanentRex gZDone ⟨0⟩ "Tiny Hatchling REX" &&
    combatRejected

/-! ### 7. Dino DNA (12799, 12819) -/

#guard
  -- 12799 + 12819: Imprint an Artifact Creature with ETB gain-3-life and {X}{2} cost ->
  -- {6} creates a 6/6 green Dinosaur creature token with trample that LOSES Artifact card type (12819)
  -- and triggers the copied ETB ability (12799)!
  let g0 := readyBfRex (addPermanent (addToGraveyard rexMain testArtCreatureEtbRex ⟨0⟩) dinoDna ⟨0⟩ ⟨0⟩)
  let g0 := g0.addMana ⟨0⟩ .colorless 7
  let dna := namedPermanent g0 "Dino DNA"
  let golemGy := namedGraveyardCard g0 ⟨0⟩ "Clockwork Golem REX"
  -- Activate Imprint ({1}, {T}) targeting card in graveyard
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate dna.id 0)) ⟨0⟩ (.target (.card golemGy.id))) ⟨0⟩ .pay) 30
  let exiledGolem := (g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Clockwork Golem REX")).get!
  -- Activate {6}: create 6/6 green Dinosaur trample copy token
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate dna.id 1)) ⟨0⟩ (.target (.card exiledGolem.id))) ⟨0⟩ .pay) 40
  let tok := namedPermanent g2 "Clockwork Golem REX"
  tok.printed.isToken &&
    g2.isCreature tok && !g2.isArtifact tok &&
    g2.hasSubtype tok .dinosaur &&
    g2.colors tok == ColorSet.singleton .green &&
    g2.power tok == 6 && g2.toughness tok == 6 &&
    g2.hasSimpleKeyword tok .trample &&
    (g2.player ⟨0⟩).life == 23

#guard
  -- CR 205.1b artifact creature copy exception:
  -- Copying an Enchantment Creature with "except it's an artifact creature" preserves Enchantment,
  -- whereas explicit "and it loses all other card types" removes Enchantment (matching Dino DNA's
  -- Dinosaur creature wording removing Artifact above).
  let g0 := addPermanent rexMain testEnchCreatureRex ⟨0⟩ ⟨0⟩
  let nymph := namedPermanent g0 "Sylvan Nymph REX"
  -- Case A: "except it's an artifact creature" -> Artifact Enchantment Creature!
  let gA0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) testCopyAsArtifactCreatureRex ⟨0⟩) ⟨0⟩ 1
  let spA := handCardNamed gA0 ⟨0⟩ "Artisan Copy REX"
  let gADone := Idle.settle (mustApply (mustApply (mustApply gA0 ⟨0⟩ (.cast spA.id)) ⟨0⟩ (.target (.permanent nymph.id))) ⟨0⟩ .pay) 30
  let tokA? := (gADone.permanentsOf ⟨0⟩).find? (fun o => o.printed.isToken && gADone.name o == "Sylvan Nymph REX")
  let keepEnchOk :=
    match tokA? with
    | some t => gADone.isArtifact t && gADone.isEnchantment t && gADone.isCreature t
    | none => false
  -- Case B: "except it's an artifact creature and it loses all other card types" -> Artifact Creature only!
  let gB0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) testCopyAsArtifactCreatureLosesTypesRex ⟨0⟩) ⟨0⟩ 1
  let spB := handCardNamed gB0 ⟨0⟩ "Pure Construct Copy REX"
  let gBDone := Idle.settle (mustApply (mustApply (mustApply gB0 ⟨0⟩ (.cast spB.id)) ⟨0⟩ (.target (.permanent nymph.id))) ⟨0⟩ .pay) 30
  let tokB? := (gBDone.permanentsOf ⟨0⟩).find? (fun o => o.printed.isToken && gBDone.name o == "Sylvan Nymph REX")
  let stripEnchOk :=
    match tokB? with
    | some t => gBDone.isArtifact t && !gBDone.isEnchantment t && gBDone.isCreature t
    | none => false
  keepEnchOk && stripEnchOk

/-! ### 8. Welcome to . . . // Jurassic Park (12806) -/

#guard
  -- Chapter I turns opponent's noncreature artifact into 0/4 Wall artifact creature with defender;
  -- Chapter II creates 3/3 green Dinosaur token with trample + haste until EOT;
  -- Chapter III destroys all Walls and transforms into Jurassic Park (mana per Dinosaur + Dinosaur escape)!
  let g0 := addPermanent (addPermanent rexMain testNoncreatureArtifactRex ⟨1⟩ ⟨1⟩) plains ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) welcomeTo ⟨0⟩) ⟨0⟩ 2
  let wt := handCardNamed g0 ⟨0⟩ "Welcome to . . ."
  let fence := namedPermanent g0 "Park Fence REX"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wt.id)) ⟨0⟩ .pay)
  -- Chapter I targets opponent's noncreature artifact
  let gCh1 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent fence.id))) 30
  let wallFence := namedPermanent gCh1 "Park Fence REX"
  let ch1Ok :=
    gCh1.isCreature wallFence && gCh1.isArtifact wallFence &&
      gCh1.hasSubtype wallFence .wall &&
      gCh1.power wallFence == 0 && gCh1.toughness wallFence == 4 &&
      gCh1.hasSimpleKeyword wallFence .defender
  -- Chapter II creates 3/3 green Dinosaur token with trample and haste
  let gCh2 := Idle.addSagaLore gCh1 "Welcome to . . ."
  let dinoTok? := (gCh2.permanentsOf ⟨0⟩).find? (fun o => o.printed.isToken && gCh2.hasSubtype o .dinosaur)
  let ch2Ok :=
    match dinoTok? with
    | some dt =>
      gCh2.power dt == 3 && gCh2.toughness dt == 3 &&
        gCh2.hasSimpleKeyword dt .trample && gCh2.hasSimpleKeyword dt .haste
    | none => false
  -- Chapter III destroys all Walls (Park Fence REX) and returns transformed as Jurassic Park!
  let gCh3 := Idle.addSagaLore gCh2 "Welcome to . . ."
  let ch3Ok := !onBattlefield gCh3 "Park Fence REX" && hasPermanentRex gCh3 ⟨0⟩ "Jurassic Park"
  -- Jurassic Park adds {G} for each Dinosaur (1 Dinosaur -> adds 1 {G}) and grants Dinosaur escape!
  let jp := namedPermanent gCh3 "Jurassic Park"
  let gMana := mustApply gCh3 ⟨0⟩ (.tapForMana jp.id (.colored .green))
  let manaOk := (gMana.player ⟨0⟩).manaPool.green == 1
  -- Dinosaur Escape from graveyard: pay {2}{G} + exile 3 other cards from graveyard!
  let gEsc :=
    withGreenMana
      (addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard (gCh3.addMana ⟨0⟩ .colorless 2) testDinoPlainRex ⟨0⟩) forest ⟨0⟩) plains ⟨0⟩) mountain ⟨0⟩)
      ⟨0⟩ 1
  let gyDino := namedGraveyardCard gEsc ⟨0⟩ "Plain Dino REX"
  let esc1 := mustApply gEsc ⟨0⟩ (.cast gyDino.id)
  let esc2 :=
    match esc1.pending with
    | .chooseAlternativeCast ⟨0⟩ _ => mustApply esc1 ⟨0⟩ (.announceAlternativeCast true)
    | _ => esc1
  let gyOthers := (esc2.player ⟨0⟩).graveyard.filter (· != gyDino.id)
  let esc3 :=
    match esc2.pending with
    | .resolutionChoice ⟨0⟩ (.payProposalCost ..) => mustApply esc2 ⟨0⟩ (.choosePermanents (gyOthers.extract 0 3))
    | _ => esc2
  let gEscDone := Idle.settle (mustApply esc3 ⟨0⟩ .pay) 30
  let escOk := hasPermanentRex gEscDone ⟨0⟩ "Plain Dino REX"
  ch1Ok && ch2Ok && ch3Ok && manaOk && escOk

#guard
  -- 12806: If Welcome to . . . leaves the battlefield BEFORE Chapter I resolves,
  -- the target noncreature artifact does NOT become a Wall at all!
  let g0 := addPermanent rexMain testNoncreatureArtifactRex ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) welcomeTo ⟨0⟩) ⟨0⟩ 2
  let wt := handCardNamed g0 ⟨0⟩ "Welcome to . . ."
  let fence := namedPermanent g0 "Park Fence REX"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wt.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent fence.id))
  -- Remove Welcome to . . . before Chapter I resolves!
  let sagaPerm := namedPermanent g2 "Welcome to . . ."
  let g3 := (g2.move sagaPerm.id (.exile) none).1
  let gDone := Idle.settle g3 30
  let fenceAfter := namedPermanent gDone "Park Fence REX"
  !gDone.isCreature fenceAfter && !gDone.hasSubtype fenceAfter .wall

/-! ### 9. Indoraptor, the Perfect Hybrid (12808, 12813) -/

#guard
  -- 12813 + 12808: Bloodthirst X counts damage dealt to opponent by opponent's own source (12813);
  -- Lethal damage kills Indoraptor, yet Enrage resolves with LKI power (12808):
  -- opponent with only a token cannot sacrifice a nontoken creature and takes LKI power damage!
  let g0 := addPermanent rexMain grizzlyBears ⟨1⟩ ⟨1⟩
  -- Opponent deals 2 damage to themselves (non-you source!) -> Bloodthirst X == 2!
  let oppBear := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.dealDamageToPlayer ⟨1⟩ 2 (source := some oppBear)
  let g0 := withRedMana (withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) indoraptorThePerfectHybrid ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let indo := handCardNamed g0 ⟨0⟩ "Indoraptor, the Perfect Hybrid"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast indo.id)) ⟨0⟩ .pay) 30
  let indoPerm := namedPermanent g1 "Indoraptor, the Perfect Hybrid"
  let btOk :=
    indoPerm.status.counterCount .plusOnePlusOne == 2 &&
      g1.power indoPerm == 5 && g1.toughness indoPerm == 3
  -- Remove opponent's nontoken Bear, give opponent only a creature token, then deal 5 lethal damage to Indoraptor!
  let g2 := (g1.move oppBear.id (.exile) none).1
  let g2 := (g2.createToken ⟨1⟩ (creature "Token Bear" ManaCost.empty #[] 1 1 (isToken := true))).1
  let g2 := withRedMana (addToHand g2 testFiveDamageInstantRex ⟨0⟩) ⟨0⟩ 1
  let blast := handCardNamed g2 ⟨0⟩ "Lava Blast REX"
  let lifeBefore := (g2.player ⟨1⟩).life
  let gDone := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast blast.id)) ⟨0⟩ (.target (.permanent indoPerm.id))) ⟨0⟩ .pay) 40
  -- Indoraptor died from 5 damage, Enrage used LKI power 5 -> opponent took 5 damage (token could not be sacrificed)!
  btOk && !onBattlefield gDone "Indoraptor, the Perfect Hybrid" &&
    (gDone.player ⟨1⟩).life == lifeBefore - 5

/-! ### 10. Compy Swarm (12803, 12820, 12821) -/

#guard
  -- 12821 + 12820: Creature dies -> end step creates tapped token copy without +1/+1 counters (12821);
  -- on next turn when a creature dies, the token copy ALSO triggers (12820)!
  let g0 := addPermanent (addPermanent rexMain compySwarm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let cs := namedPermanent g0 "Compy Swarm"
  let g0 := g0.addCounters cs .plusOnePlusOne 2
  let g0 := g0.destroyPermanent (namedPermanent g0 "Grizzly Bears")
  let g1 := Idle.settle (skipTo g0 .end 40) 40
  let compies := (g1.permanentsOf ⟨0⟩).filter (fun o => g1.name o == "Compy Swarm")
  let tok? := compies.find? (·.printed.isToken)
  let firstCopyOk :=
    compies.size == 2 &&
      tok?.any (fun t => t.status.tapped && totalCountersRex t.status == 0)
  -- Remove original Compy Swarm so ONLY the token copy remains, advance to next own turn, kill a creature -> token creates a copy (12820)!
  let g2 := (g1.move cs.id .exile none).1
  let gNext := advanceToPlayerMainRex g2 ⟨0⟩
  let gNext := addPermanent gNext grizzlyBears ⟨1⟩ ⟨1⟩
  let gNext := gNext.destroyPermanent (namedPermanent gNext "Grizzly Bears")
  let gNextEnd := Idle.settle (skipTo gNext .end 40) 40
  let tokenClonedOk := countPermanentsRex gNextEnd ⟨0⟩ "Compy Swarm" == 2
  firstCopyOk && tokenClonedOk

#guard
  -- 12803: If Compy Swarm leaves the battlefield before its end-step trigger resolves,
  -- the token copy is still created using LKI!
  let g0 := addPermanent (addPermanent rexMain compySwarm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let cs := namedPermanent g0 "Compy Swarm"
  let g0 := g0.destroyPermanent (namedPermanent g0 "Grizzly Bears")
  let g1 := skipTo g0 .end 40
  -- Compy Swarm's end-step trigger is on the stack; exile Compy Swarm before it resolves!
  let g2 := (g1.move cs.id .exile none).1
  let gDone := Idle.settle g2 40
  countPermanentsRex gDone ⟨0⟩ "Compy Swarm" == 1 &&
    ((gDone.permanentsOf ⟨0⟩).any (fun o => gDone.name o == "Compy Swarm" && o.printed.isToken))

/-! ### 11. Cresting Mosasaurus (12800) -/

#guard
  -- 12800: Cast via Emerge -> bounces non-Dinosaur creatures while keeping Dinosaurs!
  -- Direct non-cast battlefield entry does NOT trigger!
  let g0 := addPermanent (addPermanent (addPermanent rexMain grizzlyBears ⟨1⟩ ⟨1⟩) testDinoPlainRex ⟨1⟩ ⟨1⟩) testVanillaFourFourRex ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) crestingMosasaurus ⟨0⟩) ⟨0⟩ 1
  let mosa := handCardNamed g0 ⟨0⟩ "Cresting Mosasaurus"
  let beast := namedPermanent g0 "Heavy Beast REX"
  -- Cast via Emerge {6}{U} sacrificing MV 4 Heavy Beast -> costs {2}{U}!
  let g1 := mustApply g0 ⟨0⟩ (.cast mosa.id)
  let g2 :=
    match g1.pending with
    | .chooseAlternativeCast ⟨0⟩ _ => mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
    | _ => g1
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[beast.id])
  let gDone := Idle.settle (mustApply g3 ⟨0⟩ .pay) 40
  let castBounceOk :=
    hasPermanentRex gDone ⟨0⟩ "Cresting Mosasaurus" &&
      !onBattlefield gDone "Grizzly Bears" &&
      hasPermanentRex gDone ⟨1⟩ "Plain Dino REX"
  -- Direct non-cast entry does NOT trigger (12800)!
  let gDirect0 := addPermanent rexMain grizzlyBears ⟨1⟩ ⟨1⟩
  let gDirect1 := Idle.settle (Mtg.Engine.FraRulingTests.enterPermanent gDirect0 crestingMosasaurus ⟨0⟩) 30
  castBounceOk && hasPermanentRex gDirect1 ⟨1⟩ "Grizzly Bears"

/-! ### 12. Permission Denied (12805, 12809, 12814) -/

#guard
  -- 12814: 3-player game -> Permission Denied locks BOTH opponents out of noncreature spells!
  let g0 := withWhiteMana (withBlueMana (addToHand rexThreePlayerMain permissionDenied ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let g0 := withRedMana (addToHand (addToHand g0 shock ⟨1⟩) shock ⟨1⟩) ⟨1⟩ 2
  let g0 := withRedMana (addToHand g0 shock ⟨2⟩) ⟨2⟩ 1
  -- P1 casts Shock; P0 responds with Permission Denied!
  let gP1 := passToPlayerRex g0 ⟨1⟩
  let sh1 := handCardNamed gP1 ⟨1⟩ "Shock"
  let gStack := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast sh1.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let shStackId := (gStack.stack.back!).objectId
  let gP0 := passToPlayerRex gStack ⟨0⟩
  let pd := handCardNamed gP0 ⟨0⟩ "Permission Denied"
  let gDone := Idle.settle (mustApply (mustApply (mustApply gP0 ⟨0⟩ (.cast pd.id)) ⟨0⟩ (.target (.card shStackId))) ⟨0⟩ .pay) 40
  -- P1's Shock was countered (P0 still at 20 life); BOTH P1 and P2 cannot cast noncreature spells!
  let gP1After := passToPlayerRex gDone ⟨1⟩
  let sh1b := handCardNamed gP1After ⟨1⟩ "Shock"
  let p1Locked := isErrRex (gP1After.apply ⟨1⟩ (.cast sh1b.id))
  let gP2After := passToPlayerRex gDone ⟨2⟩
  let sh2 := handCardNamed gP2After ⟨2⟩ "Shock"
  let p2Locked := isErrRex (gP2After.apply ⟨2⟩ (.cast sh2.id))
  (gDone.player ⟨0⟩).life == 20 && p1Locked && p2Locked

#guard
  -- 12805: Targeting an uncounterable noncreature spell still resolves and locks opponents!
  let g0 := withWhiteMana (withBlueMana (addToHand rexMain permissionDenied ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let g0 := withRedMana (withBlueMana (addToHand (addToHand (g0.addMana ⟨1⟩ .colorless 1) testUncounterableSpellRex ⟨1⟩) shock ⟨1⟩) ⟨1⟩ 1) ⟨1⟩ 1
  let gP1 := passToPlayerRex g0 ⟨1⟩
  let uncnt := handCardNamed gP1 ⟨1⟩ "Steady Insight REX"
  let gStack := mustApply (mustApply gP1 ⟨1⟩ (.cast uncnt.id)) ⟨1⟩ .pay
  let uncntStackId := (gStack.stack.back!).objectId
  let gP0 := passToPlayerRex gStack ⟨0⟩
  let pd := handCardNamed gP0 ⟨0⟩ "Permission Denied"
  let gDone := Idle.settle (mustApply (mustApply (mustApply gP0 ⟨0⟩ (.cast pd.id)) ⟨0⟩ (.target (.card uncntStackId))) ⟨0⟩ .pay) 40
  let gP1After := passToPlayerRex gDone ⟨1⟩
  let sh := handCardNamed gP1After ⟨1⟩ "Shock"
  -- Uncounterable spell resolved (P1 drew a card), yet P1 is STILL locked out of casting Shock!
  (gDone.player ⟨1⟩).hand.size == 2 && isErrRex (gP1After.apply ⟨1⟩ (.cast sh.id))

#guard
  -- 12809: If the targeted spell becomes an illegal target (bounced off stack) before Permission Denied
  -- resolves, Permission Denied fizzles and opponent CAN still cast noncreature spells!
  let g0 := withWhiteMana (withBlueMana (addToHand rexMain permissionDenied ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let g0 := withBlueMana (withRedMana (addToHand (addToHand (addToHand g0 shock ⟨1⟩) shock ⟨1⟩) testBounceSpellRex ⟨1⟩) ⟨1⟩ 2) ⟨1⟩ 1
  let gP1 := passToPlayerRex g0 ⟨1⟩
  let sh1 := handCardNamed gP1 ⟨1⟩ "Shock"
  let gStack := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast sh1.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let shStackId := (gStack.stack.back!).objectId
  let gP0 := passToPlayerRex gStack ⟨0⟩
  let pd := handCardNamed gP0 ⟨0⟩ "Permission Denied"
  let gPdStack := mustApply (mustApply (mustApply gP0 ⟨0⟩ (.cast pd.id)) ⟨0⟩ (.target (.card shStackId))) ⟨0⟩ .pay
  -- P1 bounces their own Shock back to hand so Permission Denied fizzles!
  let gP1Resp := passToPlayerRex gPdStack ⟨1⟩
  let bounce := handCardNamed gP1Resp ⟨1⟩ "Unsummon Spell REX"
  let gDone := Idle.settle (mustApply (mustApply (mustApply gP1Resp ⟨1⟩ (.cast bounce.id)) ⟨1⟩ (.target (.card shStackId))) ⟨1⟩ .pay) 40
  -- P1 is NOT locked and CAN cast Shock now!
  let gP1After := passToPlayerRex gDone ⟨1⟩
  let shAfter := handCardNamed gP1After ⟨1⟩ "Shock"
  let gShockDone := Idle.settle (mustApply (mustApply (mustApply gP1After ⟨1⟩ (.cast shAfter.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 30
  (gShockDone.player ⟨0⟩).life == 18

/-! ### 13. Hunting Velociraptor (12816, 12822) -/

#guard
  -- 12822 + 12816:
  -- After an Elf deals combat damage and is destroyed, a Dinosaur Elf spell CAN still be prowled
  -- for {2}{R} via its Elf creature type (12816) even after the Elf left the battlefield (12822)!
  let g0 := readyBfRex (addPermanent (addPermanent rexMain huntingVelociraptor ⟨0⟩ ⟨0⟩) testElfVanillaRex ⟨0⟩ ⟨0⟩)
  let gAtk := Mtg.Engine.FraRulingTests.attackWith g0 #["Scout Elf REX"]
  let gPost := Idle.settle (skipTo gAtk .postcombatMain 40) 30
  -- Destroy the Elf; Prowl for Elf still works (12822 + 12816)!
  let gPost := gPost.destroyPermanent (namedPermanent gPost "Scout Elf REX")
  let gPost := withRedMana (addToHand (gPost.addMana ⟨0⟩ .colorless 2) testDinoElfRex ⟨0⟩) ⟨0⟩ 1
  let dElf := handCardNamed gPost ⟨0⟩ "Sylvan Dino REX"
  let g1 := mustApply gPost ⟨0⟩ (.cast dElf.id)
  let g2 :=
    match g1.pending with
    | .chooseAlternativeCast ⟨0⟩ _ => mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
    | _ => g1
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ .pay) 30
  hasPermanentRex gDone ⟨0⟩ "Sylvan Dino REX"

/-! ### 14. Remaining REX cards: Grim Giganotosaurus, Life Finds a Way, Savage Order, Spitting Dilophosaurus -/

#guard
  -- Grim Giganotosaurus: monstrosity {10}{B}{G} costs {1} less for each opponent creature with power 4+
  -- (2 opponents' 4/4s -> costs {8}{B}{G}); becoming monstrous adds 10 +1/+1 counters & destroys all other artifacts & creatures!
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent rexMain grimGiganotosaurus ⟨0⟩ ⟨0⟩)
          testVanillaFourFourRex ⟨1⟩ ⟨1⟩)
        testVanillaFourFourRex ⟨1⟩ ⟨1⟩)
      testNoncreatureArtifactRex ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (withBlackMana (g0.addMana ⟨0⟩ .colorless 8) ⟨0⟩ 1) ⟨0⟩ 1
  let gg := namedPermanent g0 "Grim Giganotosaurus"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate gg.id 0)) ⟨0⟩ .pay) 40
  let ggAfter := namedPermanent gDone "Grim Giganotosaurus"
  ggAfter.status.counterCount .plusOnePlusOne == 10 &&
    !onBattlefield gDone "Heavy Beast REX" &&
    !onBattlefield gDone "Park Fence REX"

#guard
  -- Life Finds a Way: nontoken power 4+ creature entering triggers populate; power 2 creature does not!
  let g0 := addPermanent rexMain lifeFindsAWay ⟨0⟩ ⟨0⟩
  let g0 := (g0.createToken ⟨0⟩ (creature "Dino Token" ManaCost.empty #[.dinosaur] 3 3 (isToken := true))).1
  let gSmall := Idle.settle (Mtg.Engine.FraRulingTests.enterPermanent g0 grizzlyBears ⟨0⟩) 30
  let noPopOnSmall := countPermanentsRex gSmall ⟨0⟩ "Dino Token" == 1
  let gBig := Idle.settle (Mtg.Engine.FraRulingTests.enterPermanent g0 testVanillaFourFourRex ⟨0⟩) 30
  noPopOnSmall && countPermanentsRex gBig ⟨0⟩ "Dino Token" == 2

#guard
  -- Savage Order: sacrifice power 4+ creature -> search library for Dinosaur onto battlefield with indestructible!
  let g0 := clearLibRex (addPermanent rexMain testVanillaFourFourRex ⟨0⟩ ⟨0⟩) ⟨0⟩
  let g0 := withGreenMana (addToHand (addToLibraryTop (g0.addMana ⟨0⟩ .colorless 2) testDinoPlainRex ⟨0⟩) savageOrder ⟨0⟩) ⟨0⟩ 2
  let so := handCardNamed g0 ⟨0⟩ "Savage Order"
  let beast := namedPermanent g0 "Heavy Beast REX"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast so.id)) ⟨0⟩ .pay) ⟨0⟩ (.sacrifice beast.id))
  let gDone :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      let did := (spec.candidates.find? fun id => (g1.findObject? id).any (fun o => g1.name o == "Plain Dino REX")).get!
      Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[did])) 30
    | _ => Idle.settle g1 30
  let dino := namedPermanent gDone "Plain Dino REX"
  !onBattlefield gDone "Heavy Beast REX" && gDone.hasSimpleKeyword dino .indestructible

#guard
  -- Spitting Dilophosaurus: ETB puts -1/-1 counter on opponent's creature; that creature can't block!
  let g0 := addPermanent rexMain testVanillaFourFourRex ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) spittingDilophosaurus ⟨0⟩) ⟨0⟩ 1
  let dilo := handCardNamed g0 ⟨0⟩ "Spitting Dilophosaurus"
  let oppBeast := namedPermanent g0 "Heavy Beast REX"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast dilo.id)) ⟨0⟩ .pay)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent oppBeast.id))) 30
  let oppAfter := namedPermanent g2 "Heavy Beast REX"
  oppAfter.status.counterCount .minusOneMinusOne == 1 && !g2.canBlock oppAfter (namedPermanent g2 "Spitting Dilophosaurus")

end Mtg.Engine.RexRulingTests.Part2
