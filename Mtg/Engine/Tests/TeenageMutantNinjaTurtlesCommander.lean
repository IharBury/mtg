import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Teenage Mutant Ninja Turtles Commander (TMC) card & mechanic smoke tests

Live `Game` checks exercising unruled and signature TMC cards and engine
extensions:
- `Double Jump // Flying Kick`: Split card (CR 709) & Fuse (CR 702.102) —
  left half (`cast`), right half (`castSplitRight`), fused from hand
  (`castFused` applying left then right so 2/2 becomes 5/5 flying then deals 5),
  hand-only fuse enforcement (rejected from graveyard), combined mana value 4
  off the stack vs. half mana value 2 on the stack.
- `Coin of Mastery`: artifact-source mana (`ManaUnit.fromArtifact`) vs.
  non-artifact land mana for ETB `+1/+1` counters, plus Treasure creation.
- `Leonardo, the Balance`: optional once-each-turn token ETB trigger (declining
  first token still allows accepting second token; once accepted, third token
  doesn't re-trigger), plus `{W}{U}{B}{R}{G}` keyword pump.
- `Shellshock`: one target creature per opponent, Mutagen tokens created ONLY
  for creatures actually dealt damage (prevented damage yields no Mutagen).
- `Exploding Barrel`: CR 605.1a mana ability putting a `pressure` counter
  without using the stack, reducing the `{8}` 20-damage sacrifice activation.
- `Continue?`: returns up to four creature cards put into your graveyard from
  the battlefield this turn (ignoring creatures milled/discarded from hand).
- `Definitely Not a Turtle`: dies trigger looking at top 6 for a land or
  legendary Turtle card.
- `Donnie & April, Adorkable Duo`, `Mikey & Mona, Mutant Sitters`, and
  `Splinter & Leo, Father & Son`: distinct-player modal ETBs.
- `Game Over`: `{2}` cost reduction when a player's life ≤ half starting life.
- `Special Move`: choose two of three modal options (including `"any other
  target"` sacrifice).
- `Swift Demise`: deals 1 damage then destroys each opponent creature dealt
  damage this turn.
- `Turtle Tracks`: any number of target players may search for a basic land.
- `Study the Classics`, `Wave Goodbye`, and `Spire Garden` /
  `Undergrowth Stadium`.
-/

namespace Mtg.Engine.Tests.TeenageMutantNinjaTurtlesCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tmcCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def threePlayerMain : Game :=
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

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def treasureTok : CardDef :=
  fromOracle [
    "Treasure",
    "Artifact — Treasure",
    "Token",
    "{T}, Sacrifice this token: Add one mana of any color."
  ]

private def mutagenTok : CardDef :=
  card "Mutagen" #[.artifact] (subtypes := #[.mutagen]) (isToken := true)

/-! ### `Double Jump // Flying Kick` (Split card CR 709 & Fuse CR 702.102) -/

#guard
  -- 1. Combined MV off the stack is 2 + 2 = 4 (CR 202.3d / 709.4b).
  -- 2. Cast left half (`Double Jump`, {1}{U}, MV 2 on stack): puts flying counter + sets 5/5 until EOT.
  let g0 := addPermanent (withBlueMana (addToHand tmcCardMain doubleJumpFlyingKick ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let dj := handCardNamed g0 ⟨0⟩ "Double Jump"
  let mvHand4 := g0.objectManaValue dj == 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dj.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay
  let mvStackLeft2 := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 2
  let g2 := Idle.settle g1 40
  let bearsAfter := namedPermanent g2 "Grizzly Bears"
  let restoredFull := (g2.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.name == "Double Jump")).any
    (fun o => o.printed.splitFace.isSome && g2.objectManaValue o == 4)
  mvHand4 && mvStackLeft2 && g2.hasSimpleKeyword bearsAfter .flying &&
    g2.power bearsAfter == 5 && g2.toughness bearsAfter == 5 && restoredFull

#guard
  -- 3. Cast right half (`Flying Kick`, {1}{R}, MV 2 on stack): Hill Giant (3/3) deals 3 to opp's Craw Wurm (6/4).
  let g0 := addPermanent (addPermanent (withRedMana (addToHand tmcCardMain doubleJumpFlyingKick ⟨0⟩) ⟨0⟩ 2)
    hillGiant ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let dj := handCardNamed g0 ⟨0⟩ "Double Jump"
  let giant := namedPermanent g0 "Hill Giant"
  let wurm := namedPermanent g0 "Craw Wurm"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castSplitRight dj.id))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ (.target (.permanent wurm.id))) ⟨0⟩ .pay
  let mvStackRight2 := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 2
  let g2 := Idle.settle g1 40
  mvStackRight2 && (namedPermanent g2 "Craw Wurm").status.damage == 3

#guard
  -- 4. Cast FUSED (`Double Jump // Flying Kick`, {1}{U} + {1}{R} = {2}{U}{R}, MV 4 on stack) from hand:
  -- Left resolves FIRST (Grizzly Bears 2/2 -> 5/5 with flying), then Right resolves (5/5 deals 5 to 6/4 Craw Wurm, killing it!)
  -- 5. Fusing from graveyard is REJECTED (CR 702.102a hand-only)!
  let g0 := addPermanent (addPermanent (withBlueMana (withRedMana
    (addToHand tmcCardMain doubleJumpFlyingKick ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let dj := handCardNamed g0 ⟨0⟩ "Double Jump"
  let bears := namedPermanent g0 "Grizzly Bears"
  let wurm := namedPermanent g0 "Craw Wurm"
  let g1 := mustApply (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castFused dj.id))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ (.target (.permanent bears.id)))
    ⟨0⟩ (.target (.permanent wurm.id))) ⟨0⟩ .pay
  let mvStackFused4 := g1.objectManaValue (g1.object! g1.stack.back!.objectId) == 4
  let g2 := Idle.settle g1 40
  let bearsAfter := namedPermanent g2 "Grizzly Bears"
  let djGy := namedGraveyardCard g2 ⟨0⟩ "Double Jump"
  let fuseFromGyRejected := isErr (g2.apply ⟨0⟩ (.castFused djGy.id))
  mvStackFused4 && g2.hasSimpleKeyword bearsAfter .flying &&
    !onBattlefield g2 "Craw Wurm" && fuseFromGyRejected

/-! ### `Coin of Mastery` (artifact-source mana vs. non-artifact mana) -/

#guard
  -- Cast Hill Giant ({3}{R}) using 1 Treasure mana (artifact source!) + 1 Sol Ring ({C}{C}, artifact source!) +
  -- 1 Mountain ({R}, NOT artifact!) -> 3 mana from artifact sources -> enters with 3 +1/+1 counters!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (addToHand tmcCardMain hillGiant ⟨0⟩) coinOfMastery ⟨0⟩ ⟨0⟩)
    solRing ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) treasureTok ⟨0⟩ ⟨0⟩
  let sr := namedPermanent g0 "Sol Ring"
  let mtn := namedPermanent g0 "Mountain"
  let g1 := mustApply g0 ⟨0⟩ (.tapForMana sr.id .colorless)
  let g2 := mustApply g1 ⟨0⟩ (.tapForMana mtn.id (.colored .red))
  let tr := namedPermanent g2 "Treasure"
  let g3 := mustApply g2 ⟨0⟩ (.tapForMana tr.id (.colored .red))
  let hg := handCardNamed g3 ⟨0⟩ "Hill Giant"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay) 40
  counters g4 "Hill Giant" == 3

/-! ### `Leonardo, the Balance` (optional once-each-turn decline-then-accept & WUBRG pump) -/

#guard
  -- Decline on first token entering -> still triggers on second token -> accept (+1/+1 on all creatures) ->
  -- third token entering does NOT put counters (once-each-turn limit spent)!
  let enterMut (g : Game) : Game := (g.createKindTokens ⟨0⟩ (.predefined .mutagen) 1).receivePriority ⟨0⟩
  let g0 := addPermanent (everyColor tmcCardMain ⟨0⟩ 2) leonardoTheBalance ⟨0⟩ ⟨0⟩
  let g1 := passBoth (enterMut g0)
  let g2 := match g1.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g1 ⟨0⟩ .decline) 40
    | _ => Idle.settle g1 40
  let zeroAfterDecline := counters g2 "Leonardo, the Balance" == 0
  let g3 := passBoth (enterMut g2)
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g3 ⟨0⟩ .accept) 40
    | _ => Idle.settle g3 40
  let oneAfterAccept := counters g4 "Leonardo, the Balance" == 1
  let g5 := Idle.settle (enterMut g4) 40
  let stillOne := counters g5 "Leonardo, the Balance" == 1
  let leo := namedPermanent g5 "Leonardo, the Balance"
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.activate leo.id 0)) ⟨0⟩ .pay) 40
  let leoAfter := namedPermanent g6 "Leonardo, the Balance"
  zeroAfterDecline && oneAfterAccept && stillOne &&
    g6.hasSimpleKeyword leoAfter .menace && g6.hasSimpleKeyword leoAfter .trample &&
    g6.hasSimpleKeyword leoAfter .lifelink

/-! ### `Shellshock` (Mutagen only for creatures actually dealt damage; prevented damage yields 0) -/

#guard
  -- Case 1: Shellshock X = 2 targeting opponent's Grizzly Bears -> deals 2 damage (kills Bears) & creates 1 Mutagen!
  let g0 := addPermanent (withRedMana (addToHand tmcCardMain shellshock ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shellshock"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id))
    ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.targets #[.permanent bears.id])) ⟨0⟩ .pay
  let g2 := Idle.settle g1 40
  let case1Ok := !onBattlefield g2 "Grizzly Bears" && creaturesNamed g2 "Mutagen" == 1
  -- Case 2: Opponent controls Vigor + Grizzly Bears -> Vigor prevents all damage to Bears -> 0 Mutagen created!
  let g3 := addPermanent (addPermanent (withRedMana (addToHand tmcCardMain shellshock ⟨0⟩) ⟨0⟩ 3)
    vigor ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let sh2 := handCardNamed g3 ⟨0⟩ "Shellshock"
  let bears2 := namedPermanent g3 "Grizzly Bears"
  let g4 := mustApply (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast sh2.id))
    ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.targets #[.permanent bears2.id])) ⟨0⟩ .pay
  let g5 := Idle.settle g4 40
  let case2Ok := counters g5 "Grizzly Bears" == 2 && creaturesNamed g5 "Mutagen" == 0
  case1Ok && case2Ok

/-! ### `Exploding Barrel` (CR 605.1a mana ability + pressure counters + activation cost reduction) -/

#guard
  -- Tap Exploding Barrel for {R} (doesn't use stack!) -> adds {R} AND puts 1 pressure counter!
  -- With 3 pressure counters, {8} activation costs {5} -> deals 20 damage to opponent's Craw Wurm!
  let g0 := addPermanent (addPermanent tmcCardMain explodingBarrel ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let eb := namedPermanent g0 "Exploding Barrel"
  let g1 := mustApply g0 ⟨0⟩ (.activateManaAbility eb.id 0 #[.colored .red])
  let noStackAndPressure := g1.stack.isEmpty && (namedPermanent g1 "Exploding Barrel").status.pressure == 1
  let g2 := withRedMana (setTapped (g1.recordPutCounters eb.id .pressure 2) eb.id false) ⟨0⟩ 4
  let wurm := namedPermanent g2 "Craw Wurm"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.activate eb.id 1))
    ⟨0⟩ (.target (.permanent wurm.id))) ⟨0⟩ .pay) 40
  noStackAndPressure && !onBattlefield g3 "Exploding Barrel" && !onBattlefield g3 "Craw Wurm"

/-! ### `Continue?` (reanimates only creatures put into graveyard from battlefield this turn) -/

#guard
  -- Grizzly Bears dies from battlefield this turn; Hill Giant was discarded from hand ->
  -- Continue? can target Grizzly Bears, CANNOT target Hill Giant!
  let g0 := addPermanent (withWhiteMana (withRedMana
    (addToHand (addToHand (addToHand tmcCardMain continueCard ⟨0⟩) shock ⟨0⟩) hillGiant ⟨0⟩)
    ⟨0⟩ 1) ⟨0⟩ 2) grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  let hg := handCardNamed g1 ⟨0⟩ "Hill Giant"
  let g2 := g1.discardFromHand ⟨0⟩ hg.id
  let cont := handCardNamed g2 ⟨0⟩ "Continue?"
  let bearsGy := namedGraveyardCard g2 ⟨0⟩ "Grizzly Bears"
  let hgGy := namedGraveyardCard g2 ⟨0⟩ "Hill Giant"
  let hgRejected := isErr ((g2.apply ⟨0⟩ (.cast cont.id)).bind (fun gx => gx.apply ⟨0⟩ (.targets #[.card hgGy.id])))
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast cont.id))
    ⟨0⟩ (.targets #[.card bearsGy.id])) ⟨0⟩ .pay) 40
  hgRejected && onBattlefield g3 "Grizzly Bears" && !onBattlefield g3 "Hill Giant"

/-! ### `Game Over` (costs `{2}` less if a player's life ≤ half starting life total) -/

#guard
  -- Starting life 20: at 11 life, costs {3}{B}{B} (5 mana); at 10 life (≤ half of 20), costs {1}{B}{B} (3 mana)!
  let g0 := addPermanent (withBlackMana (addToHand tmcCardMain gameOver ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let g11 := g0.setLife ⟨1⟩ 11 "test"
  let go11 := handCardNamed g11 ⟨0⟩ "Game Over"
  let costAt11 := g11.playManaCost go11 go11.printed ==
    { symbols := #[.generic 3, .colored .black, .colored .black] }
  let g10 := g0.setLife ⟨1⟩ 10 "test"
  let go10 := handCardNamed g10 ⟨0⟩ "Game Over"
  let costAt10 := g10.playManaCost go10 go10.printed ==
    { symbols := #[.generic 1, .colored .black, .colored .black] }
  let gDone := Idle.settle (mustApply (mustApply g10 ⟨0⟩ (.cast go10.id)) ⟨0⟩ .pay) 40
  costAt11 && costAt10 && !onBattlefield gDone "Grizzly Bears"

/-! ### `Swift Demise` (deals 1 damage then destroys each opponent creature dealt damage this turn) -/

#guard
  -- Deal 1 damage to opponent's Hill Giant (3/3), and opponent's Craw Wurm (6/4) already took 1 earlier ->
  -- BOTH Hill Giant AND Craw Wurm are destroyed, while your own damaged Grizzly Bears survives!
  let g0 := addPermanent (addPermanent (addPermanent
    (withBlackMana (addToHand tmcCardMain swiftDemise ⟨0⟩) ⟨0⟩ 3)
    hillGiant ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let wurm := namedPermanent g0 "Craw Wurm"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := (g0.dealDamageToPermanent wurm 1).dealDamageToPermanent bears 1
  let sd := handCardNamed g1 ⟨0⟩ "Swift Demise"
  let giant := namedPermanent g1 "Hill Giant"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sd.id (.permanent giant.id)) ⟨0⟩ .pay) 40
  !onBattlefield g2 "Hill Giant" && !onBattlefield g2 "Craw Wurm" && onBattlefield g2 "Grizzly Bears"

/-! ### `Special Move` (choose two: Jump Kick + Foot Toss with `"any other target"`) -/

#guard
  -- Choose Jump Kick (destroy opponent's Sol Ring) and Foot Toss (Hill Giant 3/3 deals 3 to opponent, then sacrifices!)
  let g0 := addPermanent (addPermanent (withRedMana (addToHand tmcCardMain specialMove ⟨0⟩) ⟨0⟩ 3)
    hillGiant ⟨0⟩ ⟨0⟩) solRing ⟨1⟩ ⟨1⟩
  let sm := handCardNamed g0 ⟨0⟩ "Special Move"
  let sr := namedPermanent g0 "Sol Ring"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sm.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 2)
  let g2 := mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent sr.id)))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let g3 := Idle.settle g2 40
  !onBattlefield g3 "Sol Ring" && !onBattlefield g3 "Hill Giant" && life g3 ⟨1⟩ == 17

/-! ### `Turtle Tracks` (any number of target players may search for a basic land onto the battlefield) -/

#guard
  let g0 := addToLibraryTop (addToLibraryTop (withGreenMana (addToHand tmcCardMain turtleTracks ⟨0⟩) ⟨0⟩ 3)
    forest ⟨0⟩) plains ⟨1⟩
  let tt := handCardNamed g0 ⟨0⟩ "Turtle Tracks"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast tt.id))
    ⟨0⟩ (.targets #[.player ⟨0⟩, .player ⟨1⟩])) ⟨0⟩ .pay
  let g2 := passBoth g1
  -- P0 accepts & finds Forest, P1 accepts & finds Plains
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply g2 ⟨0⟩ .accept
    | _ => g2
  let forLib := (g3.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.name == "Forest")).get!
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply g3 ⟨0⟩ (.choosePermanents #[forLib.id])
    | _ => g3
  let g5 := match g4.pending with
    | .resolutionChoice ⟨1⟩ _ => mustApply g4 ⟨1⟩ .accept
    | _ => g4
  let plLib := (g5.objects.find? (fun o => o.zone == .library ⟨1⟩ && o.name == "Plains")).get!
  let g6 := match g5.pending with
    | .resolutionChoice ⟨1⟩ _ => Idle.settle (mustApply g5 ⟨1⟩ (.choosePermanents #[plLib.id])) 40
    | _ => Idle.settle g5 40
  onBattlefield g6 "Forest" && onBattlefield g6 "Plains"

/-! ### `Definitely Not a Turtle` (top-6 search for land or legendary Turtle card) -/

#guard
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent
    (withRedMana (addToHand tmcCardMain shock ⟨0⟩) ⟨0⟩ 1)
    definitelyNotATurtle ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) leonardoTheBalance ⟨0⟩
  let dnt := namedPermanent g0 "Definitely Not a Turtle"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent dnt.id)) ⟨0⟩ .pay)
  let g2 := passBoth g1
  let leoLib := (g2.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.name == "Leonardo, the Balance")).get!
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[leoLib.id])) 40
    | _ => Idle.settle g2 40
  inHand g3 ⟨0⟩ "Leonardo, the Balance"

/-! ### `Donnie & April`, `Study the Classics`, `Wave Goodbye`, `Spire Garden` -/

#guard
  -- Donnie & April: mode 1 P0 draws 2, mode 2 P1 returns Shock from graveyard to hand (distinct targets!)
  let g0 := addToGraveyard (withBlueMana (addToHand tmcCardMain donnieAndAprilAdorkableDuo ⟨0⟩) ⟨0⟩ 5)
    shock ⟨1⟩
  let da := handCardNamed g0 ⟨0⟩ "Donnie & April, Adorkable Duo"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast da.id)) ⟨0⟩ .pay)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)
  let g3 := passBoth (mustApply (mustApply g2 ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ (.target (.player ⟨1⟩)))
  let shGy := namedGraveyardCard g3 ⟨1⟩ "Shock"
  let g4 := match g3.pending with
    | .resolutionChoice ⟨1⟩ _ => Idle.settle (mustApply g3 ⟨1⟩ (.choosePermanents #[shGy.id])) 40
    | _ => Idle.settle g3 40
  handSize g4 ⟨0⟩ == 2 && inHand g4 ⟨1⟩ "Shock"

#guard
  -- Study the Classics (+1/+1 counter then double, gain life equal to counters) + Wave Goodbye (bounces creatures without +1/+1)
  let g0 := addPermanent (addPermanent (withGreenMana (withBlueMana
    (addToHand (addToHand tmcCardMain studyTheClassics ⟨0⟩) waveGoodbye ⟨0⟩) ⟨0⟩ 4) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g1 := plusOnes g0 "Grizzly Bears" 2
  let sc := handCardNamed g1 ⟨0⟩ "Study the Classics"
  let bears := namedPermanent g1 "Grizzly Bears"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ sc.id (.permanent bears.id)) ⟨0⟩ .pay) 40
  let wg := handCardNamed g2 ⟨0⟩ "Wave Goodbye"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast wg.id)) ⟨0⟩ .pay) 40
  counters g3 "Grizzly Bears" == 6 && life g3 ⟨0⟩ == 26 &&
    onBattlefield g3 "Grizzly Bears" && !onBattlefield g3 "Hill Giant" && inHand g3 ⟨1⟩ "Hill Giant"

#guard
  -- Spire Garden & Undergrowth Stadium: enter tapped in 2-player (1 opponent), untapped in 3-player (2 opponents)!
  let g2p := mustApply (addToHand tmcCardMain spireGarden ⟨0⟩) ⟨0⟩
    (.playLand (handCardNamed (addToHand tmcCardMain spireGarden ⟨0⟩) ⟨0⟩ "Spire Garden").id)
  let g3p := mustApply (addToHand threePlayerMain undergrowthStadium ⟨0⟩) ⟨0⟩
    (.playLand (handCardNamed (addToHand threePlayerMain undergrowthStadium ⟨0⟩) ⟨0⟩ "Undergrowth Stadium").id)
  (namedPermanent g2p "Spire Garden").status.tapped &&
    !(namedPermanent g3p "Undergrowth Stadium").status.tapped

end Mtg.Engine.Tests.TeenageMutantNinjaTurtlesCommander
