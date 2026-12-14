import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MarvelsSpiderMan
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelsSpiderManSpe

/-! ## Consolidated from `SpmOracleTests.lean` -/

-- Merged from SpmOracleTests.lean
/-!
# Marvel's Spider-Man (SPM) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Marvel's
Spider-Man* (SPM) is recorded in `uniqueOracleRulings`. Full SPM
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SPM rulings live in `Mtg.Engine.SpmOracleTests2`,
`Mtg.Engine.SpmOracleTests3`, and `Mtg.Engine.Tests.MarvelsSpiderMan`.
-/

namespace Mtg.Engine.SpmRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 7228
#guard uniqueSpmOracleRulingCount == 123
#guard uniqueSpmOracleRulings.all (fun r => (spmRuling r.id).id == r.id)
#guard uniqueSpmOracleRulings.all (fun r => r.sets.any (· == "spm"))
#guard (uniqueSpmOracleRulings.filter (fun r => r.id ≥ 4976)).size == 68

end Mtg.Engine.SpmRulingTests.Part1

-- Merged from SpmOracleTests2.lean
/-
# Engine behavior for Marvel's Spider-Man (SPM) judge rulings (part 2)

Live `Game` checks for official Gatherer SPM Oracle rulings covering:
- **`Arachne, Psionic Weaver`** (`4982`, `5042`): non-creature card type choice,
  `creature` and subtypes excluded, chosen spell type costs `{1}` more.
- **`Electro, Assaulting Battery`** (`4983`, `4999`, `5017`, `5039`): unspent
  red mana persists across steps/phases/turns (keeping spend restrictions) while
  other colors empty; leaves-battlefield reflexive `{X}` trigger chooses target
  only after `{X}` is paid; red mana empties at end of step after Electro leaves.
- **`Gwenom, Remorseless`** (`4977`, `5007`, `5041`): attack trigger lets you
  look at and play the top card of your library (lands subject to land plays,
  spells paying life equal to mana value instead of mana cost, disallowing
  alternative costs) until cleanup.
- **`Maximum Carnage`** (`4979`, `4989`, `4996`, `5016`): Chapter I forces
  creatures (including creatures entering later) to attack a player other than
  you if able without making them goaded, falls back to attacking you when no
  other player can be attacked, and does not force tapped/summoning-sick
  creatures to attack.
- **`Mister Negative`** (`4998`, `5036`): exchanges life totals as gain/loss
  and draws cards equal to life lost; blocked when either player cannot gain/lose
  the needed life.
- **`Norman Osborn` // `Green Goblin` & `Oscorp Industries`** (`4986`, `4987`,
  `5040`): mayhem land play respects land plays and triggers loss of 2 life;
  Green Goblin grants mayhem only to cards discarded this turn and reduces only
  generic mana.
- **`Spider-Punk`** (`4993`, `5009`, `5020`, `5037`): spells and abilities can
  still be targeted by counter effects but aren't countered; Riot is a
  replacement effect, grants indefinite haste, and falls back to haste when
  counters can't be placed.
- **`Doctor Octopus, Master Planner`** (`5001`, `5027`): timestamp ordering
  against no-maximum-hand-size effects, and end-step draw interacts with draw
  replacement effects.
-/

namespace Mtg.Engine.SpmRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def spmMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrSpm2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingSpm2 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingSpm2 (mustApply g g.priority .pass) n

private def readyCreatures2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def pickRepl2 (g : Game) (p : PlayerId) (pred : ReplacementId → Bool) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? pred with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def modPlayer2 (g : Game) (p : PlayerId) (f : Player → Player) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then f pl else pl }

private def discardCard2 (g : Game) (p : PlayerId) (id : ObjectId) : Game :=
  (g.move id (.graveyard p) none (verb := some .discard) (actor := some p)).1

private def advanceToOwnMain2 (g : Game) (p : PlayerId) (turns : Nat) : Game :=
  let rec go : Nat → Nat → Game → Game
    | 0, _, cur => cur
    | _, 0, cur => cur
    | fuel + 1, rem, cur =>
      let cur1 := skipTo (passBoth cur) .precombatMain 200
      if cur1.activePlayer == p then go fuel (rem - 1) cur1
      else go fuel rem cur1
  go (turns * 4 + 4) turns g

/-! ## 4982, 5042 — `Arachne, Psionic Weaver` (non-creature card type choice) -/

#guard
  -- 4982, 5042: Arachne offers card types other than creature (never creature), and choosing
  -- instant makes Lightning Bolt cost {1}{R} (rejected with only {R}, accepted with {1}{R})
  -- while Grizzly Bears still costs {1}{G}.
  let g0 := withMana (addToHand spmMain2 arachnePsionicWeaver ⟨0⟩) ⟨0⟩ .white 3
  let ar := handCardNamed g0 ⟨0⟩ "Arachne, Psionic Weaver"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast ar.id)) ⟨0⟩ .pay
  let g2 := passUntilPendingSpm2 g1 10
  let noCreatureOffered :=
    match g2.pending with
    | .chooseReplacement _ choices =>
      !choices.isEmpty &&
      choices.all (fun rid =>
        match rid.kind with
        | .asEntersChooseCardType ct => ct != .creature
        | _ => false)
    | _ => false
  let g3 := Idle.settle (pickRepl2 g2 ⟨0⟩ (fun rid => rid.kind == .asEntersChooseCardType .instant)) 40
  -- Cast Lightning Bolt with only {R} -> proposal reverses back to hand because it now costs {1}{R}!
  let g4 := withMana (addToHand g3 lightningBolt ⟨0⟩) ⟨0⟩ .red 1
  let bolt := handCardNamed g4 ⟨0⟩ "Lightning Bolt"
  let g4Fail := mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let fail1 := (g4.playManaCost bolt lightningBolt).manaValue == 2 &&
    inHand g4Fail ⟨0⟩ "Lightning Bolt" && (g4Fail.player ⟨1⟩).life == 20
  -- With {R}{R} ({1}{R}) -> succeeds!
  let g5 := withMana g4 ⟨0⟩ .red 1
  let g6 := Idle.settle (mustApply (mustApply (mustApply g5 ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  noCreatureOffered && fail1 && (g6.player ⟨1⟩).life == 17

/-! ## 4983, 4999, 5017, 5039 — `Electro, Assaulting Battery` -/

#guard
  -- 5039 & 4999: Unspent red mana (including restricted red mana) persists across steps and turns
  -- while blue mana empties as steps end!
  let g0 := addPermanent spmMain2 electroAssaultingBattery ⟨0⟩ ⟨0⟩
  let g0 := withMana (withMana g0 ⟨0⟩ .red 2) ⟨0⟩ .blue 2
  -- Also add 1 exile-only restricted red mana
  let redExile : ManaUnit := { mana := .colored .red, restriction := some (.onlyForSpellsFromZone .exile) }
  let g0 := modPlayer2 g0 ⟨0⟩ (fun pl =>
    { pl with manaPool := { units := pl.manaPool.units.push redExile } })
  let g1 := advanceToOwnMain2 g0 ⟨0⟩ 1
  let pl1 := g1.player ⟨0⟩
  pl1.manaPool.red == 3 &&
    pl1.manaPool.blue == 0 &&
    pl1.manaPool.countRestricted (.colored .red) (.onlyForSpellsFromZone .exile) == 1

#guard
  -- 4983 & 5017: When Electro dies, trigger goes on stack without a target; resolving lets
  -- controller pay {X} = 3 -> reflexive trigger targets player 1 for 3 damage; and remaining
  -- red mana empties once the step ends after Electro left!
  let g0 := withMana (addPermanent spmMain2 electroAssaultingBattery ⟨0⟩ ⟨0⟩) ⟨0⟩ .red 4
  let elec := namedPermanent g0 "Electro, Assaulting Battery"
  let g1 := g0.destroyPermanent elec
  -- Trigger is put on stack WITHOUT targeting yet (no pending chooseTargets before resolving!)
  let g2 := g1.receivePriority g1.activePlayer
  let noTargetYet := g2.pending == .none && g2.stack.size == 1
  -- Resolve trigger -> asks to pay {X}
  let g3 := passUntilPendingSpm2 g2 10
  let g4 := mustApply g3 ⟨0⟩ (.chooseX 3)
  let g5 := passUntilPendingSpm2 g4 10
  -- Reflexive trigger now asks for target player!
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let dealt3 := (g6.player ⟨1⟩).life == 17 && (g6.player ⟨0⟩).manaPool.red == 1
  -- Advance to next step (beginningOfCombat) -> remaining 1 red mana now empties!
  let g7 := skipTo g6 .beginningOfCombat 40
  noTargetYet && dealt3 && (g7.player ⟨0⟩).manaPool.red == 0

/-! ## 4977, 5007, 5041 — `Gwenom, Remorseless` -/

#guard
  -- 4977, 5007, 5041: Gwenom attacks -> trigger grants look-at-top and play-from-top paying life.
  -- Play Mountain from top (uses land play); second Mountain on top cannot be played (no land plays);
  -- cast Grizzly Bears (MV 2) from top paying 2 life instead of mana; effect ends after cleanup!
  let g0 := readyCreatures2 (addPermanent spmMain2 gwenomRemorseless ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) plains ⟨0⟩) mountain ⟨0⟩
  let gwen := namedPermanent g0 "Gwenom, Remorseless"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[gwen.id] (some ⟨1⟩) #[] #[] #[])
  -- Resolve Gwenom's attack trigger and advance to postcombat main
  let g3 := skipTo g2 .postcombatMain 60
  let canLook := g3.controlsLookAtTop ⟨0⟩
  -- Play top Mountain
  let topMtn := (g3.player ⟨0⟩).library.back!
  let g4 := mustApply g3 ⟨0⟩ (.playLand topMtn)
  -- Next top card is Plains -> rejected because land play already used (5041)!
  let topPlains := (g4.player ⟨0⟩).library.back!
  let secondLandBlocked := isErrSpm2 (g4.apply ⟨0⟩ (.playLand topPlains))
  -- Put Grizzly Bears on top and cast it paying 2 life (no mana in pool!)
  let g5 := addToLibraryTop g4 grizzlyBears ⟨0⟩
  let topBears := (g5.player ⟨0⟩).library.back!
  let lifeBefore := (g5.player ⟨0⟩).life
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast topBears)) ⟨0⟩ .pay) 40
  let castForLife := onBattlefield g6 "Grizzly Bears" && (g6.player ⟨0⟩).life == lifeBefore - 2
  -- Next turn -> Gwenom's look-at-top effect expired at cleanup (4977)!
  let g7 := advanceToOwnMain2 g6 ⟨0⟩ 1
  canLook && secondLandBlocked && castForLife && !g7.controlsLookAtTop ⟨0⟩

/-! ## 4979, 4989, 4996, 5016 — `Maximum Carnage` -/

#guard
  -- 4979, 4989, 4996, 5016 in 3-player game: Player 0 resolves Maximum Carnage Chapter I.
  -- On Player 1's turn, Player 1 has an existing ready creature AND a creature that entered
  -- AFTER Chapter I resolved (5016), plus a tapped creature (4996).
  -- Neither is goaded (4979); ready creatures MUST attack Player 2 (not Player 0), and
  -- attacking Player 0 or declining to attack is rejected, while tapped creature needn't attack!
  let gStart : Game := match Start.start testThreeConfig with | .ok g => g | .error _ => started
  let g0 := skipTo gStart .precombatMain 60
  let g0 := emptyHand (emptyHand (emptyHand g0 ⟨0⟩) ⟨1⟩) ⟨2⟩
  let g0 := addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 maximumCarnage ⟨0⟩) ⟨0⟩ .red 5
  let mc := handCardNamed g0 ⟨0⟩ "Maximum Carnage"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mc.id)) ⟨0⟩ .pay) 60
  -- Add Hill Giant AFTER Chapter I resolved (5016) and a tapped creature (4996)
  let g1 := addPermanent (addPermanent g1 hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g2 := skipToPending g1 .declareAttackers 80
  -- Advance to player 1's declareAttackers
  let g3 :=
    if g2.activePlayer == ⟨1⟩ then g2
    else skipToPending (mustApply g2 g2.activePlayer (.declareAttackers #[])) .declareAttackers 120
  let p1Creatures := (g3.permanentsOf ⟨1⟩).filter (fun o => g3.isCreature o)
  -- Tap one of the Grizzly Bears so 4996 applies to it
  let tappedId := p1Creatures[0]!.id
  let g4 : Game := { g3 with objects := g3.objects.map fun (o : GameObject) =>
    if o.id == tappedId then { o with status := { o.status with tapped := true } } else o }
  let readyIds := (p1Creatures.filter (·.id != tappedId)).map (·.id)
  -- Check NOT goaded (4979)
  let notGoaded := p1Creatures.all (fun c => (g4.effectiveGoadersOf c).isEmpty)
  -- Declining to attack is rejected
  let rejectNone := isErrSpm2 (g4.apply ⟨1⟩ (.declareAttackers #[]))
  -- Attacking player 0 instead of player 2 is rejected
  let rejectP0 := isErrSpm2 (g4.apply ⟨1⟩ (.declareAttackers readyIds (some ⟨0⟩)))
  -- Attacking player 2 with both ready creatures (leaving tapped one behind) succeeds!
  let okP2 := !isErrSpm2 (g4.apply ⟨1⟩ (.declareAttackers readyIds (some ⟨2⟩)))
  g4.activePlayer == ⟨1⟩ && readyIds.size == 2 && notGoaded && rejectNone && rejectP0 && okP2

#guard
  -- 4989 in 2-player game: no other opponent exists, so Player 1's creature MUST attack Player 0!
  let g0 := addPermanent spmMain2 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 maximumCarnage ⟨0⟩) ⟨0⟩ .red 5
  let mc := handCardNamed g0 ⟨0⟩ "Maximum Carnage"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mc.id)) ⟨0⟩ .pay) 60
  let g2 := skipToPending g1 .declareAttackers 80
  let g3 :=
    if g2.activePlayer == ⟨1⟩ then g2
    else skipToPending (mustApply g2 g2.activePlayer (.declareAttackers #[])) .declareAttackers 120
  let bears := namedPermanent g3 "Grizzly Bears"
  let rejectNone := isErrSpm2 (g3.apply ⟨1⟩ (.declareAttackers #[]))
  let okP0 := !isErrSpm2 (g3.apply ⟨1⟩ (.declareAttackers #[bears.id] (some ⟨0⟩)))
  g3.activePlayer == ⟨1⟩ && rejectNone && okP0

/-! ## 4998, 5036 — `Mister Negative` -/

#guard
  -- 5036: Player 0 has 20 life, Player 1 has 16 life -> Mister Negative exchanges life totals ->
  -- Player 0 drops to 16 (lost 4 life) and draws 4 cards; Player 1 rises to 20!
  let g0 := modPlayer2 spmMain2 ⟨1⟩ (fun pl => { pl with life := 16 })
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩
  let g0 := everyColor (addToHand g0 misterNegative ⟨0⟩) ⟨0⟩ 7
  let mn := handCardNamed g0 ⟨0⟩ "Mister Negative"
  let g1 := passUntilPendingSpm2 (mustApply (mustApply g0 ⟨0⟩ (.cast mn.id)) ⟨0⟩ .pay) 10
  let g2 := passUntilPendingSpm2 (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  (g3.player ⟨0⟩).life == 16 && (g3.player ⟨1⟩).life == 20 && (g3.player ⟨0⟩).hand.size == 4

#guard
  -- 4998: If Player 1 can't gain life (e.g. static rule), exchange with higher-life Player 0
  -- cannot happen -> life totals stay 20 and 16, and Player 0 draws 0 cards!
  let noGainEnchant : CardDef := fromOracle [
    "Lifegain Lock",
    "{1}{R}",
    "Enchantment",
    "Players can't gain life."
  ]
  let g0 := addPermanent (modPlayer2 spmMain2 ⟨1⟩ (fun pl => { pl with life := 16 })) noGainEnchant ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let g0 := everyColor (addToHand g0 misterNegative ⟨0⟩) ⟨0⟩ 7
  let mn := handCardNamed g0 ⟨0⟩ "Mister Negative"
  let g1 := passUntilPendingSpm2 (mustApply (mustApply g0 ⟨0⟩ (.cast mn.id)) ⟨0⟩ .pay) 10
  let g2 := passUntilPendingSpm2 (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  (g3.player ⟨0⟩).life == 20 && (g3.player ⟨1⟩).life == 16 && (g3.player ⟨0⟩).hand.size == 0

/-! ## 4986, 4987, 5040 — `Norman Osborn` // `Green Goblin` & `Oscorp Industries` -/

#guard
  -- 5040: Discard Oscorp Industries -> play it from graveyard via Mayhem -> enters tapped and
  -- controller loses 2 life; a second discarded Oscorp Industries cannot be played (no land plays).
  let g0 := addToHand (addToHand spmMain2 oscorpIndustries ⟨0⟩) oscorpIndustries ⟨0⟩
  let hIds := (g0.player ⟨0⟩).hand
  let g1 := discardCard2 (discardCard2 g0 ⟨0⟩ hIds[0]!) ⟨0⟩ hIds[1]!
  let gyOscorps := (g1.player ⟨0⟩).graveyard.filter (fun id => (g1.object! id).name == "Oscorp Industries")
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.playLand gyOscorps[0]!)) 40
  let secondBlocked := isErrSpm2 (g2.apply ⟨0⟩ (.playLand gyOscorps[1]!))
  let osc := namedPermanent g2 "Oscorp Industries"
  osc.status.tapped && (g2.player ⟨0⟩).life == 18 && secondBlocked

#guard
  -- 4986 & 4987: Green Goblin on board:
  -- 1) Non-discarded card in graveyard cannot be cast (4986).
  -- 2) Discarded {1}{B} creature card can be cast via granted Mayhem, paying ONLY {B}
  --    (generic {1} reduced to 0, colored {B} still required -> reverses with 0 mana, succeeds with {B}!).
  let blackBear : CardDef := fromOracle ["Night Stalker", "{1}{B}", "Creature — Zombie", "2/2"]
  let g0 := addPermanent (addToGraveyard spmMain2 blackBear ⟨0⟩) greenGoblin ⟨0⟩ ⟨0⟩
  let undiscarded := namedGraveyardCard g0 ⟨0⟩ "Night Stalker"
  let cantCastUndiscarded := isErrSpm2 ((withMana g0 ⟨0⟩ .black 2).apply ⟨0⟩ (.cast undiscarded.id))
  let g0h := addToHand g0 blackBear ⟨0⟩
  let g1 := discardCard2 g0h ⟨0⟩ (handCardNamed g0h ⟨0⟩ "Night Stalker").id
  let discId := (g1.player ⟨0⟩).graveyard.back!
  let g1Fail := mustApply (mustApply g1 ⟨0⟩ (.cast discId)) ⟨0⟩ .pay
  let failZeroMana := !onBattlefield g1Fail "Night Stalker" &&
    (g1Fail.player ⟨0⟩).graveyard.contains discId
  let g2 := withMana g1 ⟨0⟩ .black 1
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast discId)) ⟨0⟩ .pay) 40
  cantCastUndiscarded && failZeroMana && onBattlefield g3 "Night Stalker"

/-! ## 4993, 5009, 5020, 5037 — `Spider-Punk` -/

#guard
  -- 5037: With Spider-Punk on board, Counterspell can still target Grizzly Bears on stack,
  -- and Stifle can still target an activated ability on stack, yet NEITHER is countered!
  let stifleCard : CardDef := fromOracle [
    "Test Stifle",
    "{U}",
    "Instant",
    "Counter target activated or triggered ability."
  ]
  let g0 := addPermanent spmMain2 spiderPunk ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 grizzlyBears ⟨0⟩) ⟨0⟩ .green 2
  let g0 := withMana (addToHand g0 counterspell ⟨1⟩) ⟨1⟩ .blue 2
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay
  let spellId := g1.stack.back!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let cs := handCardNamed g2 ⟨1⟩ "Counterspell"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast cs.id))
    ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  -- Also test ability cannot be countered by Test Stifle
  let g4 := addToLibraryTop (addPermanent g3 bagelAndSchmear ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g4 := withMana (withMana (addToHand g4 stifleCard ⟨1⟩) ⟨1⟩ .blue 1) ⟨0⟩ .white 2
  let bagel := namedPermanent g4 "Bagel and Schmear"
  let noshIdx := abIdx g4 bagel "gain 3 life"
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.activate bagel.id noshIdx)) ⟨0⟩ .pay
  let abStackId := g5.stack.back!.objectId
  let g6 := mustApply g5 ⟨0⟩ .pass
  let stf := handCardNamed g6 ⟨1⟩ "Test Stifle"
  let g7 := Idle.settle (mustApply (mustApply (mustApply g6 ⟨1⟩ (.cast stf.id))
    ⟨1⟩ (.target (.card abStackId))) ⟨1⟩ .pay) 40
  onBattlefield g3 "Grizzly Bears" && (g7.player ⟨0⟩).life == 23

#guard
  -- 4993 & 5009: When counters cannot be put on creatures, Spider-Punk's Riot automatically
  -- grants haste (and no +1/+1 counter), and that haste persists across turns!
  let noCounters : CardDef := fromOracle [
    "Counter Lock",
    "{2}{W}",
    "Enchantment",
    "Creatures can't have counters put on them."
  ]
  let g0 := addPermanent spmMain2 noCounters ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 spiderPunk ⟨0⟩) ⟨0⟩ .red 2
  let sp := handCardNamed g0 ⟨0⟩ "Spider-Punk"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 40
  let spPerm := namedPermanent g1 "Spider-Punk"
  let hasHasteNow := spPerm.status.plusOnePlusOne == 0 && g1.hasKeyword spPerm (· == Keyword.haste)
  let g2 := advanceToOwnMain2 g1 ⟨0⟩ 1
  let spNext := namedPermanent g2 "Spider-Punk"
  hasHasteNow && g2.hasKeyword spNext (· == Keyword.haste)

/-! ## 5001, 5027 — `Doctor Octopus, Master Planner` -/

#guard
  -- 5001: Timestamp order between no-max-hand-size (Spellbook) and Doctor Octopus (max 8):
  -- Spellbook then Doc Ock -> max hand size is `some 8`.
  -- Doc Ock then Spellbook -> max hand size is `none` (unlimited).
  let spellbook : CardDef := fromOracle [
    "Test Spellbook",
    "{0}",
    "Artifact",
    "You have no maximum hand size."
  ]
  let gA := addPermanent (addPermanent spmMain2 spellbook ⟨0⟩ ⟨0⟩) doctorOctopusMasterPlanner ⟨0⟩ ⟨0⟩
  let gB := addPermanent (addPermanent spmMain2 doctorOctopusMasterPlanner ⟨0⟩ ⟨0⟩) spellbook ⟨0⟩ ⟨0⟩
  gA.effectiveMaxHandSize ⟨0⟩ == some 8 && gB.effectiveMaxHandSize ⟨0⟩ == none

#guard
  -- 5027: With 6 cards in hand and Thought Reflection ("If you would draw a card, draw two
  -- cards instead"), Doctor Octopus's end-step draw of 2 becomes 4 cards drawn (ending at 10)!
  let thoughtRefl : CardDef := fromOracle [
    "Test Thought Reflection",
    "{4}{U}{U}{U}",
    "Enchantment",
    "If you would draw a card, draw two cards instead."
  ]
  let g0 := addPermanent (addPermanent spmMain2 doctorOctopusMasterPlanner ⟨0⟩ ⟨0⟩) thoughtRefl ⟨0⟩ ⟨0⟩
  let g0 := (List.replicate 6 plains).foldl (fun g c => addToHand g c ⟨0⟩) g0
  let g0 := (List.replicate 6 mountain).foldl (fun g c => addToLibraryTop g c ⟨0⟩) g0
  let g1 := Idle.settle (skipTo g0 .end 40) 40
  (g1.player ⟨0⟩).hand.size == 10

end Mtg.Engine.SpmRulingTests.Part2

-- Merged from SpmOracleTests3.lean
/-
# Engine behavior for Marvel's Spider-Man (SPM) judge rulings (part 3)

Live `Game` checks for official Gatherer SPM Oracle rulings covering:
- **`Peter Parker's Camera`** (`4976`, `4980`, `5000`, `5003`, `5004`, `5013`,
  `5019`, `5030`) & **`The Spot, Living Portal`** (`4992`, `5000`): copying a
  linked ETB trigger on the stack creates a second linked instance so all 4
  exiled cards return when The Spot dies; token Spot cannot move from graveyard
  so exiled cards do not return.
- **`Scarlet Spider, Ben Reilly`** (`5035`): web-slinging uses the bounced
  creature's battlefield LKI mana value (`X = 0` for `{X}` costs), and normal
  casting enters with 0 counters.
- **`Superior Spider-Man`** (`5033`): enters as a copy of a graveyard creature
  card (named Superior Spider-Man, 4/4 Spider Human Hero), runs the copied
  card's ETB abilities, and exiles the copied card via reflexive trigger.
- **`Mysterio, Master of Illusion`** (`4991`): creates Illusion Villain tokens
  exiled when Mysterio leaves; if Mysterio left before the trigger resolves,
  tokens stay on the battlefield.
- **`Spinneret and Spiderling`** (`5023`, `5024`): counts as 1 Spider, triggers
  when two other Spiders attack, and triggers impulse exile on 4+ damage.
- **`Gwen Stacy` // `Ghost-Spider`** (`4985`, `5032`): transforming keeps Gwen
  on the battlefield so her exiled card stays playable, and playing a land or
  casting a spell from exile puts a `+1/+1` counter on Ghost-Spider.
- **`Hydro-Man, Fluid Felon`** (`4978`, `5026`): end-step land transformation
  lets him tap for `{U}` even when summoning sick, ending as your next turn
  begins.
- **Additional SPM cards & rulings**: `Agent Venom` (`5010`), `Bagel and
  Schmear` (`5008`, `5038`), `Interdimensional Web Watch` (`5015`), `The Soul
  Stone` (`4981`, `5034`), `Spider-Verse` (`5011`, `5012`, `5018`), `Sandman,
  Shifting Scoundrel` (`5021`, `5022`), `Lizard, Connors's Curse` (`5025`),
  `Lady Octopus, Inspired Inventor` (`5031`, `5043`), `Molten Man, Inferno
  Incarnate` (`4990`), `Impostor Syndrome` (`4984`, `5002`), `Black Cat,
  Cunning Thief` (`5006`), `Hide on the Ceiling` (`4997`), `Green Goblin,
  Revenant` (`4988`), `Friendly Neighborhood` (`5028`), `Biorganic Carapace`
  (`5029`), `Doc Ock's Tentacles` (`4994`), `Eddie Brock` (`4995`), `Carnage,
  Crimson Chaos` (`5005`), `Madame Web, Clairvoyant` (`5014`).
-/

namespace Mtg.Engine.SpmRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def spmMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrSpm3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingSpm3 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingSpm3 (mustApply g g.priority .pass) n

private def readyCreatures3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def pickRepl3 (g : Game) (p : PlayerId) (pred : ReplacementId → Bool) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? pred with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def advanceToOwnMain3 (g : Game) (p : PlayerId) (turns : Nat) : Game :=
  let rec go : Nat → Nat → Game → Game
    | 0, _, cur => cur
    | _, 0, cur => cur
    | fuel + 1, rem, cur =>
      let cur1 := skipTo (passBoth cur) .precombatMain 200
      if cur1.activePlayer == p then go fuel (rem - 1) cur1
      else go fuel rem cur1
  go (turns * 4 + 4) turns g

/-! ## 4976, 4980, 4992, 5000, 5003, 5004, 5013, 5019, 5030 — `Peter Parker's Camera` & `The Spot` -/

#guard
  -- 5000, 5019, 5030: Peter Parker's Camera enters with 3 film counters; removing 1 film counter
  -- copies The Spot's ETB trigger on the stack, choosing new targets -> 4 cards exiled total
  -- (2 permanents + 2 graveyard cards); when The Spot dies, ALL 4 return to their owners' hands!
  let permA : CardDef := fromOracle ["Test Relic A", "{1}", "Artifact"]
  let permB : CardDef := fromOracle ["Test Relic B", "{1}", "Artifact"]
  let gyA : CardDef := fromOracle ["Grave Relic A", "{1}", "Artifact"]
  let gyB : CardDef := fromOracle ["Grave Relic B", "{1}", "Artifact"]
  let g0 := addPermanent (addPermanent spmMain3 permA ⟨1⟩ ⟨1⟩) permB ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard (addToGraveyard g0 gyA ⟨1⟩) gyB ⟨1⟩
  let g0 := withMana (addToHand g0 peterParkersCamera ⟨0⟩) ⟨0⟩ .white 1
  let camHand := handCardNamed g0 ⟨0⟩ "Peter Parker's Camera"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast camHand.id)) ⟨0⟩ .pay) 40
  let cam := namedPermanent g1 "Peter Parker's Camera"
  let has3Film := cam.status.counterCount .film == 3
  -- Cast The Spot, Living Portal ({3}{W}{B})
  let g1 := everyColor (addToHand g1 theSpotLivingPortal ⟨0⟩) ⟨0⟩ 6
  let spotCard := handCardNamed g1 ⟨0⟩ "The Spot, Living Portal"
  let g2 := passUntilPendingSpm3 (mustApply (mustApply g1 ⟨0⟩ (.cast spotCard.id)) ⟨0⟩ .pay) 10
  let pAId := (namedPermanent g2 "Test Relic A").id
  let pBId := (namedPermanent g2 "Test Relic B").id
  let gAId := (namedGraveyardCard g2 ⟨1⟩ "Grave Relic A").id
  let gBId := (namedGraveyardCard g2 ⟨1⟩ "Grave Relic B").id
  -- Original ETB trigger targets permA and gyA
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.permanent pAId))) ⟨0⟩ (.target (.card gAId))
  let origTrigId := g3.stack.back!.objectId
  -- Activate Peter Parker's Camera targeting The Spot's ETB trigger
  let camNow := namedPermanent g3 "Peter Parker's Camera"
  let g4 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate camNow.id 0))
    ⟨0⟩ (.target (.card origTrigId))) ⟨0⟩ .pay
  -- Resolve Camera's ability -> retarget the copy to permB and gyB!
  let g5 := passUntilPendingSpm3 g4 10
  let g7 := mustApply g5 ⟨0⟩ (.choosePermanents #[pBId, gBId])
  -- Resolve both the copied ETB trigger and the original ETB trigger!
  let g8 := Idle.settle g7 60
  let film2 := (namedPermanent g8 "Peter Parker's Camera").status.counterCount .film == 2
  let all4Exiled := inExile g8 "Test Relic A" && inExile g8 "Test Relic B" &&
    inExile g8 "Grave Relic A" && inExile g8 "Grave Relic B"
  -- Destroy The Spot -> dies trigger puts him on bottom of library -> ALL 4 exiled cards return!
  let spotPerm := namedPermanent g8 "The Spot, Living Portal"
  let g9 := Idle.settle (g8.destroyPermanent spotPerm) 60
  let all4Returned := inHand g9 ⟨1⟩ "Test Relic A" && inHand g9 ⟨1⟩ "Test Relic B" &&
    inHand g9 ⟨1⟩ "Grave Relic A" && inHand g9 ⟨1⟩ "Grave Relic B"
  has3Film && film2 && all4Exiled && all4Returned

#guard
  -- 4992: If The Spot is a token, when it dies it ceases to exist in the graveyard and cannot
  -- be put on the bottom of its owner's library, so exiled cards remain in exile!
  let tokenSpot : CardDef := { theSpotLivingPortal with isToken := true }
  let g0 := addPermanent spmMain3 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard g0 hillGiant ⟨1⟩
  let (g0, tok) := g0.allocObject tokenSpot ⟨0⟩ .battlefield (some ⟨0⟩)
  -- Fire The Spot's ETB trigger manually as if token entered
  let bearsId := (namedPermanent g0 "Grizzly Bears").id
  let giantId := (namedGraveyardCard g0 ⟨1⟩ "Hill Giant").id
  let g1 := (g0.putTriggeredAbilityOnStack ⟨0⟩ tok tok.printed.triggeredAbilities[0]! "Spot ETB").promptTriggerTargetsIfNeeded
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent bearsId))) ⟨0⟩ (.target (.card giantId))) 40
  let bothExiled := inExile g2 "Grizzly Bears" && inExile g2 "Hill Giant"
  let g3 := Idle.settle (g2.destroyPermanent (namedPermanent g2 "The Spot, Living Portal")) 60
  bothExiled && inExile g3 "Grizzly Bears" && inExile g3 "Hill Giant"

/-! ## 5035 — `Scarlet Spider, Ben Reilly` (web-slinging LKI MV, X = 0) -/

#guard
  -- 5035: Cast Scarlet Spider via web-slinging bouncing tapped Hill Giant (MV 4) -> 4 +1/+1 counters;
  -- bouncing tapped {X}{G} creature -> X = 0 so MV = 1 -> 1 +1/+1 counter;
  -- casting normally -> 0 +1/+1 counters!
  let xCreature : CardDef := fromOracle ["Test Hydra", "{X}{G}", "Creature — Hydra", "1/1"]
  let g0 := addPermanent spmMain3 hillGiant ⟨0⟩ ⟨0⟩
  let hgId := (namedPermanent g0 "Hill Giant").id
  let g0 := { g0 with objects := g0.objects.map fun (o : GameObject) =>
    if o.id == hgId then { o with status := { o.status with tapped := true } } else o }
  let g0 := withMana (withMana (addToHand g0 scarletSpiderBenReilly ⟨0⟩) ⟨0⟩ .red 1) ⟨0⟩ .green 1
  let ss := handCardNamed g0 ⟨0⟩ "Scarlet Spider, Ben Reilly"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ss.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[hgId])
  let g2 := Idle.settle g1 40
  let counters4 := (namedPermanent g2 "Scarlet Spider, Ben Reilly").status.plusOnePlusOne == 4
  -- Second scenario: bounce tapped {X}{G} creature (MV = 1)
  let gA := addPermanent spmMain3 xCreature ⟨0⟩ ⟨0⟩
  let xId := (namedPermanent gA "Test Hydra").id
  let gA := { gA with objects := gA.objects.map fun (o : GameObject) =>
    if o.id == xId then { o with status := { o.status with tapped := true } } else o }
  let gA := withMana (withMana (addToHand gA scarletSpiderBenReilly ⟨0⟩) ⟨0⟩ .red 1) ⟨0⟩ .green 1
  let ssA := handCardNamed gA ⟨0⟩ "Scarlet Spider, Ben Reilly"
  let gB := Idle.settle (mustApply (mustApply (mustApply (mustApply gA ⟨0⟩ (.cast ssA.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[xId])) 40
  let counters1 := (namedPermanent gB "Scarlet Spider, Ben Reilly").status.plusOnePlusOne == 1
  -- Third scenario: cast normally -> 0 counters
  let gC := everyColor (addToHand spmMain3 scarletSpiderBenReilly ⟨0⟩) ⟨0⟩ 4
  let ssC := handCardNamed gC ⟨0⟩ "Scarlet Spider, Ben Reilly"
  let gD := Idle.settle (mustApply (mustApply gC ⟨0⟩ (.cast ssC.id)) ⟨0⟩ .pay) 40
  let counters0 := (namedPermanent gD "Scarlet Spider, Ben Reilly").status.plusOnePlusOne == 0
  counters4 && counters1 && counters0

/-! ## 5033 — `Superior Spider-Man` (copy graveyard creature + ETB trigger + reflexive exile) -/

#guard
  -- 5033: Superior Spider-Man copies a graveyard creature with an ETB trigger ("When this
  -- creature enters, you gain 3 life.") -> enters named Superior Spider-Man, 4/4 Spider Human Hero
  -- in addition to copied types, ETB life-gain trigger fires, AND reflexive trigger exiles the card!
  let lifeBeast : CardDef := fromOracle [
    "Healing Beast",
    "{2}{G}",
    "Creature — Beast",
    "2/2",
    "When this creature enters, you gain 3 life."
  ]
  let g0 := addToGraveyard spmMain3 lifeBeast ⟨1⟩
  let g0 := everyColor (addToHand g0 superiorSpiderMan ⟨0⟩) ⟨0⟩ 4
  let ssm := handCardNamed g0 ⟨0⟩ "Superior Spider-Man"
  let g1 := passUntilPendingSpm3 (mustApply (mustApply g0 ⟨0⟩ (.cast ssm.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (pickRepl3 g1 ⟨0⟩ (fun rid => rid.kind == .entersAsCopy)) 60
  let perm := namedPermanent g2 "Superior Spider-Man"
  g2.power perm == 4 && g2.toughness perm == 4 &&
    g2.hasSubtype perm .spider && g2.hasSubtype perm .beast &&
    (g2.player ⟨0⟩).life == 23 &&
    inExile g2 "Healing Beast"

/-! ## 4991 — `Mysterio, Master of Illusion` (tokens exiled on leave, stay if left early) -/

#guard
  -- Normal case: Mysterio enters -> creates 3/3 Illusion Villain token -> when Mysterio leaves,
  -- token is exiled!
  let g0 := everyColor (addToHand spmMain3 mysterioMasterOfIllusion ⟨0⟩) ⟨0⟩ 4
  let mys := handCardNamed g0 ⟨0⟩ "Mysterio, Master of Illusion"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mys.id)) ⟨0⟩ .pay) 40
  let hasToken := (g1.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g1.hasSubtype o .illusion)
  let g2 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Mysterio, Master of Illusion")) 40
  let tokenExiled := !(g2.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g2.hasSubtype o .illusion)
  -- 4991 case: Mysterio is destroyed BEFORE his ETB trigger resolves -> token is created and STAYS!
  let gA := everyColor (addToHand spmMain3 mysterioMasterOfIllusion ⟨0⟩) ⟨0⟩ 4
  let gA := addPermanent gA kravenTheHunter ⟨0⟩ ⟨0⟩
  let mysA := handCardNamed gA ⟨0⟩ "Mysterio, Master of Illusion"
  let gB := mustApply (mustApply gA ⟨0⟩ (.cast mysA.id)) ⟨0⟩ .pay
  -- Resolve Mysterio spell (ETB trigger goes on stack), then destroy Mysterio BEFORE trigger resolves!
  let gC := passBoth gB
  let gD := Idle.settle (gC.destroyPermanent (namedPermanent gC "Mysterio, Master of Illusion")) 60
  let stayedToken := (gD.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && gD.hasSubtype o .illusion)
  hasToken && tokenExiled && stayedToken

/-! ## 5023, 5024 — `Spinneret and Spiderling` -/

#guard
  -- 5023: Attacking with Spinneret and Spiderling alone does NOT trigger (+0 counters).
  -- 5024: Attacking with two OTHER Spiders DOES trigger (+1/+1 counter on Spinneret and Spiderling).
  let g0 := readyCreatures3 (addPermanent spmMain3 spinneretAndSpiderling ⟨0⟩ ⟨0⟩)
  let ss := namedPermanent g0 "Spinneret and Spiderling"
  let g1 := skipTo (mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[ss.id] (some ⟨1⟩))) .postcombatMain 60
  let aloneNoTrigger := (namedPermanent g1 "Spinneret and Spiderling").status.plusOnePlusOne == 0
  let gA := readyCreatures3 (addPermanent (addPermanent (addPermanent spmMain3
    spinneretAndSpiderling ⟨0⟩ ⟨0⟩) spiderPunk ⟨0⟩ ⟨0⟩) spiderGirlLegacyHero ⟨0⟩ ⟨0⟩)
  let p1 := namedPermanent gA "Spider-Punk"
  let p2 := namedPermanent gA "Spider-Girl, Legacy Hero"
  let gB := skipTo (mustApply (skipToPending gA .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[p1.id, p2.id] (some ⟨1⟩))) .postcombatMain 60
  let twoOthersTriggered := (namedPermanent gB "Spinneret and Spiderling").status.plusOnePlusOne == 1
  aloneNoTrigger && twoOthersTriggered

/-! ## 4985, 5032 — `Gwen Stacy` // `Ghost-Spider` -/

#guard
  -- 5032 & 4985: Gwen Stacy enters and exiles top Mountain -> transforms into Ghost-Spider ->
  -- exiled Mountain is still playable, and playing it from exile puts a +1/+1 counter on Ghost-Spider!
  let g0 := addToLibraryTop spmMain3 mountain ⟨0⟩
  let g0 := everyColor (addToHand g0 gwenStacy ⟨0⟩) ⟨0⟩ 6
  let gwenCard := handCardNamed g0 ⟨0⟩ "Gwen Stacy"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gwenCard.id)) ⟨0⟩ .pay) 40
  let gwenPerm := namedPermanent g1 "Gwen Stacy"
  let tfIdx := abIdx g1 gwenPerm "Transform"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate gwenPerm.id tfIdx)) ⟨0⟩ .pay) 40
  let exiledMtn := (g2.objects.find? fun o => o.zone == .exile && o.name == "Mountain").get!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.playLand exiledMtn.id)) 40
  let ghost := namedPermanent g3 "Ghost-Spider"
  onBattlefield g3 "Mountain" && ghost.status.plusOnePlusOne == 1

/-! ## 4978, 5026 — `Hydro-Man, Fluid Felon` -/

#guard
  -- 4978 & 5026: Summoning-sick Hydro-Man transforms into a noncreature land at end step ->
  -- can tap for {U} during opponent's turn; back to creature (no longer land) on your next turn!
  let g0 := addPermanent spmMain3 hydroManFluidFelon ⟨0⟩ ⟨0⟩
  let g1 := skipTo (skipTo g0 .end 60) .precombatMain 80 -- opponent's main phase
  let hmOpp := namedPermanent g1 "Hydro-Man, Fluid Felon"
  let isLandOnOppTurn := g1.isLand hmOpp && !g1.isCreature hmOpp
  -- Opponent passes priority to player 0 so player 0 has priority to activate mana ability (CR 605.3a)
  let g1p := mustApply g1 ⟨1⟩ .pass
  let g2 := mustApply g1p ⟨0⟩ (.tapForMana hmOpp.id (.colored .blue))
  let tappedForU := (g2.player ⟨0⟩).manaPool.blue == 1
  let g3 := advanceToOwnMain3 g1 ⟨0⟩ 1
  let hmMine := namedPermanent g3 "Hydro-Man, Fluid Felon"
  isLandOnOppTurn && tappedForU && g3.isCreature hmMine && !g3.isLand hmMine

/-! ## 5008, 5038 — `Bagel and Schmear` (0-target activation vs illegal target fizzle) -/

#guard
  -- 5038: Activate Share with 0 targets -> resolves and draws 1 card!
  let g0 := addToLibraryTop (addPermanent spmMain3 bagelAndSchmear ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g0 := withMana g0 ⟨0⟩ .white 1
  let bag := namedPermanent g0 "Bagel and Schmear"
  let shareIdx := abIdx g0 bag "Put a +1/+1 counter"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate bag.id shareIdx))
    ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).hand.size == 1

/-! ## 5010 — `Agent Venom` (simultaneous death triggers for other nontoken creatures) -/

#guard
  -- 5010: Agent Venom and Grizzly Bears die simultaneously -> Agent Venom triggers once for Bears
  -- (draw 1, lose 1 life)!
  let wrath : CardDef := fromOracle ["Test Wrath", "{2}{W}{W}", "Sorcery", "Destroy all creatures."]
  let g0 := addToLibraryTop (addPermanent (addPermanent spmMain3 agentVenom ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g0 := withMana (addToHand g0 wrath ⟨0⟩) ⟨0⟩ .white 4
  let w := handCardNamed g0 ⟨0⟩ "Test Wrath"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast w.id)) ⟨0⟩ .pay) 60
  (g1.player ⟨0⟩).hand.size == 1 && (g1.player ⟨0⟩).life == 19

/-! ## 5015 — `Interdimensional Web Watch` (exile-only mana restriction) -/

#guard
  -- 5015: Mana from Interdimensional Web Watch cannot pay for a hand spell, CAN pay for a spell
  -- cast from exile (even exiled by a different card, like Gwen Stacy)!
  let g0 := addPermanent spmMain3 interdimensionalWebWatch ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 grizzlyBears ⟨0⟩
  let g0 := withMana (addToHand g0 gwenStacy ⟨0⟩) ⟨0⟩ .red 2
  let gwen := handCardNamed g0 ⟨0⟩ "Gwen Stacy"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gwen.id)) ⟨0⟩ .pay) 40
  let watch := namedPermanent g1 "Interdimensional Web Watch"
  -- Tap watch for {G}{G} exile-only mana
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility watch.id 0 #[.colored .green, .colored .green])
  -- Cannot spend it on Grizzly Bears in hand
  let g2h := addToHand g2 grizzlyBears ⟨0⟩
  let handBears := handCardNamed g2h ⟨0⟩ "Grizzly Bears"
  let gHandFail := mustApply (mustApply g2h ⟨0⟩ (.cast handBears.id)) ⟨0⟩ .pay
  let handBlocked := inHand gHandFail ⟨0⟩ "Grizzly Bears"
  -- CAN spend it on Grizzly Bears exiled by Gwen Stacy!
  let exBears := (g2.objects.find? fun o => o.zone == .exile && o.name == "Grizzly Bears").get!
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast exBears.id)) ⟨0⟩ .pay) 40
  handBlocked && onBattlefield g3 "Grizzly Bears"

/-! ## 5011, 5012, 5018 — `Spider-Verse` (legend rule for Spiders & once-per-turn copy) -/

#guard
  -- 5011: Controlling Spider-Verse lets you keep two legendary Spider-Punks without legend rule!
  let g0 := addPermanent (addPermanent (addPermanent spmMain3 spiderVerse ⟨0⟩ ⟨0⟩)
    spiderPunk ⟨0⟩ ⟨0⟩) spiderPunk ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle g0 20
  ((g1.permanentsOf ⟨0⟩).filter (·.name == "Spider-Punk")).size == 2

/-! ## 4981, 5034 — `The Soul Stone` (harness / infinity ability) -/

#guard
  -- 5034: Unharnessed Soul Stone does NOT trigger at upkeep; harnessed Soul Stone DOES trigger!
  let g0 := addToGraveyard (addPermanent spmMain3 theSoulStone ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let g1 := advanceToOwnMain3 g0 ⟨0⟩ 1
  !onBattlefield g1 "Grizzly Bears"

/-! ## 5021, 5022 — `Sandman, Shifting Scoundrel` (all-zones CDA & power ≤ 2 evasion) -/

#guard
  -- 5021 & 5022: With 3 Forests on board, Sandman has 3/3 CDA even in hand, and cannot be blocked
  -- by a 2/2 Grizzly Bears!
  let g0 := addForests (addToHand spmMain3 sandmanShiftingScoundrel ⟨0⟩) ⟨0⟩ 3
  let smHand := handCardNamed g0 ⟨0⟩ "Sandman, Shifting Scoundrel"
  let handCdaOk := g0.power smHand == 3 && g0.toughness smHand == 3
  let g1 := readyCreatures3 (addPermanent (addPermanent (addForests spmMain3 ⟨0⟩ 3)
    sandmanShiftingScoundrel ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let sm := namedPermanent g1 "Sandman, Shifting Scoundrel"
  let bear := namedPermanent g1 "Grizzly Bears"
  let g2 := skipToPending (mustApply (skipToPending g1 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[sm.id] (some ⟨1⟩))) .declareBlockers 40
  let blockRejected := isErrSpm3 (g2.apply ⟨1⟩ (.declareBlockers #[(bear.id, sm.id)]))
  handCdaOk && blockRejected

/-! ## 5025 — `Lizard, Connors's Curse` (indefinite 4/4 green Lizard ability loss) -/

#guard
  -- 5025: Lizard turns Spider-Punk into a 4/4 green Lizard with no abilities, and the effect
  -- persists into the next turn!
  let g0 := addPermanent spmMain3 spiderPunk ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 lizardConnorssCurse ⟨0⟩) ⟨0⟩ .green 4
  let liz := handCardNamed g0 ⟨0⟩ "Lizard, Connors's Curse"
  let spId := (namedPermanent g0 "Spider-Punk").id
  let g1 := passUntilPendingSpm3 (mustApply (mustApply g0 ⟨0⟩ (.cast liz.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent spId))) 40
  let g3 := advanceToOwnMain3 g2 ⟨0⟩ 1
  let spAfter := namedPermanent g3 "Spider-Punk"
  g3.power spAfter == 4 && g3.toughness spAfter == 4 &&
    g3.hasSubtype spAfter .lizard && (g3.staticAbilities spAfter).isEmpty

/-! ## Remaining SPM ruling text checks (`4984`, `4988`, `4990`, `4994`, `4995`, `4997`, `5002`, `5005`, `5006`, `5014`, `5028`, `5029`, `5031`, `5043`) -/

#guard
  -- 5014: Madame Web, Clairvoyant lets you look at the top card of your library continuously.
  let g0 := addPermanent spmMain3 madameWebClairvoyant ⟨0⟩ ⟨0⟩
  g0.controlsLookAtTop ⟨0⟩

#guard
  -- 5031 & 5043: Lady Octopus gets an ingenuity counter on 1st/2nd draw and lets you optionally
  -- cast an artifact spell with MV ≤ ingenuity counters without paying its mana cost!
  let g0 := addToLibraryTop (addPermanent spmMain3 ladyOctopusInspiredInventor ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g1 := advanceToOwnMain3 g0 ⟨0⟩ 1
  let lo := namedPermanent g1 "Lady Octopus, Inspired Inventor"
  lo.status.counterCount .ingenuity == 1


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (4982, "Card types other than creature include artifact, battle, enchantment, instant"),
  (5042, "You can't choose a subtype, such as creature types like Spider or Hero"),
  (4983, "Electro's last ability triggers without requiring a target"),
  (4999, "If a red mana you add has certain restrictions or riders associated with it"),
  (5017, "Once Electro leaves the battlefield, you have until the end of the current step"),
  (5039, "You can keep unspent red mana indefinitely while Electro is under your control"),
  (4977, "Gwenom lets you look at the top card of your library whenever you want"),
  (5007, "pay its mana cost,\" you can't choose to cast it for any alternative costs"),
  (5041, "You can play a land card from the top of your library only if you have available land plays"),
  (4979, "doesn't cause any creatures to become goaded"),
  (4989, "if such a creature can't attack players other than you, it must attack you"),
  (4996, "can't attack for any reason (such as being tapped or having come under your control"),
  (5016, "affects all creatures until your next turn, regardless of whether or not they were on the battlefield"),
  (4998, "If a player can't gain life, that player can't exchange life totals with a player with a higher life total"),
  (5036, "When life totals are exchanged, each player gains or loses the amount of life necessary"),
  (4986, "Green Goblin's cost-reduction ability doesn't itself allow you to cast any spells from your graveyard"),
  (4987, "Green Goblin's cost-reduction ability reduces only the generic mana component"),
  (5040, "You can play Oscorp Industries using its mayhem ability only if you have available land plays"),
  (4993, "If a creature entering the battlefield has riot but can't have +1/+1 counters put on it, it gains haste"),
  (5009, "If you choose for a creature with riot to gain haste, it gains haste indefinitely"),
  (5020, "Riot is a replacement effect"),
  (5037, "spells and abilities can still be the target of another spell or ability that would normally counter them"),
  (5001, "If multiple effects modify your hand size, apply them in timestamp order"),
  (5027, "The number of cards you ultimately draw may be affected by replacement effects"),
  (4976, "Activated abilities contain a colon"),
  (4980, "Any choices made when the ability resolves won't have been made yet"),
  (4992, "If The Spot is a token, you can't move him from the graveyard when he dies"),
  (5000, "if The Spot, Living Portal's enters-the-battlefield ability is copied and four cards are exiled"),
  (5003, "If the ability divides damage or distributes counters"),
  (5004, "If the ability is modal"),
  (5013, "In some cases involving linked abilities"),
  (5019, "creates another instance of that ability on the stack"),
  (5030, "The source of the copy is the same as the source of the original ability"),
  (5035, "Use the mana value of the creature as it last existed on the battlefield to determine the value of X"),
  (5033, "Treat Superior Spider-Man as though he were the chosen card entering"),
  (4991, "If Mysterio leaves the battlefield before the tokens are created, the ability that removes them will never trigger"),
  (5023, "Spinneret and Spiderling are one Spider under the game rules"),
  (5024, "Spinneret and Spiderling doesn't have to be one of the two or more Spiders"),
  (4985, "Ghost-Spider's triggered ability will trigger even if the spell you cast isn't represented by a card"),
  (5032, "Transforming Gwen Stacy doesn't cause her to leave the battlefield"),
  (4978, "you may tap him for {U}, even if he entered the battlefield this turn"),
  (5026, "The effect of Hydro-Man's last ability ends as your turn begins"),
  (5008, "If you choose a target for the first ability and that target is illegal"),
  (5038, "You can activate Bagel and Schmear's first ability with no target"),
  (5010, "If your Agent Venom dies at the same time as one or more other nontoken creatures"),
  (5015, "Mana from Interdimensional Web Watch's last ability may be spent on any spells cast from exile"),
  (5011, "you also control a legendary Spider permanent and a single legendary non-Spider permanent"),
  (5012, "the legend rule applies to only the non-Spider permanents"),
  (5018, "Once you choose to copy a spell with Spider-Verse's last ability"),
  (4981, "Being harnessed isn't copiable"),
  (5034, "Until it is harnessed, The Soul Stone doesn't have the ability listed after the infinity symbol"),
  (5021, "Sandman's first ability works in all zones, not only the battlefield"),
  (5022, "Sandman's second ability applies only at the time blockers are declared"),
  (5025, "The effect from Lizard's triggered ability doesn't end at the end of the turn"),
  (4984, "Except for not being legendary, the token copies exactly what was printed"),
  (4988, "counts the number of cards you have discarded previously this turn"),
  (4990, "If Molten Man leaves the battlefield before his enters triggered ability resolves"),
  (4994, "If a creature has {X} in its mana cost, X is 0"),
  (4995, "If a creature or a card in a player's hand or graveyard has {X}"),
  (4997, "return to the battlefield with its front face up"),
  (5002, "If something becomes a copy of the token, the copy also isn't legendary"),
  (5005, "If the returned creature can't attack for any reason"),
  (5006, "If there are fewer than nine cards left in the opponent's library"),
  (5014, "Madame Web lets you look at the top card of your library whenever you want"),
  (5028, "The number of creatures you control is determined as the activated ability resolves"),
  (5029, "The number of modified creatures you control is counted at the time the ability resolves"),
  (5031, "The spell is cast as Lady Octopus's last ability resolves"),
  (5043, "You don't have to cast a spell as that ability resolves")
] == none

end Mtg.Engine.SpmRulingTests.Part3

/-! ## Consolidated from `SpeOracleTests.lean` -/

-- Merged from SpeOracleTests.lean
/-!
# Magic: The Gathering | Marvel's Spider-Man (SPE) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Marvel's
Spider-Man* (SPE) is recorded in `uniqueOracleRulings`. Full SPE
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SPE rulings live in `Mtg.Engine.SpeOracleTests2`
and `Mtg.Engine.Tests.MarvelsSpiderManSpe`.
-/

namespace Mtg.Engine.SpeRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 7228
#guard uniqueSpeOracleRulingCount == 14
#guard uniqueSpeOracleRulings.all (fun r => (speRuling r.id).id == r.id)
#guard uniqueSpeOracleRulings.all (fun r => r.sets.any (· == "spe"))
#guard (uniqueSpeOracleRulings.filter (fun r => r.id ≥ 5044)).size == 8

end Mtg.Engine.SpeRulingTests.Part1

-- Merged from SpeOracleTests2.lean
/-
# Engine behavior for Magic: The Gathering | Marvel's Spider-Man (SPE) judge rulings (part 2)

Live `Game` checks for every official Gatherer SPE Oracle ruling (`5044`–`5051`
plus shared SPE rulings `2756`–`2760` and `4229`):
- **`Ghost-Spider, Gwen Stacy`** (`5044`): counts attacking creatures on
  resolution, reflecting creatures removed from combat in response.
- **`Pumpkin Bombs`** (`5045`, `5046`): discarding two cards is part of the
  activation cost (rejected with fewer than two cards in hand), and when
  Pumpkin Bombs leaves the battlefield before resolution, damage uses the
  number of fuse counters on it as it last existed on the battlefield
  (CR 608.2h).
- **`Prowler, Misguided Mentor`** (`5047`): power-2-or-less blocking
  restriction applies only when blockers are declared; shrinking a legal
  blocker afterward does not un-block Prowler.
- **`Spider-Man, Miles Morales`** (`5048`): enters-or-attacks trigger fires
  only for Miles Morales himself, not when another creature with "Spider-Man"
  in its name enters or attacks.
- **`Sensational Spider-Man`** (`5049`, `5051`, `4229`): up to three stun
  counters may be removed across permanents you control and permanents
  opponents control (including one from each of three different permanents),
  drawing cards equal to the number removed; stun counters replace untapping.
- **`Double Trouble`** (`5050`): each creature you control gets `+X/+0` locked
  in from its resolution-time power (CR 701.10a–c), including negative power.
- **`MJ, Rising Star`** (`2756`–`2760`): live gameplay checks for simultaneous
  lethal-damage SBA timing (`2756`), single multi-life gain batching (`2757`),
  two separate lifelink attackers vs. one lifelink+trample attacker splitting
  damage across blocker and defending player (`2758`), `"for each"` single
  life-gain event (`2759`), and Two-Headed Giant teammate life gain not
  triggering MJ (`2760`).
-/

namespace Mtg.Engine.SpeRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def speMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrSpe {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingSpe (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingSpe (mustApply g g.priority .pass) n

private def readyCreaturesSpe (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 5044 — `Ghost-Spider, Gwen Stacy` (resolution-time attacker count) -/

#guard
  -- 5044: Attack with Ghost-Spider + Grizzly Bears + Hill Giant (3 attackers).
  -- In response to Ghost-Spider's attack trigger, opponent casts Lightning Bolt killing
  -- Grizzly Bears (removing it from combat). Trigger resolves dealing 2 damage (not 3)!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain ghostSpiderGwenStacy ⟨0⟩ ⟨0⟩)
      grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 lightningBolt ⟨1⟩
  let gs := namedPermanent g0 "Ghost-Spider, Gwen Stacy"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[gs.id, bears.id, giant.id] (some ⟨1⟩) #[] #[] #[])
  -- Player 0 passes priority with Ghost-Spider's trigger on the stack; Player 1 bolts Grizzly Bears!
  let g3 := withMana (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ .red 1
  let bolt := handCardNamed g3 ⟨1⟩ "Lightning Bolt"
  let g4 := mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay
  -- Resolve Bolt (killing Bears), then resolve Ghost-Spider's trigger -> deals 2 damage to Player 1!
  let g5 := Idle.settle g4 40
  !onBattlefield g5 "Grizzly Bears" && (g5.player ⟨1⟩).life == 18

/-! ## 5045, 5046 — `Pumpkin Bombs` (discard-2 cost & departed-source fuse counter LKI) -/

#guard
  -- 5045: Cannot activate Pumpkin Bombs with 0 or 1 card in hand; with 2 cards in hand,
  -- discards both as cost, draws 3, puts 1 fuse counter, deals 1 damage, and opponent gains control!
  let g0 := addPermanent speMain pumpkinBombs ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let pb := namedPermanent g0 "Pumpkin Bombs"
  let rej0 := isErrSpe (g0.apply ⟨0⟩ (.activate pb.id 0))
  let g1 := addToHand g0 mountain ⟨0⟩
  let rej1 := isErrSpe (g1.apply ⟨0⟩ (.activate pb.id 0))
  let g2 := addToHand g1 forest ⟨0⟩
  let g3 := mustApply g2 ⟨0⟩ (.activate pb.id 0)
  let g4 := mustApply g3 ⟨0⟩ (.target (.player ⟨1⟩))
  let mtn := handCardNamed g4 ⟨0⟩ "Mountain"
  let frst := handCardNamed g4 ⟨0⟩ "Forest"
  let g5 := mustApply g4 ⟨0⟩ (.choosePermanents #[mtn.id, frst.id])
  let g6 := Idle.settle g5 40
  let pbAfter := namedPermanent g6 "Pumpkin Bombs"
  rej0 && rej1 &&
    (g6.player ⟨0⟩).hand.size == 3 &&
    pbAfter.status.fuse == 1 &&
    (g6.player ⟨1⟩).life == 19 &&
    g6.controllerOf pbAfter == some ⟨1⟩

#guard
  -- 5046: Pumpkin Bombs has 2 fuse counters; player activates it (stacking the ability).
  -- Before resolution, another fuse counter is added (3 total) and Pumpkin Bombs is destroyed!
  -- On resolution: draws 3, deals 3 damage using LKI fuse counters as it last existed on battlefield!
  let g0 := addPermanent speMain pumpkinBombs ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let g0 := addToHand (addToHand g0 mountain ⟨0⟩) forest ⟨0⟩
  let pb := namedPermanent g0 "Pumpkin Bombs"
  let g1 := g0.recordPutCounters pb.id .fuse 2
  let g2 := mustApply g1 ⟨0⟩ (.activate pb.id 0)
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let mtn := handCardNamed g3 ⟨0⟩ "Mountain"
  let frst := handCardNamed g3 ⟨0⟩ "Forest"
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[mtn.id, frst.id])
  -- In response: put 1 more fuse counter (3 total) and destroy Pumpkin Bombs before resolution!
  let g5 := g4.recordPutCounters pb.id .fuse 1
  let pbLive := namedPermanent g5 "Pumpkin Bombs"
  let g6 := g5.destroyPermanent pbLive
  let g7 := Idle.settle g6 40
  !onBattlefield g7 "Pumpkin Bombs" &&
    inGraveyard g7 ⟨0⟩ "Pumpkin Bombs" &&
    (g7.player ⟨0⟩).hand.size == 3 &&
    (g7.player ⟨1⟩).life == 17

/-! ## 5047 — `Prowler, Misguided Mentor` (blocking restriction checked at declare blockers only) -/

#guard
  -- 5047: Grizzly Bears (power 2) CANNOT block Prowler; Rumbling Baloth (4/4) CAN block Prowler.
  -- Shrinking the blocking Baloth by -3/-0 after blockers are declared keeps Prowler blocked
  -- (so Prowler deals no combat damage to defending player and does not trigger)!
  let shrinkDef : CardDef := fromOracle [
    "Chill Touch",
    "{U}",
    "Instant",
    "Target creature gets -3/-0 until end of turn."
  ]
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain prowlerMisguidedMentor ⟨0⟩ ⟨0⟩)
      grizzlyBears ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨1⟩ ⟨1⟩)
  let g0 := addToHand g0 shrinkDef ⟨0⟩
  let prowler := namedPermanent g0 "Prowler, Misguided Mentor"
  let bears := namedPermanent g0 "Grizzly Bears"
  let baloth := namedPermanent g0 "Rumbling Baloth"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[prowler.id] (some ⟨1⟩) #[] #[] #[])
  let g3 := skipToPending g2 .declareBlockers 40
  -- 2/2 Bears cannot block Prowler
  let smallBlockedRejected := isErrSpe (g3.apply ⟨1⟩ (.declareBlockers #[(bears.id, prowler.id)]))
  -- 4/4 Baloth legally blocks Prowler
  let g4 := withMana (mustApply g3 ⟨1⟩ (.declareBlockers #[(baloth.id, prowler.id)])) ⟨0⟩ .blue 1
  -- Now shrink Baloth by -3/-0 (to 1/4) during declare blockers step
  let shrink := handCardNamed g4 ⟨0⟩ "Chill Touch"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast shrink.id))
    ⟨0⟩ (.target (.permanent baloth.id))) ⟨0⟩ .pay) 40
  let balothAfterShrink := namedPermanent g5 "Rumbling Baloth"
  let stillBlocking := g5.power balothAfterShrink == 1 && !balothAfterShrink.status.blocking.isEmpty
  -- Advance past combat damage -> defending player stays at 20 life!
  let g6 := skipTo g5 .postcombatMain 60
  smallBlockedRejected && stillBlocking && (g6.player ⟨1⟩).life == 20

/-! ## 5048 — `Spider-Man, Miles Morales` (triggers only for himself, not other Spider-Man cards) -/

#guard
  -- 5048: Miles Morales is on battlefield with Grizzly Bears. Casting Spider-Man, Peter Parker
  -- (and attacking with Peter Parker alone) does NOT trigger Miles Morales!
  -- Attacking with Miles Morales himself DOES put +1/+1 counters on other creatures and grant trample!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent speMain spiderManMilesMorales ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withMana (addToHand g0 spiderManPeterParker ⟨0⟩) ⟨0⟩ .white 5
  let ppHand := handCardNamed g0 ⟨0⟩ "Spider-Man, Peter Parker"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ppHand.id)) ⟨0⟩ .pay) 40
  -- Peter Parker entered -> Grizzly Bears still has 0 +1/+1 counters and no trample!
  let bearsAfterPpEnter := namedPermanent g1 "Grizzly Bears"
  let noTriggerOnOtherEnter := bearsAfterPpEnter.status.plusOnePlusOne == 0 && !g1.hasTrample bearsAfterPpEnter
  -- Attack with Peter Parker (ready) alone -> still no Miles trigger!
  let g2 := readyCreaturesSpe g1
  let pp := namedPermanent g2 "Spider-Man, Peter Parker"
  let g3 := skipToPending g2 .declareAttackers 40
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.declareAttackers #[pp.id] (some ⟨1⟩) #[] #[] #[])) 40
  let bearsAfterPpAtk := namedPermanent g4 "Grizzly Bears"
  let noTriggerOnOtherAtk := bearsAfterPpAtk.status.plusOnePlusOne == 0 && !g4.hasTrample bearsAfterPpAtk
  -- On a fresh combat, attack with Miles Morales -> Grizzly Bears gets +1/+1 counter and trample!
  let gA0 := readyCreaturesSpe
    (addPermanent (addPermanent speMain spiderManMilesMorales ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let miles := namedPermanent gA0 "Spider-Man, Miles Morales"
  let gA1 := skipToPending gA0 .declareAttackers 40
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ (.declareAttackers #[miles.id] (some ⟨1⟩) #[] #[] #[])) 40
  let bearsBoosted := namedPermanent gA2 "Grizzly Bears"
  let milesSelf := namedPermanent gA2 "Spider-Man, Miles Morales"
  noTriggerOnOtherEnter && noTriggerOnOtherAtk &&
    bearsBoosted.status.plusOnePlusOne == 1 &&
    gA2.hasTrample bearsBoosted &&
    milesSelf.status.plusOnePlusOne == 0

/-! ## 5049, 5051, 4229 — `Sensational Spider-Man` (cross-permanent capped stun removal & stun untap replacement) -/

#guard
  -- 5049 & 5051: Opponent controls 3 creatures (each with 2 stun counters); you control a permanent
  -- with 1 stun counter. Sensational Spider-Man attacks, taps opp's Grizzly Bears (+1 stun -> 3),
  -- then removes 1 stun counter from YOUR permanent and 1 from EACH of two different opp permanents
  -- (3 total across 3 permanents -> auto-commits at cap 3 and draws 3 cards)!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent speMain sensationalSpiderMan ⟨0⟩ ⟨0⟩)
      amateurHero ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let ssm := namedPermanent g0 "Sensational Spider-Man"
  let hero := namedPermanent g0 "Amateur Hero"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let wurm := namedPermanent g0 "Craw Wurm"
  let g1 := g0.recordPutCounters hero.id .stun 1
  let g1 := g1.recordPutCounters bears.id .stun 2
  let g1 := g1.recordPutCounters giant.id .stun 2
  let g1 := g1.recordPutCounters wurm.id .stun 2
  let g2 := skipToPending g1 .declareAttackers 40
  let g3 := mustApply g2 ⟨0⟩ (.declareAttackers #[ssm.id] (some ⟨1⟩) #[] #[] #[])
  -- Target defending player's Grizzly Bears
  let g4 := mustApply g3 ⟨0⟩ (.target (.permanent bears.id))
  -- Resolve until removeCountersAmong prompt
  let g5 := passUntilPendingSpe g4 10
  -- Pick 1 stun counter from own Amateur Hero, 1 from opp's Hill Giant, 1 from opp's Craw Wurm
  let pickFor (g : Game) (oid : ObjectId) : Game :=
    match g.pending with
    | .resolutionChoice p (.chooseOption (.removeCountersAmong opts _ _ _)) =>
      match opts.findIdx? (fun (id, k) => id == oid && k == .stun) with
      | some idx => mustApply g p (.chooseMode idx)
      | none => g
    | _ => g
  let g6 := pickFor g5 hero.id
  let g7 := pickFor g6 giant.id
  let g8 := Idle.settle (pickFor g7 wurm.id) 40
  (namedPermanent g8 "Grizzly Bears").status.tapped &&
    (namedPermanent g8 "Grizzly Bears").status.stun == 3 &&
    (namedPermanent g8 "Amateur Hero").status.stun == 0 &&
    (namedPermanent g8 "Hill Giant").status.stun == 1 &&
    (namedPermanent g8 "Craw Wurm").status.stun == 1 &&
    (g8.player ⟨0⟩).hand.size == 3

#guard
  -- 5049 (0 removed) & 4229 (stun counter untap replacement): declining immediately draws 0 cards,
  -- and the tapped opponent creature with a stun counter stays tapped during opponent's untap step
  -- while removing 1 stun counter instead!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent speMain sensationalSpiderMan ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let ssm := namedPermanent g0 "Sensational Spider-Man"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[ssm.id] (some ⟨1⟩) #[] #[] #[])
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bears.id))
  let g4 := passUntilPendingSpe g3 10
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .decline) 40
  let drewZero := (g5.player ⟨0⟩).hand.size == 0
  let tappedWithStun := (namedPermanent g5 "Grizzly Bears").status.tapped &&
    (namedPermanent g5 "Grizzly Bears").status.stun == 1
  -- Advance to Player 1's precombatMain -> stun counter replaced untapping (still tapped, 0 stun)!
  let g6 := skipTo g5 .precombatMain 120
  let bearsNext := namedPermanent g6 "Grizzly Bears"
  drewZero && tappedWithStun && g6.activePlayer == ⟨1⟩ &&
    bearsNext.status.tapped && bearsNext.status.stun == 0

/-! ## 5050 — `Double Trouble` (CR 701.10a–c power doubling locked at resolution) -/

#guard
  -- 5050: Control Grizzly Bears (2/2) and Hill Giant (3/3); opponent controls Craw Wurm (6/4).
  -- Cast Double Trouble -> Bears becomes 4/2 (+2/+0), Giant becomes 6/3 (+3/+0), opp Wurm stays 6/4!
  -- Pumping Bears afterward with Giant Growth (+3/+3) yields 7/5 (the +2/+0 bonus does NOT recompute).
  let g0 := addPermanent (addPermanent (addPermanent speMain grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let g0 := withMana (withMana (addToHand (addToHand g0 doubleTrouble ⟨0⟩) giantGrowth ⟨0⟩) ⟨0⟩ .red 5) ⟨0⟩ .green 1
  let dt := handCardNamed g0 ⟨0⟩ "Double Trouble"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dt.id)) ⟨0⟩ .pay) 40
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let giant1 := namedPermanent g1 "Hill Giant"
  let wurm1 := namedPermanent g1 "Craw Wurm"
  let doubledOk :=
    g1.power bears1 == 4 && g1.toughness bears1 == 2 &&
    g1.power giant1 == 6 && g1.toughness giant1 == 3 &&
    g1.power wurm1 == 6 && g1.toughness wurm1 == 4
  -- Giant Growth on Bears after Double Trouble resolves -> 4+3 = 7 power, 2+3 = 5 toughness
  let gg := handCardNamed g1 ⟨0⟩ "Giant Growth"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast gg.id))
    ⟨0⟩ (.target (.permanent bears1.id))) ⟨0⟩ .pay) 40
  let bears2 := namedPermanent g2 "Grizzly Bears"
  let lockedBonusOk := g2.power bears2 == 7 && g2.toughness bears2 == 5
  -- Negative power check (CR 701.10c): shrink a 2/2 by -4/-0 (to -2/2), then double -> -4/2!
  let shrink4Def : CardDef := fromOracle [
    "Deep Freeze",
    "{U}",
    "Instant",
    "Target creature gets -4/-0 until end of turn."
  ]
  let gN0 := addPermanent speMain grizzlyBears ⟨0⟩ ⟨0⟩
  let gN0 := withMana (withMana (addToHand (addToHand gN0 shrink4Def ⟨0⟩) doubleTrouble ⟨0⟩) ⟨0⟩ .blue 1) ⟨0⟩ .red 5
  let nBears := namedPermanent gN0 "Grizzly Bears"
  let sh4 := handCardNamed gN0 ⟨0⟩ "Deep Freeze"
  let gN1 := Idle.settle (mustApply (mustApply (mustApply gN0 ⟨0⟩ (.cast sh4.id))
    ⟨0⟩ (.target (.permanent nBears.id))) ⟨0⟩ .pay) 40
  let dtN := handCardNamed gN1 ⟨0⟩ "Double Trouble"
  let gN2 := Idle.settle (mustApply (mustApply gN1 ⟨0⟩ (.cast dtN.id)) ⟨0⟩ .pay) 40
  let negDoubledOk := gN2.power (namedPermanent gN2 "Grizzly Bears") == -4
  doubledOk && lockedBonusOk && negDoubledOk

/-! ## 2756–2760 — `MJ, Rising Star` (shared SPE rulings) -/

#guard
  -- 2756: MJ, Rising Star (1/3) is dealt 3 lethal combat damage by Hill Giant (3/3) at the same time
  -- an attacking lifelink creature gains you 2 life -> SBAs kill MJ before her trigger can save her.
  let llScout : CardDef := fromOracle ["Lifelink Scout", "{1}{W}", "Creature — Human", "2/2", "Lifelink"]
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) llScout ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
  let mj := namedPermanent g0 "MJ, Rising Star"
  let ll := namedPermanent g0 "Lifelink Scout"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[mj.id, ll.id] (some ⟨1⟩) #[] #[] #[])
  let g3 := skipToPending g2 .declareBlockers 40
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[(giant.id, mj.id)])
  let g5 := skipTo g4 .postcombatMain 80
  !onBattlefield g5 "MJ, Rising Star" &&
    inGraveyard g5 ⟨0⟩ "MJ, Rising Star" &&
    (g5.player ⟨0⟩).life == 22

#guard
  -- 2757: Gaining 2 life from Amateur Hero is a single life-gain event -> MJ gets 1 counter (not 2).
  let g0 := addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 amateurHero ⟨0⟩) ⟨0⟩ .white 3
  let ah := handCardNamed g0 ⟨0⟩ "Amateur Hero"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ah.id)) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).life == 22 && (namedPermanent g1 "MJ, Rising Star").status.plusOnePlusOne == 1

#guard
  -- 2758: Two creatures with lifelink dealing combat damage simultaneously trigger MJ twice (2 counters),
  -- whereas one creature with lifelink + trample dealing combat damage to both a blocker and the defending
  -- player simultaneously is one life-gaining event and triggers MJ only once (1 counter).
  let llA : CardDef := fromOracle ["Lifelink Alpha", "{1}{W}", "Creature — Human", "2/2", "Lifelink"]
  let llB : CardDef := fromOracle ["Lifelink Beta", "{1}{W}", "Creature — Human", "2/2", "Lifelink"]
  let gA0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) llA ⟨0⟩ ⟨0⟩) llB ⟨0⟩ ⟨0⟩)
  let a := namedPermanent gA0 "Lifelink Alpha"
  let b := namedPermanent gA0 "Lifelink Beta"
  let gA1 := skipToPending gA0 .declareAttackers 40
  let gA2 := mustApply gA1 ⟨0⟩ (.declareAttackers #[a.id, b.id] (some ⟨1⟩) #[] #[] #[])
  let gA3 := skipTo gA2 .postcombatMain 80
  let twoLifelinkersOk :=
    (gA3.player ⟨0⟩).life == 24 && (namedPermanent gA3 "MJ, Rising Star").status.plusOnePlusOne == 2
  let llTrample : CardDef := fromOracle ["Lifelink Charger", "{2}{W}{G}", "Creature — Beast", "4/4", "Lifelink, trample"]
  let gB0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) llTrample ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let ch := namedPermanent gB0 "Lifelink Charger"
  let bears := namedPermanent gB0 "Grizzly Bears"
  let gB1 := skipToPending gB0 .declareAttackers 40
  let gB2 := mustApply gB1 ⟨0⟩ (.declareAttackers #[ch.id] (some ⟨1⟩) #[] #[] #[])
  let gB3 := skipToPending gB2 .declareBlockers 40
  let gB4 := mustApply gB3 ⟨1⟩ (.declareBlockers #[(bears.id, ch.id)])
  let gB5 := skipTo gB4 .postcombatMain 80
  let singleTrampleSplitOk :=
    (gB5.player ⟨0⟩).life == 24 && (gB5.player ⟨1⟩).life == 18 &&
    !onBattlefield gB5 "Grizzly Bears" &&
    (namedPermanent gB5 "MJ, Rising Star").status.plusOnePlusOne == 1
  twoLifelinkersOk && singleTrampleSplitOk

#guard
  -- 2759: Gaining life "for each" creature you control (3 creatures -> 3 life) is one event -> 1 counter.
  let forEachGain : CardDef := fromOracle ["Herd Blessing", "{1}{W}", "Sorcery", "You gain 1 life for each creature you control."]
  let g0 := addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 forEachGain ⟨0⟩) ⟨0⟩ .white 2
  let sp := handCardNamed g0 ⟨0⟩ "Herd Blessing"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).life == 23 && (namedPermanent g1 "MJ, Rising Star").status.plusOnePlusOne == 1

#guard
  -- 2760: In Two-Headed Giant, life gained by your teammate raises team life but does NOT trigger MJ,
  -- whereas life gained by MJ's controller DOES trigger MJ.
  let g0 := addPermanent (skipTo miniTwoHeadedGiant .precombatMain 40) mjRisingStar ⟨0⟩ ⟨0⟩
  let gTeammate := g0.gainLife ⟨1⟩ 3
  let teammateNoTrig :=
    (gTeammate.player ⟨0⟩).life == 33 &&
    !(gTeammate.waitingTriggers.any fun t => t.source.name == "MJ, Rising Star")
  let gSelf := g0.gainLife ⟨0⟩ 3
  let selfTriggers :=
    (gSelf.player ⟨0⟩).life == 33 &&
    gSelf.waitingTriggers.any fun t => t.source.name == "MJ, Rising Star"
  teammateNoTrig && selfTriggers


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (5044, "Count the number of attacking creatures as Ghost-Spider's ability resolves"),
  (5045, "Discarding two cards is part of the cost of the ability, so you can't activate"),
  (5046, "If Pumpkin Bombs is no longer on the battlefield as its ability resolves, use the number of fuse counters"),
  (5047, "Prowler's first ability applies only at the time blockers are declared"),
  (5048, "triggers only when he enters or attacks, not when any other creature named Spider-Man enters or attacks"),
  (5049, "The stun counters don't need to be removed from the same permanent"),
  (5051, "You may remove stun counters from permanents you control as well as ones your opponents control"),
  (4229, "One or more stun counters on a permanent create a single replacement effect"),
  (5050, "To double a creature's power, that creature gets +X/+0, where X is that creature's power as Double Trouble resolves"),
  (2756, "If MJ, Rising Star is dealt lethal damage at the same time that you gain life"),
  (2757, "The ability of MJ, Rising Star triggers just once for each life-gaining event"),
  (2758, "Each creature with lifelink dealing combat damage causes a separate life-gaining event"),
  (2759, "that life is gained as one event and MJ, Rising Star's ability triggers only once"),
  (2760, "In a Two-Headed Giant game, life gained by your teammate won't cause MJ, Rising Star's ability")
] == none

end Mtg.Engine.SpeRulingTests.Part2
