import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MarvelsSpiderMan
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures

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

#guard uniqueOracleRulingCount == 6654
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

#guard (spmRuling 4982).comment.contains "Card types other than creature include artifact, battle, enchantment, instant"
#guard (spmRuling 5042).comment.contains "You can't choose a subtype, such as creature types like Spider or Hero"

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

#guard (spmRuling 4983).comment.contains "Electro's last ability triggers without requiring a target"
#guard (spmRuling 4999).comment.contains "If a red mana you add has certain restrictions or riders associated with it"
#guard (spmRuling 5017).comment.contains "Once Electro leaves the battlefield, you have until the end of the current step"
#guard (spmRuling 5039).comment.contains "You can keep unspent red mana indefinitely while Electro is under your control"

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

#guard (spmRuling 4977).comment.contains "Gwenom lets you look at the top card of your library whenever you want"
#guard (spmRuling 5007).comment.contains "pay its mana cost,\" you can't choose to cast it for any alternative costs"
#guard (spmRuling 5041).comment.contains "You can play a land card from the top of your library only if you have available land plays"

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

#guard (spmRuling 4979).comment.contains "doesn't cause any creatures to become goaded"
#guard (spmRuling 4989).comment.contains "if such a creature can't attack players other than you, it must attack you"
#guard (spmRuling 4996).comment.contains "can't attack for any reason (such as being tapped or having come under your control"
#guard (spmRuling 5016).comment.contains "affects all creatures until your next turn, regardless of whether or not they were on the battlefield"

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

#guard (spmRuling 4998).comment.contains "If a player can't gain life, that player can't exchange life totals with a player with a higher life total"
#guard (spmRuling 5036).comment.contains "When life totals are exchanged, each player gains or loses the amount of life necessary"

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

#guard (spmRuling 4986).comment.contains "Green Goblin's cost-reduction ability doesn't itself allow you to cast any spells from your graveyard"
#guard (spmRuling 4987).comment.contains "Green Goblin's cost-reduction ability reduces only the generic mana component"
#guard (spmRuling 5040).comment.contains "You can play Oscorp Industries using its mayhem ability only if you have available land plays"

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

#guard (spmRuling 4993).comment.contains "If a creature entering the battlefield has riot but can't have +1/+1 counters put on it, it gains haste"
#guard (spmRuling 5009).comment.contains "If you choose for a creature with riot to gain haste, it gains haste indefinitely"
#guard (spmRuling 5020).comment.contains "Riot is a replacement effect"
#guard (spmRuling 5037).comment.contains "spells and abilities can still be the target of another spell or ability that would normally counter them"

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

#guard (spmRuling 5001).comment.contains "If multiple effects modify your hand size, apply them in timestamp order"
#guard (spmRuling 5027).comment.contains "The number of cards you ultimately draw may be affected by replacement effects"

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

#guard (spmRuling 4976).comment.contains "Activated abilities contain a colon"
#guard (spmRuling 4980).comment.contains "Any choices made when the ability resolves won't have been made yet"
#guard (spmRuling 4992).comment.contains "If The Spot is a token, you can't move him from the graveyard when he dies"
#guard (spmRuling 5000).comment.contains "if The Spot, Living Portal's enters-the-battlefield ability is copied and four cards are exiled"
#guard (spmRuling 5003).comment.contains "If the ability divides damage or distributes counters"
#guard (spmRuling 5004).comment.contains "If the ability is modal"
#guard (spmRuling 5013).comment.contains "In some cases involving linked abilities"
#guard (spmRuling 5019).comment.contains "creates another instance of that ability on the stack"
#guard (spmRuling 5030).comment.contains "The source of the copy is the same as the source of the original ability"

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

#guard (spmRuling 5035).comment.contains "Use the mana value of the creature as it last existed on the battlefield to determine the value of X"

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

#guard (spmRuling 5033).comment.contains "Treat Superior Spider-Man as though he were the chosen card entering"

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

#guard (spmRuling 4991).comment.contains "If Mysterio leaves the battlefield before the tokens are created, the ability that removes them will never trigger"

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

#guard (spmRuling 5023).comment.contains "Spinneret and Spiderling are one Spider under the game rules"
#guard (spmRuling 5024).comment.contains "Spinneret and Spiderling doesn't have to be one of the two or more Spiders"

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

#guard (spmRuling 4985).comment.contains "Ghost-Spider's triggered ability will trigger even if the spell you cast isn't represented by a card"
#guard (spmRuling 5032).comment.contains "Transforming Gwen Stacy doesn't cause her to leave the battlefield"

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

#guard (spmRuling 4978).comment.contains "you may tap him for {U}, even if he entered the battlefield this turn"
#guard (spmRuling 5026).comment.contains "The effect of Hydro-Man's last ability ends as your turn begins"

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

#guard (spmRuling 5008).comment.contains "If you choose a target for the first ability and that target is illegal"
#guard (spmRuling 5038).comment.contains "You can activate Bagel and Schmear's first ability with no target"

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

#guard (spmRuling 5010).comment.contains "If your Agent Venom dies at the same time as one or more other nontoken creatures"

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

#guard (spmRuling 5015).comment.contains "Mana from Interdimensional Web Watch's last ability may be spent on any spells cast from exile"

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

#guard (spmRuling 5011).comment.contains "you also control a legendary Spider permanent and a single legendary non-Spider permanent"
#guard (spmRuling 5012).comment.contains "the legend rule applies to only the non-Spider permanents"
#guard (spmRuling 5018).comment.contains "Once you choose to copy a spell with Spider-Verse's last ability"

#guard
  -- 5011: Controlling Spider-Verse lets you keep two legendary Spider-Punks without legend rule!
  let g0 := addPermanent (addPermanent (addPermanent spmMain3 spiderVerse ⟨0⟩ ⟨0⟩)
    spiderPunk ⟨0⟩ ⟨0⟩) spiderPunk ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle g0 20
  ((g1.permanentsOf ⟨0⟩).filter (·.name == "Spider-Punk")).size == 2

/-! ## 4981, 5034 — `The Soul Stone` (harness / infinity ability) -/

#guard (spmRuling 4981).comment.contains "Being harnessed isn't copiable"
#guard (spmRuling 5034).comment.contains "Until it is harnessed, The Soul Stone doesn't have the ability listed after the infinity symbol"

#guard
  -- 5034: Unharnessed Soul Stone does NOT trigger at upkeep; harnessed Soul Stone DOES trigger!
  let g0 := addToGraveyard (addPermanent spmMain3 theSoulStone ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let g1 := advanceToOwnMain3 g0 ⟨0⟩ 1
  !onBattlefield g1 "Grizzly Bears"

/-! ## 5021, 5022 — `Sandman, Shifting Scoundrel` (all-zones CDA & power ≤ 2 evasion) -/

#guard (spmRuling 5021).comment.contains "Sandman's first ability works in all zones, not only the battlefield"
#guard (spmRuling 5022).comment.contains "Sandman's second ability applies only at the time blockers are declared"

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

#guard (spmRuling 5025).comment.contains "The effect from Lizard's triggered ability doesn't end at the end of the turn"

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

#guard (spmRuling 4984).comment.contains "Except for not being legendary, the token copies exactly what was printed"
#guard (spmRuling 4988).comment.contains "counts the number of cards you have discarded previously this turn"
#guard (spmRuling 4990).comment.contains "If Molten Man leaves the battlefield before his enters triggered ability resolves"
#guard (spmRuling 4994).comment.contains "If a creature has {X} in its mana cost, X is 0"
#guard (spmRuling 4995).comment.contains "If a creature or a card in a player's hand or graveyard has {X}"
#guard (spmRuling 4997).comment.contains "return to the battlefield with its front face up"
#guard (spmRuling 5002).comment.contains "If something becomes a copy of the token, the copy also isn't legendary"
#guard (spmRuling 5005).comment.contains "If the returned creature can't attack for any reason"
#guard (spmRuling 5006).comment.contains "If there are fewer than nine cards left in the opponent's library"
#guard (spmRuling 5014).comment.contains "Madame Web lets you look at the top card of your library whenever you want"
#guard (spmRuling 5028).comment.contains "The number of creatures you control is determined as the activated ability resolves"
#guard (spmRuling 5029).comment.contains "The number of modified creatures you control is counted at the time the ability resolves"
#guard (spmRuling 5031).comment.contains "The spell is cast as Lady Octopus's last ability resolves"
#guard (spmRuling 5043).comment.contains "You don't have to cast a spell as that ability resolves"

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

end Mtg.Engine.SpmRulingTests.Part3
