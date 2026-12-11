import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelsSpiderMan
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures

/-!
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

namespace Mtg.Engine.SpmRulingTests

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

end Mtg.Engine.SpmRulingTests
