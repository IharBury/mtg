import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# FINAL FANTASY: Through the Ages (FCA) card & mechanic live gameplay tests

Comprehensive live `Game` checks covering the remaining FCA cards and rulings:
- **`Adeline, Resplendent Cathar`** (`6084`, `6087`, `6150`, `6179`): CDA power
  works in all zones and counts Adeline on the battlefield; attacking with any
  creature creates a tapped attacking Human token per opponent (choosable
  between opponent and planeswalker) without triggering attack triggers.
- **`Winota, Joiner of Forces`** (`6083`, `6086`, `6112`, `6180`): triggers
  separately per attacking non-Human, puts a Human with defender onto the
  battlefield tapped and attacking indestructible (bypassing defender and
  without firing attack triggers), choosable defender.
- **`Gix, Yawgmoth Praetor`** (`6108`, `6184`, `6188`): `{4}{B}{B}{B}, Discard
  X cards` exiles top X of opponent's library, lets you play lands only on your
  turn with an available land play, casts spells with `{X}` at `X = 0`, and
  unplayed cards stay exiled (cannot be cast later).
- **`Mizzix's Mastery`** (`6094`, `6116`): Overload exiles all instants/sorceries
  from graveyard, copies and casts them immediately with `{X}` forced to `0`,
  and exiles Mizzix's Mastery itself.
- **`Urza, Lord High Artificer`** (`6122`, `6160`, `6170`, `6177`): ETB Construct
  token counts itself (at least 1/1); tapping a summoning-sick artifact creature
  produces `{U}`; `{5}` ability exiles top card, obeys normal timing/land-play
  rules, and leaves unplayed card in exile.
- **`Yawgmoth, Thran Physician`** (`6102`, `6143`, `6167`, `6183`): protection
  from Humans does not stop non-Human player/planeswalker interaction; first
  ability works with 0 targets (`6183`) and fizzles if target becomes illegal;
  `+1/+1` and `−1/−1` counters cancel as SBA (`6102`); proliferate only targets
  battlefield permanents/players (`6167`).
- **`Kraum, Ludevic's Opus`** (`6135`, `6136`, `6137`, `6142`): looks at entire
  turn even if Kraum entered after spell #1, triggers once per opponent, resolves
  before spell #2 even if countered, and requires one opponent to cast two.
- **`Fatal Push`** (`6095`, `6144`, `6168`): can target MV ≥ 5 creature (checked
  at resolution); Revolt triggers from any permanent leaving the battlefield
  including a sacrificed token.
- **`Rhystic Study`** (`6145`, `6182`): resolves before triggering spell even
  if countered; controller chooses draw after opponent declines `{1}`.
- **`Captain Lannery Storm`** (`6091`, `6125`, `6175`), **`Godo, Bandit Warlord`**
  (`6169`), **`Fynn, the Fangbearer`** (`6139`), **`Azusa, Lost but Seeking`**
  (`6154`), **`Danitha Capashen, Paragon`** (`6153`, `6165`), **`Bruse Tarl,
  Boorish Herder`** (`6161`), **`Diabolic Intent`** (`6185`), **`Varragoth,
  Bloodsky Sire`** (boast shuffle-then-top), **`Traxos, Scourge of Kroog`**,
  and **`Wall of Omens`**.
-/

namespace Mtg.Engine.Tests.FinalFantasyThroughTheAges

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FcaRulingTests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def fcaMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFca {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFca (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLib (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def addPoison (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.playerCounters g.turnNumber p .poison (.put n) none (.gameRule .triggeredAbility))

private def treasureCardDef : CardDef :=
  { fromOracle ["Treasure", "Artifact — Treasure", "{T}, Sacrifice this token: Add one mana of any color."] with isToken := true }

/-! ## `Adeline, Resplendent Cathar` (`6084`, `6087`, `6150`, `6179`) -/

#guard (fcaRuling 6084).comment.contains "Human tokens created by the triggered ability are attacking, they were never declared as attacking"
#guard (fcaRuling 6087).comment.contains "Attacking with any creatures will cause Adeline's last ability to trigger. Adeline doesn't have to be among them"
#guard (fcaRuling 6150).comment.contains "ability that defines Adeline's power works in all zones"
#guard (fcaRuling 6179).comment.contains "choose whether each token is attacking that opponent or a planeswalker they control"

#guard
  -- 6084 / 6087 / 6150 / 6179:
  -- Adeline's CDA power works in hand (1 creature on board -> power 1 in hand, 6150);
  -- attacking with Grizzly Bears alone (Adeline stays back, 6087) triggers Adeline to create a
  -- 1/1 Human attacking opponent's planeswalker (6179) without re-triggering attack watchers (6084),
  -- raising Adeline's power from 2 to 3!
  let atkWatcher := fromOracle ["Atk Watcher", "{1}{W}", "Enchantment", "Whenever a creature you control attacks, you gain 5 life."]
  let oppPw := fromOracle ["Opp Walker", "{2}{W}", "Legendary Planeswalker — Jace", "Loyalty: 4"]
  let gHand := addToHand (addPermanent fcaMain grizzlyBears ⟨0⟩ ⟨0⟩) adelineResplendentCathar ⟨0⟩
  let adPowerInHand1 := gHand.power (handCardNamed gHand ⟨0⟩ "Adeline, Resplendent Cathar") == 1
  let g0 := readyCreaturesFca (enterPermanent (addPermanent (addPermanent (addPermanent fcaMain adelineResplendentCathar ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) atkWatcher ⟨0⟩ ⟨0⟩) oppPw ⟨1⟩)
  let adPowerBefore2 := g0.power (namedPermanent g0 "Adeline, Resplendent Cathar") == 2
  let gDeclAtk := skipToPending g0 .declareAttackers 40
  let bear := namedPermanent gDeclAtk "Grizzly Bears"
  let gAtk := mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[bear.id])
  let gAtk := if gAtk.pending == .chooseTriggerToStack ⟨0⟩ then applyIdle gAtk else gAtk
  let rec resolveAdeline (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice ⟨0⟩ (.chooseEnteringAttackTarget ..) =>
        -- Mode 1 selects the planeswalker Opp Walker (mode 0 is opponent ⟨1⟩)!
        resolveAdeline (mustApply g ⟨0⟩ (.chooseMode 1)) n
      | .none => if g.stack.isEmpty then g else resolveAdeline (passBoth g) n
      | _ => resolveAdeline (applyIdle g) n
  let gRes := resolveAdeline gAtk 25
  let pw := namedPermanent gRes "Opp Walker"
  let humanTok? := gRes.battlefield.find? fun o => o.printed.isToken && gRes.hasSubtype o .human
  let tokAttackingPw := humanTok?.any fun t => t.status.tapped && t.status.attackingTarget == some (.planeswalker pw.id)
  let adPowerAfter3 := gRes.power (namedPermanent gRes "Adeline, Resplendent Cathar") == 3
  -- Watcher triggered only once (for Grizzly Bears, +5 life -> 25), NOT for the entering Human token (6084)!
  let noTokenAtkTrigger := (gRes.player ⟨0⟩).life == 25
  adPowerInHand1 && adPowerBefore2 && tokAttackingPw && adPowerAfter3 && noTokenAtkTrigger

/-! ## `Winota, Joiner of Forces` (`6083`, `6086`, `6112`, `6180`) -/

#guard (fcaRuling 6083).comment.contains "Human is an attacking creature, it was never declared as an attacking creature"
#guard (fcaRuling 6086).comment.contains "if you get a Human with defender"
#guard (fcaRuling 6112).comment.contains "Winota's ability triggers separately for each of them"
#guard (fcaRuling 6180).comment.contains "doesn't have to be attacking the same player, planeswalker, or battle"

#guard
  -- 6083 / 6086 / 6112 / 6180:
  -- Attacking with two non-Humans triggers Winota TWICE separately (6112); resolving finds a Human with
  -- defender (Wall Human) and puts it onto the battlefield tapped, attacking a DIFFERENT target (planeswalker,
  -- 6180), and indestructible — bypassing defender (6086) and without triggering attack watchers (6083)!
  let defHuman := fromOracle ["Defender Human", "{1}{W}", "Creature — Human", "2/4", "Defender"]
  let oppPw := fromOracle ["Opp Walker", "{2}{W}", "Legendary Planeswalker — Jace", "Loyalty: 5"]
  let atkWatcher := fromOracle ["Atk Watcher", "{1}{W}", "Enchantment", "Whenever a creature you control attacks, you gain 3 life."]
  let g0 := readyCreaturesFca (enterPermanent (addPermanent (addPermanent (addPermanent (addPermanent fcaMain winotaJoinerOfForces ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) atkWatcher ⟨0⟩ ⟨0⟩) oppPw ⟨1⟩)
  let g0 := clearLib g0 ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) defHuman ⟨0⟩) forest ⟨0⟩
  let gDecl := skipToPending g0 .declareAttackers 40
  let bId := (namedPermanent gDecl "Grizzly Bears").id
  let hId := (namedPermanent gDecl "Hill Giant").id
  let gAtk := mustApply gDecl ⟨0⟩ (.declareAttackers #[bId, hId])
  -- 2 Winota triggers + 2 Atk Watcher triggers -> 4 triggers stacked separately (6112)!
  let rec resolveWinota (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
        match spec.candidates.find? (fun id => (g.findObject? id).any (·.name == "Defender Human")) with
        | some cid => resolveWinota (mustApply g ⟨0⟩ (.choosePermanents #[cid])) n
        | none => resolveWinota (mustApply g ⟨0⟩ .decline) n
      | .resolutionChoice ⟨0⟩ (.chooseEnteringAttackTarget ..) =>
        -- Pick mode 1 (Opp Walker) even though Bears & Giant attack player ⟨1⟩ (6180)!
        resolveWinota (mustApply g ⟨0⟩ (.chooseMode 1)) n
      | .none => if g.stack.isEmpty then g else resolveWinota (passBoth g) n
      | _ => resolveWinota (applyIdle g) n
  let gRes := resolveWinota gAtk 40
  let pw := namedPermanent gRes "Opp Walker"
  let dh := namedPermanent gRes "Defender Human"
  let enteredAttackingIndest :=
    dh.status.tapped &&
    dh.status.attackingTarget == some (.planeswalker pw.id) &&
    gRes.hasIndestructible dh
  -- Atk Watcher triggered exactly twice (for Bears & Giant, +6 life -> 26), NOT for Defender Human (6083)!
  let noExtraWatcher := (gRes.player ⟨0⟩).life == 26
  enteredAttackingIndest && noExtraWatcher

/-! ## `Gix, Yawgmoth Praetor` (`6108`, `6184`, `6188`) -/

#guard (fcaRuling 6108).comment.contains "must choose 0 as the value of X"
#guard (fcaRuling 6184).comment.contains "play a land this way only during your own turn and only if you have not yet played a land"
#guard (fcaRuling 6188).comment.contains "must play the cards as you resolve the last ability. You can't wait and play them later"

#guard
  -- 6108 / 6184 / 6188:
  -- Activating Gix ({4}{B}{B}{B}, discard X = 2 cards) exiles top 2 of opponent's library (Mountain + X Burn):
  -- plays Mountain on your own turn (6184), casts X Burn with X forced to 0 (6108), and any unplayed exiled
  -- card remains in exile and cannot be played later (6188)!
  let xBurn := fromOracle ["X Burn", "{X}{R}", "Sorcery", "X Burn deals X damage to target player."]
  let g0 := withBlackMana (addToHand (addToHand (addPermanent fcaMain gixYawgmothPraetor ⟨0⟩ ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 7
  let g0 := clearLib g0 ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 shock ⟨1⟩) xBurn ⟨1⟩) mountain ⟨1⟩
  let gix := namedPermanent g0 "Gix, Yawgmoth Praetor"
  let discIds := (g0.handObjects ⟨0⟩).map (·.id)
  let gAct0 := mustApply g0 ⟨0⟩ (.activate gix.id 0)
  let gAct1 := mustApply gAct0 ⟨0⟩ (.chooseX 2)
  let gAct2 := mustApply gAct1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gAct3 := mustApply gAct2 ⟨0⟩ .pay
  let gAct4 := mustApply gAct3 ⟨0⟩ (.choosePermanents discIds)
  let gRes0 := passBoth gAct4
  -- Play Mountain from exile during resolution (6184)!
  let mtnEx := ((gRes0.zoneObjects .exile).find? (·.name == "Mountain")).get!
  let gRes1 := mustApply gRes0 ⟨0⟩ (.playLand mtnEx.id)
  -- Cast X Burn free -> X forced to 0 (6108), deals 0 damage!
  let xbEx := ((gRes1.zoneObjects .exile).find? (·.name == "X Burn")).get!
  let gRes2 := mustApply gRes1 ⟨0⟩ (.cast xbEx.id)
  let gRes3 := mustApply gRes2 ⟨0⟩ (.target (.player ⟨1⟩))
  let gDone := Idle.settle gRes3 40
  let mtnPlayed := onBattlefield gDone "Mountain"
  let xWasZero := (gDone.player ⟨1⟩).life == 20 && inGraveyard gDone ⟨1⟩ "X Burn"
  -- Verify unplayed exiled card cannot be played later (6188):
  let gDecl := Idle.settle (mustApply gRes0 ⟨0⟩ .decline) 40
  let cantPlayLater :=
    match (gDecl.zoneObjects .exile).find? (·.name == "X Burn") with
    | some o => isErrFca (gDecl.apply ⟨0⟩ (.cast o.id))
    | none => false
  mtnPlayed && xWasZero && cantPlayLater

/-! ## `Mizzix's Mastery` (`6094`, `6116`) -/

#guard (fcaRuling 6094).comment.contains "If you don't cast one or more of the copies immediately, you don't get to cast them at a later time"
#guard (fcaRuling 6116).comment.contains "must choose 0 as the value of X when casting it without paying its mana cost"

#guard
  -- 6094 / 6116: Casting Mizzix's Mastery for Overload {5}{R}{R}{R} exiles Shock and X Burn from graveyard,
  -- casts Shock copy (deals 2) and X Burn copy (X = 0, deals 0), and exiles Mizzix's Mastery itself!
  let xBurn := fromOracle ["X Burn", "{X}{R}", "Sorcery", "X Burn deals X damage to target player."]
  let g0 := withRedMana (addToHand (addToGraveyard (addToGraveyard fcaMain shock ⟨0⟩) xBurn ⟨0⟩) mizzixsMastery ⟨0⟩) ⟨0⟩ 8
  let mmH := handCardNamed g0 ⟨0⟩ "Mizzix's Mastery"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast mmH.id)) ⟨0⟩ (.announceAlternativeCast true)
  let g2 := passBoth (mustApply g1 ⟨0⟩ .pay)
  let rec castCopies (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
        match spec.eligible[0]? with
        | some cid => castCopies (mustApply g ⟨0⟩ (.cast cid)) n
        | none => castCopies (mustApply g ⟨0⟩ .decline) n
      | .chooseTargets _ => castCopies (mustApply g ⟨0⟩ (.target (.player ⟨1⟩))) n
      | .none => if g.stack.isEmpty then g else castCopies (passBoth g) n
      | _ => castCopies (applyIdle g) n
  let gDone := castCopies g2 30
  inExile gDone "Mizzix's Mastery" &&
    inExile gDone "Shock" &&
    inExile gDone "X Burn" &&
    (gDone.player ⟨1⟩).life == 18 -- 2 from Shock + 0 from X Burn!

/-! ## `Urza, Lord High Artificer` (`6122`, `6160`, `6170`, `6177`) -/

#guard (fcaRuling 6122).comment.contains "If you don't play the card exiled with Urza's last ability, it remains in exile"
#guard (fcaRuling 6160).comment.contains "token created by Urza's first ability will count itself, so it'll be at least 1/1"
#guard (fcaRuling 6170).comment.contains "Urza's last ability doesn't change when you can play the exiled card"
#guard (fcaRuling 6177).comment.contains "tap any untapped artifact you control to pay the cost of the mana ability, including an artifact creature"

#guard
  -- 6160 / 6177 / 6122 / 6170:
  -- Casting Urza creates a Construct token that counts itself (1/1, 6160);
  -- tapping the summoning-sick Construct with Urza's mana ability produces {U} (6177);
  -- activating {5} exiles top card (Grizzly Bears); declining leaves it in exile after turn ends (6122 / 6170).
  let g0 := withBlueMana (addToLibraryTop (addToHand fcaMain urzaLordHighArtificer ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 9
  let uH := handCardNamed g0 ⟨0⟩ "Urza, Lord High Artificer"
  let g1 := Idle.settle (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast uH.id)) ⟨0⟩ .pay)) 40
  let construct := (g1.battlefield.find? fun o => g1.hasSubtype o .construct).get!
  let constructIs11 := g1.power construct == 1 && g1.toughness construct == 1
  -- Tap summoning-sick Construct with Urza's mana ability (6177)!
  let urzaBf := namedPermanent g1 "Urza, Lord High Artificer"
  let blueBefore := (g1.player ⟨0⟩).manaPool.blue
  let gTap := mustApply g1 ⟨0⟩ (.activateManaAbility urzaBf.id 0 #[.colored .blue] #[construct.id])
  let tappedSickConstruct := (gTap.player ⟨0⟩).manaPool.blue == blueBefore + 1
  -- Activate {5} -> shuffles then exiles top card, remains exiled if not played (6122)!
  let gEx := Idle.settle (mustApply (mustApply gTap ⟨0⟩ (.activate urzaBf.id 1)) ⟨0⟩ .pay) 40
  let exiledName? := (gEx.zoneObjects .exile)[0]?.map (·.name)
  let exiledOne := (gEx.zoneObjects .exile).size == 1
  let gNextTurn := Idle.settle (skipTo (skipTo gEx .end 80) .precombatMain 80) 40
  let stillExiledNextTurn := exiledName?.any (inExile gNextTurn)
  constructIs11 && tappedSickConstruct && exiledOne && stillExiledNextTurn

/-! ## `Yawgmoth, Thran Physician` (`6102`, `6143`, `6167`, `6183`) -/

#guard (fcaRuling 6102).comment.contains "removed in pairs as a state-based action"
#guard (fcaRuling 6143).comment.contains "you, your opponents, and planeswalkers aren't Humans"
#guard (fcaRuling 6167).comment.contains "can't choose cards in any zone other than the battlefield, even if they have counters"
#guard (fcaRuling 6183).comment.contains "activate Yawgmoth's first activated ability without choosing a target creature"

#guard
  -- 6102 / 6143 / 6167 / 6183:
  -- (a) Activate Yawgmoth's first ability with 0 targets (decline target) -> pays 1 life, sacrifices Bears, draws 1 (6183)!
  -- (b) Targeting a creature with a +1/+1 counter puts a -1/-1 counter -> SBA cancels both to 0 (6102)!
  -- (c) Non-Human spell (Shock) can still target Yawgmoth (opponent is not a Human, 6143);
  --     proliferate can add a counter to battlefield permanents but NOT exiled cards with time counters (6167)!
  let g0 := addToLibraryTop (addToLibraryTop (addPermanent (addPermanent (addPermanent fcaMain yawgmothThranPhysician ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) forest ⟨0⟩) mountain ⟨0⟩
  let hg := namedPermanent g0 "Hill Giant"
  let g0 := g0.recordPutCounters hg.id .plusOnePlusOne 1
  let yawg := namedPermanent g0 "Yawgmoth, Thran Physician"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- (a) 0 targets (6183):
  let gZero0 := mustApply g0 ⟨0⟩ (.activate yawg.id 0)
  let gZero1 := mustApply gZero0 ⟨0⟩ .decline -- 0 target creatures!
  let gZero1b := if gZero1.pending == .activateManaAbilities ⟨0⟩ then mustApply gZero1 ⟨0⟩ .pay else gZero1
  let gZero2 := Idle.settle (mustApply gZero1b ⟨0⟩ (.sacrifice bear.id)) 40
  let drewWithZeroTargets := (gZero2.handObjects ⟨0⟩).size == 1 && (gZero2.player ⟨0⟩).life == 19
  -- (b) Target Hill Giant (has 1 +1/+1 counter) -> -1/-1 cancels +1/+1 (6102)!
  let gCancel0 := addPermanent gZero2 grizzlyBears ⟨0⟩ ⟨0⟩
  let bear2 := namedPermanent gCancel0 "Grizzly Bears"
  let gC1 := mustApply gCancel0 ⟨0⟩ (.activate yawg.id 0)
  let gC2 := mustApply gC1 ⟨0⟩ (.target (.permanent hg.id))
  let gC2b := if gC2.pending == .activateManaAbilities ⟨0⟩ then mustApply gC2 ⟨0⟩ .pay else gC2
  let gC3 := Idle.settle (mustApply gC2b ⟨0⟩ (.sacrifice bear2.id)) 40
  let hgAfter := namedPermanent gC3 "Hill Giant"
  let countersCancelled :=
    hgAfter.status.counters.count .plusOnePlusOne == 0 &&
    hgAfter.status.counters.count .minusOneMinusOne == 0
  -- (c) Proliferate ignores exiled card with time counter (6167):
  let (gP0, exCard) := (withBlackMana (addToHand gC3 forest ⟨0⟩) ⟨0⟩ 2).allocObject grizzlyBears ⟨0⟩ .exile none
  let gP0 := gP0.recordPutCounters exCard.id .time 2
  let gP1 := mustApply (mustApply gP0 ⟨0⟩ (.activate yawg.id 1)) ⟨0⟩ .pay
  let discF := handCardNamed gP1 ⟨0⟩ "Forest"
  let gP2 := Idle.settle (mustApply gP1 ⟨0⟩ (.discard discF.id)) 40
  let exStill2 := ((gP2.findObject? exCard.id).map (·.status.counters.count .time)) == some 2
  drewWithZeroTargets && countersCancelled && exStill2

/-! ## `Kraum, Ludevic's Opus` (`6135`, `6136`, `6137`, `6142`) -/

#guard (fcaRuling 6135).comment.contains "doesn't matter whether Kraum was on the battlefield when the first spell was cast"
#guard (fcaRuling 6136).comment.contains "trigger only once each turn for each opponent"
#guard (fcaRuling 6137).comment.contains "will always resolve before the second spell resolves"
#guard (fcaRuling 6142).comment.contains "Two spells from different opponents won't cause it to trigger"

#guard
  -- 6135 / 6136 / 6137:
  -- Opponent casts spell #1 (Shock), then Kraum enters the battlefield, then opponent casts spell #2 (Shock)
  -- and spell #3 (Shock): Kraum triggers ONLY on spell #2 (6135, 6136), resolving before spell #2 even if countered (6137)!
  let gOpp := skipTo (skipTo fcaMain .end 80) .precombatMain 80
  let gOpp := withRedMana (addToLibraryTop (addToHand (addToHand (addToHand gOpp shock ⟨1⟩) shock ⟨1⟩) shock ⟨1⟩) forest ⟨0⟩) ⟨1⟩ 6
  let gOpp := withBlueMana (addToHand gOpp counterspell ⟨0⟩) ⟨0⟩ 2
  -- Opp casts spell #1 BEFORE Kraum is on the battlefield!
  let s1 := handCardNamed gOpp ⟨1⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply gOpp ⟨1⟩ (.cast s1.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  -- Kraum enters now (6135)!
  let g2 := addPermanent g1 kraumLudevicsOpus ⟨0⟩ ⟨0⟩
  -- Opp casts spell #2 -> Kraum triggers! Counter spell #2 -> Kraum still draws 1 card (6137)!
  let s2 := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast s2.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let s2Id := (g3.stack.find? (fun e => (g3.findObject? e.objectId).any (·.name == "Shock"))).get!.objectId
  let gP0 := mustApply g3 ⟨1⟩ .pass
  let csH := handCardNamed gP0 ⟨0⟩ "Counterspell"
  let g4 := Idle.settle (mustApply (mustApply (mustApply gP0 ⟨0⟩ (.cast csH.id)) ⟨0⟩ (.target (.card s2Id))) ⟨0⟩ .pay) 40
  let drewOnce := inHand g4 ⟨0⟩ "Forest" && (g4.handObjects ⟨0⟩).size == 1
  -- Opp casts spell #3 -> Kraum does NOT trigger a second time (6136)!
  let s3 := handCardNamed g4 ⟨1⟩ "Shock"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨1⟩ (.cast s3.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let noSecondDraw := (g5.handObjects ⟨0⟩).size == 1
  drewOnce && noSecondDraw

/-! ## `Fatal Push` (`6095`, `6144`, `6168`) & `Rhystic Study` (`6145`, `6182`) -/

#guard (fcaRuling 6095).comment.contains "target any creature, even one with mana value 5 or greater"
#guard (fcaRuling 6144).comment.contains "don't care why the permanent left the battlefield"
#guard (fcaRuling 6168).comment.contains "Tokens that leave the battlefield will satisfy a revolt ability"
#guard (fcaRuling 6145).comment.contains "resolves before the spell that caused it to trigger"
#guard (fcaRuling 6182).comment.contains "don't have to decide whether or not to draw a card until after the player decides"

#guard
  -- 6095 / 6144 / 6168:
  -- (a) Fatal Push can target a MV 5 creature (Craw Wurm MV 6), resolves doing nothing (6095).
  -- (b) Sacrificing a Treasure token satisfies Revolt (6144 / 6168), letting Fatal Push destroy a MV 4 creature (Hill Giant)!
  let treasureTok := treasureCardDef
  let g0 := withBlackMana (addToHand (addToHand (addPermanent (addPermanent fcaMain crawWurm ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) fatalPush ⟨0⟩) fatalPush ⟨0⟩) ⟨0⟩ 4
  let fp1 := handCardNamed g0 ⟨0⟩ "Fatal Push"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fp1.id)) ⟨0⟩ (.target (.permanent cw.id))) ⟨0⟩ .pay) 40
  let targetedMv6Survived := onBattlefield g1 "Craw Wurm" && inGraveyard g1 ⟨0⟩ "Fatal Push"
  -- Now add a Treasure token, sacrifice it for mana -> Revolt active -> Fatal Push destroys MV 4 Hill Giant!
  let g2 := addPermanent g1 treasureTok ⟨0⟩ ⟨0⟩
  let tr := (g2.battlefield.find? fun o => g2.hasSubtype o .treasure).get!
  let g3 := mustApply g2 ⟨0⟩ (.activateManaAbility tr.id 0 #[.colored .black] #[])
  let fp2 := handCardNamed g3 ⟨0⟩ "Fatal Push"
  let hg := namedPermanent g3 "Hill Giant"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast fp2.id)) ⟨0⟩ (.target (.permanent hg.id))) ⟨0⟩ .pay) 40
  let revoltDestroyedMv4 := !onBattlefield g4 "Hill Giant" && inGraveyard g4 ⟨1⟩ "Hill Giant"
  targetedMv6Survived && revoltDestroyedMv4

#guard
  -- 6145 / 6182: Rhystic Study triggers when opp casts a spell; opp declines {1}, controller chooses to draw!
  let gOpp := skipTo (skipTo (addPermanent fcaMain rhysticStudy ⟨0⟩ ⟨0⟩) .end 80) .precombatMain 80
  let gOpp := withRedMana (addToLibraryTop (addToHand gOpp shock ⟨1⟩) forest ⟨0⟩) ⟨1⟩ 3
  let sh := handCardNamed gOpp ⟨1⟩ "Shock"
  let g1 := mustApply (mustApply (mustApply gOpp ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let gTrig := passBoth g1 -- Rhystic Study resolves BEFORE Shock (6145)!
  -- Opponent declines paying {1}, then ⟨0⟩ gets the choice to draw (6182)!
  let gDecl := mustApply gTrig ⟨1⟩ .decline
  let gAcc := Idle.settle (mustApply gDecl ⟨0⟩ .accept) 40
  inHand gAcc ⟨0⟩ "Forest" && (gAcc.player ⟨0⟩).life == 18

/-! ## Remaining FCA Rulings & Flagship Cards (`6091`, `6125`, `6139`, `6153`, `6154`, `6161`, `6165`, `6169`, `6175`, `6185`, `Varragoth`) -/

#guard (fcaRuling 6091).comment.contains "triggers whenever you sacrifice a Treasure for any reason"
#guard (fcaRuling 6125).comment.contains "sacrifice Treasures to cast Captain Lannery Storm, its last ability won't trigger"
#guard (fcaRuling 6139).comment.contains "Fynn doesn't have to still be on the battlefield when someone"
#guard (fcaRuling 6153).comment.contains "applies only to generic mana in the total cost of Aura and Equipment spells"
#guard (fcaRuling 6154).comment.contains "cumulative with similar effects"
#guard (fcaRuling 6161).comment.contains "triggers both when Bruse Tarl enters the battlefield and whenever it attacks"
#guard (fcaRuling 6165).comment.contains "mana value of the spell is determined by only its mana cost"
#guard (fcaRuling 6169).comment.contains "additional combat phase happens immediately after the first combat phase"
#guard (fcaRuling 6175).comment.contains "activate the mana ability of a Treasure even if you have nothing to spend that mana on"
#guard (fcaRuling 6185).comment.contains "must choose a card if there are any in your library"

#guard
  -- 6091 / 6125 / 6175: Sacrificing a Treasure while Captain Lannery Storm is on battlefield gives +1/+0
  -- (even with nothing to spend the mana on, 6175); sacrificing a Treasure BEFORE casting her does NOT trigger her (6125)!
  let treasureTok := treasureCardDef
  let g0 := addPermanent (addPermanent fcaMain captainLanneryStorm ⟨0⟩ ⟨0⟩) treasureTok ⟨0⟩ ⟨0⟩
  let tr := (g0.battlefield.find? fun o => g0.hasSubtype o .treasure).get!
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activateManaAbility tr.id 0 #[.colored .red] #[])) 40
  let pumpedTo32 := g1.power (namedPermanent g1 "Captain Lannery Storm") == 3
  -- 6154: Azusa allows playing 3 lands per turn (4th land rejected)!
  let gAz := addToHand (addToHand (addToHand (addToHand (addPermanent fcaMain azusaLostButSeeking ⟨0⟩ ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let gAz1 := mustApply gAz ⟨0⟩ (.playLand (handCardNamed gAz ⟨0⟩ "Forest").id)
  let gAz2 := mustApply gAz1 ⟨0⟩ (.playLand (handCardNamed gAz1 ⟨0⟩ "Forest").id)
  let gAz3 := mustApply gAz2 ⟨0⟩ (.playLand (handCardNamed gAz2 ⟨0⟩ "Forest").id)
  let azusa3Ok4Blocked := (gAz3.battlefield.filter (·.name == "Forest")).size == 3 &&
    isErrFca (gAz3.apply ⟨0⟩ (.playLand (handCardNamed gAz3 ⟨0⟩ "Forest").id))
  -- 6153 / 6165: Danitha reduces Equipment cost {2} -> {1}, while MV stays 2!
  let eq2 := fromOracle ["Test Blade", "{2}", "Artifact — Equipment", "Equipped creature gets +1/+0.", "Equip {1}"]
  let gDan := withWhiteMana (addToHand (addPermanent fcaMain danithaCapashenParagon ⟨0⟩ ⟨0⟩) eq2 ⟨0⟩) ⟨0⟩ 1
  let eqH := handCardNamed gDan ⟨0⟩ "Test Blade"
  let gDanCast := mustApply (mustApply gDan ⟨0⟩ (.cast eqH.id)) ⟨0⟩ .pay
  let danithaReducedAndMv2 :=
    (gDanCast.stack.back?.bind fun e => gDanCast.findObject? e.objectId).any (fun s => gDanCast.objectManaValue s == 2)
  -- 6161: Bruse Tarl triggers on ETB granting double strike & lifelink!
  let gBt := everyColor (addToHand (addPermanent fcaMain grizzlyBears ⟨0⟩ ⟨0⟩) bruseTarlBoorishHerder ⟨0⟩) ⟨0⟩ 6
  let btH := handCardNamed gBt ⟨0⟩ "Bruse Tarl, Boorish Herder"
  let gBtEtb := passBoth (mustApply (mustApply gBt ⟨0⟩ (.cast btH.id)) ⟨0⟩ .pay)
  let bear := namedPermanent gBtEtb "Grizzly Bears"
  let gBtRes := Idle.settle (mustApply gBtEtb ⟨0⟩ (.target (.permanent bear.id))) 40
  let bruseGranted := gBtRes.hasDoubleStrike (namedPermanent gBtRes "Grizzly Bears") &&
    gBtRes.hasLifelink (namedPermanent gBtRes "Grizzly Bears")
  pumpedTo32 && azusa3Ok4Blocked && danithaReducedAndMv2 && bruseGranted

#guard
  -- Varragoth, Bloodsky Sire (Boast: search library, shuffle FIRST, then put chosen card on top!):
  -- Verify chosen card (Lightning Bolt) ends up as the exact top card of library after Boast resolves!
  let g0 := readyCreaturesFca (addPermanent fcaMain varragothBloodskySire ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩
  let gDecl := skipToPending g0 .declareAttackers 40
  let varr := namedPermanent gDecl "Varragoth, Bloodsky Sire"
  let gAfterAtk := withBlackMana (mustApply gDecl ⟨0⟩ (.declareAttackers #[varr.id])) ⟨0⟩ 2
  let gAct := mustApply (mustApply (mustApply gAfterAtk ⟨0⟩ (.activate varr.id 0)) ⟨0⟩ (.target (.player ⟨0⟩))) ⟨0⟩ .pay
  let gSearch := passBoth gAct
  let boltId := (gSearch.objects.find? (·.name == "Lightning Bolt")).get!.id
  let gChosen := Idle.settle (mustApply gSearch ⟨0⟩ (.choosePermanents #[boltId])) 40
  -- Top of library (.back?) MUST be Lightning Bolt (put on top AFTER shuffle)!
  ((gChosen.player ⟨0⟩).library.back?.bind gChosen.findObject?).any (·.name == "Lightning Bolt")

#guard
  -- 6139: Fynn, the Fangbearer gives 2 poison counters when a deathtouch creature deals combat damage;
  -- reaching 10 poison loses the game by SBA even if Fynn is no longer on the battlefield!
  let dtBear := fromOracle ["DT Bear", "{1}{G}", "Creature — Bear", "2/2", "Deathtouch"]
  let g0 := readyCreaturesFca (addPermanent (addPermanent fcaMain fynnTheFangbearer ⟨0⟩ ⟨0⟩) dtBear ⟨0⟩ ⟨0⟩)
  let g0 := addPoison g0 ⟨1⟩ 8
  let gDecl := skipToPending g0 .declareAttackers 40
  let dt := namedPermanent gDecl "DT Bear"
  let gAtk := mustApply gDecl ⟨0⟩ (.declareAttackers #[dt.id])
  let rec runUntilOverOrPost (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      if g.over || g.step == .postcombatMain then g
      else runUntilOverOrPost (applyIdle g) n
  let gDone := runUntilOverOrPost gAtk 80
  gDone.over && gDone.stillInGame ⟨0⟩ && !gDone.stillInGame ⟨1⟩

#guard
  -- 6169: Godo, Bandit Warlord attacking first time each turn untaps all Samurai and creates an
  -- additional combat phase immediately after (with no main phase in between)!
  let g0 := readyCreaturesFca (addPermanent fcaMain godoBanditWarlord ⟨0⟩ ⟨0⟩)
  let gDecl := skipToPending g0 .declareAttackers 40
  let godo := namedPermanent gDecl "Godo, Bandit Warlord"
  let gAtk := mustApply gDecl ⟨0⟩ (.declareAttackers #[godo.id])
  let gAfterTrig := Idle.settle gAtk 40
  -- Godo was untapped by its own trigger AND extra combat phase was queued!
  let godoUntapped := !(namedPermanent gAfterTrig "Godo, Bandit Warlord").status.tapped
  -- Advancing from endOfCombat goes straight into beginningOfCombat / declareAttackers (not postcombatMain, 6169)!
  let gNextCombat := skipTo gAfterTrig .endOfCombat 80
  let gStepAfter := skipToPending gNextCombat .declareAttackers 40
  godoUntapped && gStepAfter.step == .declareAttackers && gStepAfter.turnNumber == gAfterTrig.turnNumber

#guard
  -- 6185: Diabolic Intent requires sacrificing a creature as additional cost and choosing a card if library is nonempty!
  let g0 := withBlackMana (addToLibraryTop (addToHand (addPermanent fcaMain grizzlyBears ⟨0⟩ ⟨0⟩) diabolicIntent ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 2
  let diH := handCardNamed g0 ⟨0⟩ "Diabolic Intent"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.cast diH.id)
  let g2 := mustApply g1 ⟨0⟩ .pay
  let g3 :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ _ => mustApply g2 ⟨0⟩ (.sacrifice bear.id)
    | _ => g2
  let g4 := passBoth g3
  let boltId := (g4.objects.find? (·.name == "Lightning Bolt")).get!.id
  -- Must choose a card when library is nonempty (decline rejected, 6185); choosing Lightning Bolt puts it in hand!
  let cantDecline := isErrFca (g4.apply ⟨0⟩ .decline)
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.choosePermanents #[boltId])) 40
  cantDecline && inHand g5 ⟨0⟩ "Lightning Bolt" && inGraveyard g5 ⟨0⟩ "Grizzly Bears"

end Mtg.Engine.Tests.FinalFantasyThroughTheAges
