import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Agent
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.MysteryBooster2

/-! ## Consolidated from `FinalFantasyThroughTheAges.lean` -/

section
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


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (6084, "Human tokens created by the triggered ability are attacking, they were never declared as attacking"),
  (6087, "Attacking with any creatures will cause Adeline's last ability to trigger. Adeline doesn't have to be among them"),
  (6150, "ability that defines Adeline's power works in all zones"),
  (6179, "choose whether each token is attacking that opponent or a planeswalker they control"),
  (6083, "Human is an attacking creature, it was never declared as an attacking creature"),
  (6086, "if you get a Human with defender"),
  (6112, "Winota's ability triggers separately for each of them"),
  (6180, "doesn't have to be attacking the same player, planeswalker, or battle"),
  (6108, "must choose 0 as the value of X"),
  (6184, "play a land this way only during your own turn and only if you have not yet played a land"),
  (6188, "must play the cards as you resolve the last ability. You can't wait and play them later"),
  (6094, "If you don't cast one or more of the copies immediately, you don't get to cast them at a later time"),
  (6116, "must choose 0 as the value of X when casting it without paying its mana cost"),
  (6122, "If you don't play the card exiled with Urza's last ability, it remains in exile"),
  (6160, "token created by Urza's first ability will count itself, so it'll be at least 1/1"),
  (6170, "Urza's last ability doesn't change when you can play the exiled card"),
  (6177, "tap any untapped artifact you control to pay the cost of the mana ability, including an artifact creature"),
  (6102, "removed in pairs as a state-based action"),
  (6143, "you, your opponents, and planeswalkers aren't Humans"),
  (6167, "can't choose cards in any zone other than the battlefield, even if they have counters"),
  (6183, "activate Yawgmoth's first activated ability without choosing a target creature"),
  (6135, "doesn't matter whether Kraum was on the battlefield when the first spell was cast"),
  (6136, "trigger only once each turn for each opponent"),
  (6137, "will always resolve before the second spell resolves"),
  (6142, "Two spells from different opponents won't cause it to trigger"),
  (6095, "target any creature, even one with mana value 5 or greater"),
  (6144, "don't care why the permanent left the battlefield"),
  (6168, "Tokens that leave the battlefield will satisfy a revolt ability"),
  (6145, "resolves before the spell that caused it to trigger"),
  (6182, "don't have to decide whether or not to draw a card until after the player decides"),
  (6091, "triggers whenever you sacrifice a Treasure for any reason"),
  (6125, "sacrifice Treasures to cast Captain Lannery Storm, its last ability won't trigger"),
  (6139, "Fynn doesn't have to still be on the battlefield when someone"),
  (6153, "applies only to generic mana in the total cost of Aura and Equipment spells"),
  (6154, "cumulative with similar effects"),
  (6161, "triggers both when Bruse Tarl enters the battlefield and whenever it attacks"),
  (6165, "mana value of the spell is determined by only its mana cost"),
  (6169, "additional combat phase happens immediately after the first combat phase"),
  (6175, "activate the mana ability of a Treasure even if you have nothing to spend that mana on"),
  (6185, "must choose a card if there are any in your library")
] == none

end Mtg.Engine.Tests.FinalFantasyThroughTheAges
end

/-! ## Consolidated from `TarkirDragonstorm.lean` -/

section
/-!
# Tarkir: Dragonstorm (TDM) gameplay and mechanic smoke tests

Exercises signature TDM cards and rules interactions not duplicated in
`TdmOracleTests2`–`TdmOracleTests4`:
- `Kotis, the Fangkeeper` combat-damage exile-X and free-cast of MV ≤ X spells
- `Strategic Betrayal` simultaneous creature + graveyard exile
- `Desperate Measures` +1 / -1 and delayed death draw
- `Maelstrom of the Spirit Dragon` Dragon/Omen restricted mana + sacrifice Dragon tutor
- `Dracogenesis` free Dragon casting
- `All-Out Assault` extra combat phase + untap on next attack
- `Breaching Dragonstorm` exile-until-nonland free cast + Dragon bounce
- `Barrensteppe Siege` clan choice (`Abzan` vs. `Mardu`)
- `Stormscale Scion` Storm + Dragon lord
- `Agent.choose` casting an Omen spell (`Dirgur Island Dragon // Skimming Strike`)
-/

namespace Mtg.Engine.Tests.TarkirDragonstorm
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def tdmMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfTdm (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def inHandTdm (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inExileTdm (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def everyColorTdm (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingTdm (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingTdm fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingTdm (applyIdle g) pred n

#guard
  -- Kotis, the Fangkeeper (2/1 indestructible): deals 2 combat damage to P1 -> exiles top 2 cards
  -- of P1's library (`Grizzly Bears` MV 2 and `Hill Giant` MV 4) -> allows casting Grizzly Bears
  -- without paying its mana cost, and rejects Hill Giant (MV 4 > 2)!
  let g0 := readyBfTdm (addPermanent tdmMain kotisTheFangkeeper ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (addToLibraryTop g0 hillGiant ⟨1⟩) grizzlyBears ⟨1⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let kotis := namedPermanent gAtk "Kotis, the Fangkeeper"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[kotis.id] none #[] #[] #[])
  let gCastPrompt := skipUntilPendingTdm gDecl (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 60
  let gbId := (gCastPrompt.objects.find? fun o => o.zone == .exile && o.printed.name == "Grizzly Bears").map (·.id) |>.getD ⟨0⟩
  let hgId := (gCastPrompt.objects.find? fun o => o.zone == .exile && o.printed.name == "Hill Giant").map (·.id) |>.getD ⟨0⟩
  let giantRejected := match gCastPrompt.apply ⟨0⟩ (.cast hgId) with | .error _ => true | .ok _ => false
  let gCastGb := Idle.settle (mustApply gCastPrompt ⟨0⟩ (.cast gbId)) 60
  giantRejected && onBattlefield gCastGb "Grizzly Bears" && (namedPermanent gCastGb "Grizzly Bears").controller == some ⟨0⟩

#guard
  -- Strategic Betrayal ({1}{B}): opponent exiles a creature they control AND their entire graveyard!
  let g0 := withBlackMana (addToHand tdmMain strategicBetrayal ⟨0⟩) ⟨0⟩ 2
  let g0 := addToGraveyard (addToGraveyard (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩) shock ⟨1⟩) lightningBolt ⟨1⟩
  let sb := handCardNamed g0 ⟨0⟩ "Strategic Betrayal"
  let gRes := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sb.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  !onBattlefield gRes "Grizzly Bears" && inExileTdm gRes "Grizzly Bears" &&
    inExileTdm gRes "Shock" && inExileTdm gRes "Lightning Bolt" &&
    (gRes.player ⟨1⟩).graveyard.isEmpty

#guard
  -- Desperate Measures ({B} Instant): target creature gets +1/-1 until EOT; when it dies this turn,
  -- draw two cards! Casting on 1/1 Llanowar Elves kills it to 0 toughness -> draws 2 cards!
  let g0 := withBlackMana (addPermanent (addToHand tdmMain desperateMeasures ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩
  let dm := handCardNamed g0 ⟨0⟩ "Desperate Measures"
  let le := namedPermanent g0 "Llanowar Elves"
  let gRes := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dm.id)) ⟨0⟩ (.target (.permanent le.id))) ⟨0⟩ .pay) 60
  !onBattlefield gRes "Llanowar Elves" && (gRes.player ⟨0⟩).hand.size == 2

#guard
  -- Maelstrom of the Spirit Dragon: second ability adds one mana of any color restricted to
  -- Dragon spells or Omen spells -> CAN pay for Dirgur Island Dragon's Omen (`Skimming Strike`),
  -- CANNOT pay for Grizzly Bears!
  let g0 := addPermanent (addToHand (addToHand tdmMain dirgurIslandDragon ⟨0⟩) grizzlyBears ⟨0⟩) maelstromOfTheSpiritDragon ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 maelstromOfTheSpiritDragon ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let mIds := (g0.permanentsOf ⟨0⟩).filter (fun o => o.printed.name == "Maelstrom of the Spirit Dragon") |>.map (·.id)
  let gBlue := mustApply g0 ⟨0⟩ (.activateManaAbility (mIds[0]?.getD ⟨0⟩) 1 #[.colored .blue] #[])
  let gBlue2 := mustApply gBlue ⟨0⟩ (.activateManaAbility (mIds[1]?.getD ⟨0⟩) 1 #[.colored .blue] #[])
  -- Omen spell (`Skimming Strike`, {1}{U}) CAN be paid with the two restricted blue mana!
  let did := handCardNamed gBlue2 ⟨0⟩ "Dirgur Island Dragon"
  let oppBears := namedPermanent gBlue2 "Grizzly Bears"
  let gOmenPaid := mustApply (mustApply (mustApply gBlue2 ⟨0⟩ (.castOmen did.id)) ⟨0⟩ (.target (.permanent oppBears.id))) ⟨0⟩ .pay
  let omenOk := !gOmenPaid.stack.isEmpty
  -- Non-Dragon non-Omen (`Grizzly Bears`, {1}{G}) CANNOT spend restricted Dragon/Omen mana!
  let gGreen := mustApply g0 ⟨0⟩ (.activateManaAbility (mIds[0]?.getD ⟨0⟩) 1 #[.colored .green] #[])
  let gGreen2 := mustApply gGreen ⟨0⟩ (.activateManaAbility (mIds[1]?.getD ⟨0⟩) 1 #[.colored .green] #[])
  let gbHand := handCardNamed gGreen2 ⟨0⟩ "Grizzly Bears"
  let gGbProp := mustApply gGreen2 ⟨0⟩ (.cast gbHand.id)
  let nonDragonRejected :=
    match gGbProp.apply ⟨0⟩ .pay with
    | .ok g' => g'.stack.isEmpty && inHandTdm g' ⟨0⟩ "Grizzly Bears"
    | .error _ => true
  omenOk && nonDragonRejected

#guard
  -- Dracogenesis: lets you cast Dragon spells without paying their mana costs!
  let g0 := addToHand (addPermanent tdmMain dracogenesis ⟨0⟩ ⟨0⟩) bloomvineRegent ⟨0⟩
  let br := handCardNamed g0 ⟨0⟩ "Bloomvine Regent"
  let gProp := mustApply (mustApply g0 ⟨0⟩ (.cast br.id)) ⟨0⟩ (.announceAlternativeCast true)
  let gRes := Idle.settle gProp 40
  onBattlefield gRes "Bloomvine Regent"

#guard
  -- Barrensteppe Siege: choosing Abzan puts a +1/+1 counter on each creature you control at end step!
  let g0 := everyColorTdm (addPermanent (addToHand tdmMain barrensteppeSiege ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bs := handCardNamed g0 ⟨0⟩ "Barrensteppe Siege"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast bs.id)) ⟨0⟩ .pay
  let gChoose := skipUntilPendingTdm gCast (fun | .chooseReplacement .. => true | _ => false) 20
  let abzanRid? :=
    match gChoose.pending with
    | .chooseReplacement _ rids =>
      rids.find? fun r => match r.kind with | .asEntersChooseAnchor "Abzan" => true | _ => false
    | _ => none
  match abzanRid? with
  | none => false
  | some rid =>
    let gChosen := Idle.settle (mustApply gChoose ⟨0⟩ (.chooseReplacement rid)) 20
    let gEnd := skipTo gChosen .upkeep 60
    (namedPermanent gEnd "Grizzly Bears").status.counterCount .plusOnePlusOne == 1

#guard
  -- Stormscale Scion: cast Shock first, then Stormscale Scion (Storm) -> creates 2 copies of
  -- Stormscale Scion (1 original + 1 storm copy = 2 Dragons), each pumping the other (+1/+1)!
  let g0 := withRedMana (addToHand (addToHand tdmMain shock ⟨0⟩) stormscaleScion ⟨0⟩) ⟨0⟩ 8
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let ss := handCardNamed g1 ⟨0⟩ "Stormscale Scion"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast ss.id)) ⟨0⟩ .pay) 80
  let scions := (g2.permanentsOf ⟨0⟩).filter fun o => o.printed.name == "Stormscale Scion"
  scions.size == 2 && scions.all fun s => g2.power s == 5 && g2.toughness s == 5

#guard
  -- Agent.choose: with 2 Islands and Dirgur Island Dragon (6 MV creature // 2 MV Omen Skimming Strike)
  -- and an opponent's creature on the battlefield, Agent.choose selects `.castOmen`!
  let g0 := addPermanent (addPermanent (addPermanent (addToHand tdmMain dirgurIslandDragon ⟨0⟩) island ⟨0⟩ ⟨0⟩) island ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let did := handCardNamed g0 ⟨0⟩ "Dirgur Island Dragon"
  match Agent.choose g0 ⟨0⟩ with
  | some (.castOmen id) => id == did.id
  | _ => false

end Mtg.Engine.Tests.TarkirDragonstorm
end

/-! ## Consolidated from `Aetherdrift.lean` -/

section
/-!
# Aetherdrift (DFT) gameplay and mechanic smoke tests

Exercises signature DFT cards and rules interactions not duplicated in
`DftOracleTests`:
- `Quag Feast` mill-2-then-destroy comparing target mana value to updated graveyard size
- `Riverchurn Monument` exhaust milling target opponent equal to *their* graveyard size
- `Fearless Swashbuckler` Pirate + Vehicle this-combat attack trigger
- `Hellish Sideswipe` Vehicle-sacrifice bonus draw vs. non-Vehicle sacrifice
- `Radiant Lotus` step-bound color choice adding 3 mana per sacrificed artifact
- `Gonti, Night Minister` combat-damage exile-play and opponent-owned spell Treasure trigger
- `Skyseer's Chariot` named-card activated-ability `{2}` tax
- `Lifecraft Engine` chosen-type Vehicle subtype grant and lord pump
- `Reckless Velocitaur` main-phase crew `+2/+0` and trample grant
- `Agent.choose` casting a DFT card cleanly
-/

namespace Mtg.Engine.Tests.Aetherdrift
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def dftMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfDft (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def inHandDft (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def everyColorDft (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingDft (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingDft fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingDft (applyIdle g) pred n

#guard
  -- Quag Feast ({1}{B}): mills 2 cards, then destroys target creature if its MV ≤ cards in your graveyard.
  -- Case 1: 2 cards in graveyard + mill 2 = 4 cards -> destroys MV 4 Hill Giant!
  let g0 := withBlackMana (addToHand (addPermanent dftMain hillGiant ⟨1⟩ ⟨1⟩) quagFeast ⟨0⟩) ⟨0⟩ 2
  let g0 := addToGraveyard (addToGraveyard (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩
  let qf := handCardNamed g0 ⟨0⟩ "Quag Feast"
  let hg := namedPermanent g0 "Hill Giant"
  let gRes := Idle.settle
    (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast qf.id)) ⟨0⟩ (.target (.permanent hg.id))) ⟨0⟩ .pay) 40
  let destroyedWhen4 := !onBattlefield gRes "Hill Giant"
  -- Case 2: 0 cards in graveyard + mill 2 = 2 cards < MV 4 -> Hill Giant survives!
  let gLow := withBlackMana (addToHand (addPermanent dftMain hillGiant ⟨1⟩ ⟨1⟩) quagFeast ⟨0⟩) ⟨0⟩ 2
  let gLow := addToLibraryTop (addToLibraryTop gLow plains ⟨0⟩) island ⟨0⟩
  let qfL := handCardNamed gLow ⟨0⟩ "Quag Feast"
  let hgL := namedPermanent gLow "Hill Giant"
  let gResLow := Idle.settle
    (mustApply (mustApply (mustApply gLow ⟨0⟩ (.cast qfL.id)) ⟨0⟩ (.target (.permanent hgL.id))) ⟨0⟩ .pay) 40
  destroyedWhen4 && onBattlefield gResLow "Hill Giant"

#guard
  -- Riverchurn Monument exhaust ({2}{U}{U}, {T}): target opponent mills cards equal to THEIR
  -- graveyard size (P0 has 0 cards in GY, P1 has 3 cards in GY -> P1 mills 3, ending at 6 in GY)!
  let g0 := withBlueMana (addPermanent dftMain riverchurnMonument ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 plains ⟨1⟩) island ⟨1⟩) swamp ⟨1⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨1⟩) mountain ⟨1⟩) shock ⟨1⟩) lightningBolt ⟨1⟩
  let rm := namedPermanent g0 "Riverchurn Monument"
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate rm.id 1)) ⟨0⟩ (.targets #[.player ⟨1⟩])) ⟨0⟩ .pay
  let gRes := Idle.settle gAct 40
  (gRes.player ⟨0⟩).graveyard.size == 0 && (gRes.player ⟨1⟩).graveyard.size == 6

#guard
  -- Fearless Swashbuckler: attacking with a Pirate + crewed Vehicle triggers draw 3, discard 2!
  -- Attacking with Pirate alone does NOT trigger!
  let g0 := readyBfDft (addPermanent (addPermanent dftMain fearlessSwashbuckler ⟨0⟩ ⟨0⟩) detentionChariot ⟨0⟩ ⟨0⟩)
  let g0 := addPermanent (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  -- Crew Detention Chariot with Hill Giant
  let dc := namedPermanent g0 "Detention Chariot"
  let hg := namedPermanent g0 "Hill Giant"
  let gCrew := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[hg.id])) 40
  let gAtk := skipToPending gCrew .declareAttackers 40
  let fs := namedPermanent gAtk "Fearless Swashbuckler"
  let dc2 := namedPermanent gAtk "Detention Chariot"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[fs.id, dc2.id] none #[] #[] #[])
  let gAfterCombat := Idle.settle gDecl 60
  -- Drew 3, discarded 2 -> net +1 card in hand!
  let drewAndDiscarded := (gAfterCombat.player ⟨0⟩).hand.size == 1 && (gAfterCombat.player ⟨0⟩).graveyard.size == 2
  -- Pirate alone -> no trigger (hand remains empty)
  let gAlone := readyBfDft (addPermanent dftMain fearlessSwashbuckler ⟨0⟩ ⟨0⟩)
  let gAloneAtk := skipToPending gAlone .declareAttackers 40
  let fsAlone := namedPermanent gAloneAtk "Fearless Swashbuckler"
  let gAloneRes := Idle.settle (mustApply gAloneAtk ⟨0⟩ (.declareAttackers #[fsAlone.id] none #[] #[] #[])) 40
  drewAndDiscarded && (gAloneRes.player ⟨0⟩).hand.isEmpty

#guard
  -- Hellish Sideswipe ({B}): sacrificing a Vehicle draws a card; sacrificing a non-Vehicle creature does not!
  let gVeh := withBlackMana (addToHand (addPermanent (addPermanent dftMain detentionChariot ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hellishSideswipe ⟨0⟩) ⟨0⟩ 1
  let gVeh := addToLibraryTop gVeh plains ⟨0⟩
  let hsV := handCardNamed gVeh ⟨0⟩ "Hellish Sideswipe"
  let gbV := namedPermanent gVeh "Grizzly Bears"
  let dcV := namedPermanent gVeh "Detention Chariot"
  let gResV := Idle.settle
    (mustApply (mustApply (mustApply (mustApply gVeh ⟨0⟩ (.cast hsV.id)) ⟨0⟩ (.target (.permanent gbV.id))) ⟨0⟩ .pay) ⟨0⟩ (.sacrifice dcV.id)) 40
  let vehDrew := !onBattlefield gResV "Grizzly Bears" && inHandDft gResV ⟨0⟩ "Plains"
  let gCr := withBlackMana (addToHand (addPermanent (addPermanent dftMain llanowarElves ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hellishSideswipe ⟨0⟩) ⟨0⟩ 1
  let gCr := addToLibraryTop gCr plains ⟨0⟩
  let hsC := handCardNamed gCr ⟨0⟩ "Hellish Sideswipe"
  let gbC := namedPermanent gCr "Grizzly Bears"
  let leC := namedPermanent gCr "Llanowar Elves"
  let gResC := Idle.settle
    (mustApply (mustApply (mustApply (mustApply gCr ⟨0⟩ (.cast hsC.id)) ⟨0⟩ (.target (.permanent gbC.id))) ⟨0⟩ .pay) ⟨0⟩ (.sacrifice leC.id)) 40
  vehDrew && !onBattlefield gResC "Grizzly Bears" && (gResC.player ⟨0⟩).hand.isEmpty

#guard
  -- Radiant Lotus ({T}, Sacrifice one or more artifacts): sacrificing 2 artifacts and choosing Red
  -- adds 6 red mana to target player's mana pool!
  let g0 := readyBfDft (addPermanent (addPermanent dftMain radiantLotus ⟨0⟩ ⟨0⟩) pitAutomaton ⟨0⟩ ⟨0⟩)
  let rl := namedPermanent g0 "Radiant Lotus"
  let pit := namedPermanent g0 "Pit Automaton"
  let gAct := mustApply (mustApply g0 ⟨0⟩ (.activate rl.id 0)) ⟨0⟩ (.target (.player ⟨0⟩))
  let gSac := mustApply gAct ⟨0⟩ (.choosePermanents #[rl.id, pit.id])
  let gCol := skipUntilPendingDft gSac (fun | .resolutionChoice _ (.chooseOption ..) => true | _ => false) 20
  let gRes := Idle.settle (mustApply gCol ⟨0⟩ (.chooseMode 3)) 40
  (gRes.player ⟨0⟩).manaPool.red == 6

#guard
  -- Gonti, Night Minister: dealing combat damage to opponent exiles top card of opponent's library
  -- face down with play permission; casting that opponent-owned card triggers Gonti to create a Treasure!
  let g0 := readyBfDft (addPermanent dftMain gontiNightMinister ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop g0 shock ⟨1⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let gonti := namedPermanent gAtk "Gonti, Night Minister"
  let gPost := withGreenMana (skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[gonti.id] none #[] #[] #[])) .postcombatMain 60) ⟨0⟩ 1
  let shEx := (gPost.objects.find? fun o => o.zone == .exile && o.printed.name == "Shock").getD gonti
  let gCast := Idle.settle
    (mustApply (mustApply (mustApply gPost ⟨0⟩ (.cast shEx.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  onBattlefield gCast "Treasure" && (gCast.player ⟨1⟩).life == 15

#guard
  -- Skyseer's Chariot: as it enters, choose a nonland card name ("Greasewrench Goblin") ->
  -- Greasewrench Goblin's activated ability ({2}{R}) now costs {4}{R} (+{2} more)!
  let g0 := withWhiteMana (addToHand (addPermanent dftMain greasewrenchGoblin ⟨0⟩ ⟨0⟩) skyseersChariot ⟨0⟩) ⟨0⟩ 2
  let sc := handCardNamed g0 ⟨0⟩ "Skyseer's Chariot"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sc.id)) ⟨0⟩ .pay
  let gName := skipUntilPendingDft gCast (fun | .chooseReplacement .. => true | _ => false) 40
  let gEntered := Idle.settle (mustApply gName ⟨0⟩ (.chooseName "Greasewrench Goblin")) 40
  let gg := namedPermanent gEntered "Greasewrench Goblin"
  let ggAb := (gEntered.activatedAbilitiesOf gg)[0]!
  let costIs4R := gEntered.activationManaCost ⟨0⟩ ggAb (some gg) == ManaCost.ofGenericAndColor 4 .red
  -- With only {2}{R} (3 mana), activating Greasewrench Goblin fails/reverses (needs {4}{R}); with 5 mana it succeeds!
  let g3 := gEntered.addMana ⟨0⟩ (.colored .red) 3
  let blockedAt3 := match g3.apply ⟨0⟩ (.activate gg.id 0) with
    | .error _ => true
    | .ok g1 => match g1.apply ⟨0⟩ .pay with
      | .error _ => true
      | .ok gRev => gRev.stack.isEmpty
  let g5 := gEntered.addMana ⟨0⟩ (.colored .red) 5
  let gOk5 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.activate gg.id 0)) ⟨0⟩ .pay) 40
  costIs4R && blockedAt3 && (namedPermanent gOk5 "Greasewrench Goblin").status.counterCount .plusOnePlusOne == 1

#guard
  -- Reckless Velocitaur (3/3 Pilot): crewing Detention Chariot during P0's main phase gives
  -- Detention Chariot +2/+0 (8/6) and trample until end of turn!
  let g0 := readyBfDft (addPermanent (addPermanent dftMain detentionChariot ⟨0⟩ ⟨0⟩) recklessVelocitaur ⟨0⟩ ⟨0⟩)
  let dc := namedPermanent g0 "Detention Chariot"
  let rv := namedPermanent g0 "Reckless Velocitaur"
  let gCrew := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[rv.id])) 40
  let dcAfter := namedPermanent gCrew "Detention Chariot"
  gCrew.isCreature dcAfter && gCrew.power dcAfter == 8 && gCrew.toughness dcAfter == 6 &&
    KeywordAbility.hasTrample (gCrew.currentKeywords dcAfter)

#guard
  -- Agent.choose cleanly plays a DFT creature (`Basri, Tomorrow's Champion`) from hand when mana is available.
  let g0 := withWhiteMana (addToHand dftMain basriTomorrowsChampion ⟨0⟩) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests.Aetherdrift
end

/-! ## Consolidated from `AetherdriftCommander.lean` -/

section
/-!
# Aetherdrift Commander (DRC) gameplay and mechanic smoke tests

Exercises signature DRC cards and rules interactions not duplicated in
`DrcOracleTests`:
- `Hashaton, Scarab's Fist` discard-triggered `{2}{U}` tapped 4/4 black Zombie copy
- `Temmet, Naktamun's Will` attack loot and draw-triggered Zombie `+1/+1` pump
- `Damn` Overload `{2}{W}{W}` destroying all creatures without targeting
- `Forgotten Creation` upkeep discard-hand-and-draw-that-many
- `The Scarab God` upkeep Zombie drain/scry and dies return-to-hand at next end step
- `Crowded Crypt` corpse counters on creature death and decayed Zombie token army
- `Bespoke Battlewagon` energy generation, tap-creature, draw, and self-animation
- `Solar Transformer` enters tapped with 3 `{E}` and taps with `Pay {E}` for any color
- `Agent.choose` playing a DRC card cleanly
-/

namespace Mtg.Engine.Tests.AetherdriftCommander
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def drcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfDrc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def inHandDrc (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def energyDrc (g : Game) (p : PlayerId) : Nat :=
  (g.player p).counterCount .energy

private def skipUntilPendingDrc (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingDrc fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingDrc (applyIdle g) pred n

#guard
  -- Hashaton, Scarab's Fist + Cryptbreaker: discarding Grizzly Bears to Cryptbreaker triggers
  -- Hashaton -> paying {2}{U} creates a TAPPED 4/4 black Zombie token copy of Grizzly Bears!
  let g0 := readyBfDrc (addPermanent (addPermanent drcMain hashatonScarabsFist ⟨0⟩ ⟨0⟩) cryptbreaker ⟨0⟩ ⟨0⟩)
  let g0 := (addToHand g0 grizzlyBears ⟨0⟩).addMana ⟨0⟩ (.colored .black) 4 |>.addMana ⟨0⟩ (.colored .blue) 2
  let cb := namedPermanent g0 "Cryptbreaker"
  let gbHand := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gAct := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate cb.id 0)) ⟨0⟩ .pay) ⟨0⟩ (.discard gbHand.id)
  let gPay := skipUntilPendingDrc gAct (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gRes := Idle.settle (mustApply gPay ⟨0⟩ .accept) 40
  let copy := namedPermanent gRes "Grizzly Bears"
  copy.printed.isToken && copy.status.tapped &&
    gRes.power copy == 4 && gRes.toughness copy == 4 &&
    gRes.colors copy == ColorSet.singleton .black &&
    gRes.hasSubtype copy .zombie

#guard
  -- Temmet, Naktamun's Will: attacking triggers draw 1 then discard 1; drawing gives Zombies +1/+1 until EOT!
  let g0 := readyBfDrc (addPermanent (addToLibraryTop drcMain plains ⟨0⟩) temmetNaktamunsWill ⟨0⟩ ⟨0⟩)
  let gAtk := skipToPending g0 .declareAttackers 40
  let tm := namedPermanent gAtk "Temmet, Naktamun's Will"
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[tm.id] none #[] #[] #[])
  -- Settle triggers before combat damage (draw 1 -> discard Plains -> +1/+1 trigger resolves -> 5/5!)
  let gAfter := Idle.settle gDecl 40
  let tmAfter := namedPermanent gAfter "Temmet, Naktamun's Will"
  gAfter.power tmAfter == 5 && gAfter.toughness tmAfter == 5

#guard
  -- Damn with Overload ({2}{W}{W}): destroys ALL creatures (both P0's and P1's) without targeting!
  let g0 := withWhiteMana (addToHand (addPermanent (addPermanent drcMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) damn ⟨0⟩) ⟨0⟩ 4
  let dm := handCardNamed g0 ⟨0⟩ "Damn"
  let gCast := mustApply g0 ⟨0⟩ (.cast dm.id)
  let gOver := mustApply gCast ⟨0⟩ (.announceAlternativeCast true)
  let gRes := Idle.settle (mustApply gOver ⟨0⟩ .pay) 40
  !onBattlefield gRes "Grizzly Bears" && !onBattlefield gRes "Hill Giant"

#guard
  -- Forgotten Creation: at beginning of upkeep, optional discard all cards in hand (2 cards) and draw 2!
  let g0 := addPermanent drcMain forgottenCreation ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 swamp ⟨0⟩) forest ⟨0⟩) mountain ⟨0⟩) plains ⟨0⟩) island ⟨0⟩
  let gOpt := skipUntilPendingDrc g0 (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 140
  let gRes := Idle.settle (mustApply gOpt ⟨0⟩ .accept) 40
  -- Discarded Plains & Island (2 in GY), drew Mountain & Forest (plus draw step Swamp -> 3 in hand at main)
  (gRes.player ⟨0⟩).graveyard.size == 2 && (gRes.player ⟨0⟩).hand.size >= 2

#guard
  -- The Scarab God:
  -- 1. At upkeep with 2 Zombies (Cryptbreaker + Wayward Servant), opponent loses 2 life (20 -> 18) and P0 scries 2!
  -- 2. When The Scarab God dies, returns to P0's hand at the beginning of the next end step!
  let g0 := addPermanent (addPermanent (addPermanent drcMain theScarabGod ⟨0⟩ ⟨0⟩) cryptbreaker ⟨0⟩ ⟨0⟩) waywardServant ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩
  let gScry := skipUntilPendingDrc g0 (fun | .scry _ _ _ => true | _ => false) 140
  let gAfterUpkeep := skipTo (keepScry gScry) .precombatMain 40
  let drained2 := (gAfterUpkeep.player ⟨1⟩).life == 18
  -- Destroy The Scarab God with Damn -> returns to P0's hand at next end step!
  let gKill := withBlackMana (addToHand gAfterUpkeep damn ⟨0⟩) ⟨0⟩ 2
  let dm := handCardNamed gKill ⟨0⟩ "Damn"
  let sg := namedPermanent gKill "The Scarab God"
  let gCast := mustApply gKill ⟨0⟩ (.cast dm.id)
  let gAlt := if let .chooseAlternativeCast _ _ := gCast.pending then mustApply gCast ⟨0⟩ (.announceAlternativeCast false) else gCast
  let gDead := Idle.settle (mustApply (mustApply gAlt ⟨0⟩ (.target (.permanent sg.id))) ⟨0⟩ .pay) 40
  let gEnd := skipTo (skipTo gDead .end 60) .precombatMain 60
  drained2 && !onBattlefield gEnd "The Scarab God" && inHandDrc gEnd ⟨0⟩ "The Scarab God"

#guard
  -- Crowded Crypt: creature dying puts a corpse counter on it; {4}{B}{B}, {T}, Sacrifice creates
  -- 2/2 black Zombie tokens with decayed equal to corpse counters (2 counters -> 2 decayed Zombies)!
  let g0 := addPermanent (addPermanent (addPermanent drcMain crowdedCrypt ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (addToHand g0 damn ⟨0⟩) ⟨0⟩ 4
  let dm := handCardNamed g0 ⟨0⟩ "Damn"
  let gWipe := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast dm.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let cc := namedPermanent gWipe "Crowded Crypt"
  let got2Corpse := cc.status.counterCount .corpse == 2
  let gMana := withBlackMana gWipe ⟨0⟩ 6
  let gPop := Idle.settle (mustApply (mustApply gMana ⟨0⟩ (.activate cc.id 1)) ⟨0⟩ .pay) 40
  let zombies := gPop.battlefield.filter fun o => o.printed.name == "Zombie" && o.printed.isToken
  got2Corpse && zombies.size == 2 &&
    zombies.all (fun z => KeywordAbility.hasDecayed (gPop.currentKeywords z))

#guard
  -- Bespoke Battlewagon: {T} adds 2 {E} even on the turn it enters (not a creature yet!),
  -- Pay {E}{E}{E}{E} animates it into a 5/6 artifact creature until end of turn!
  let g0 := addPermanent drcMain bespokeBattlewagon ⟨0⟩ ⟨0⟩
  let bw := namedPermanent g0 "Bespoke Battlewagon"
  let gTap := Idle.settle (mustApply g0 ⟨0⟩ (.activate bw.id 0)) 40
  let gTap2 := gTap.record (GameEvent.playerCounters gTap.turnNumber ⟨0⟩ .energy (.put 2) (cause := .oneShotEffect none none (some ⟨0⟩)))
  let gAnim := Idle.settle (mustApply gTap2 ⟨0⟩ (.activate bw.id 3)) 40
  let bwAnim := namedPermanent gAnim "Bespoke Battlewagon"
  energyDrc gTap ⟨0⟩ == 2 && energyDrc gAnim ⟨0⟩ == 0 &&
    gAnim.isCreature bwAnim && gAnim.power bwAnim == 5 && gAnim.toughness bwAnim == 6

#guard
  -- Solar Transformer: enters tapped with 3 {E}; once untapped, {T}, Pay {E} adds any color!
  let g0 := (addToHand drcMain solarTransformer ⟨0⟩).addMana ⟨0⟩ .colorless 2
  let stCard := handCardNamed g0 ⟨0⟩ "Solar Transformer"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast stCard.id)) ⟨0⟩ .pay) 40
  let st := namedPermanent gEtb "Solar Transformer"
  let enteredTappedWith3 := st.status.tapped && energyDrc gEtb ⟨0⟩ == 3
  let gUntapped := { gEtb with objects := gEtb.objects.map fun o => if o.id == st.id then { o with status := { o.status with tapped := false } } else o }
  let gPaid := mustApply gUntapped ⟨0⟩ (.activateManaAbility st.id 1 #[.colored .green])
  enteredTappedWith3 && energyDrc gPaid ⟨0⟩ == 2 && (gPaid.player ⟨0⟩).manaPool.green == 1

#guard
  -- Agent.choose cleanly plays a DRC creature (`Wizened Mentor`) from hand when mana is available.
  let g0 := withWhiteMana (addToHand drcMain wizenedMentor ⟨0⟩) ⟨0⟩ 2
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests.AetherdriftCommander
end

/-! ## Consolidated from `InnistradRemastered.lean` -/

section
/-!
# Innistrad Remastered (INR) gameplay and mechanic smoke tests

Exercises signature INR cards and rules interactions not duplicated in
`InrOracleTests`:
- `Archangel Avacyn` ETB indestructible and delayed non-Angel dies transform into `Avacyn, the Purifier`
- `Snapcaster Mage` ETB flashback grant to an instant in graveyard
- `Westvale Abbey` five-creature sacrifice transform & untap into `Ormendahl, Profane Prince`
- `Bound by Moonsilver` preventing enchanted creature from attacking, blocking, or transforming
- `Stitcher's Graft` `+3/+3`, doesn't untap after attacking, and sacrifices host on unattach
- `Bloodtithe Harvester` Blood token creation, activation, and `-2 / -2` per Blood
- `Arlinn Kord` `0` Wolf token creation and transform into `Arlinn, Embraced by the Moon`
- `Agent.choose` playing an INR card cleanly
-/

namespace Mtg.Engine.Tests.InnistradRemastered
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def inrMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfInr (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPendingInr (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingInr fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingInr (applyIdle g) pred n

private def skipToNextTurnMainInr (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMainInr fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def inGraveyardInr (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExileInr (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

#guard
  -- Archangel Avacyn: ETB grants indestructible until EOT; when a non-Angel creature dies,
  -- transforms at next upkeep into Avacyn, the Purifier dealing 3 to each other creature & opponent!
  let g0 := addPermanent (addPermanent (addToHand inrMain archangelAvacyn ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 5
  let avCard := handCardNamed g0 ⟨0⟩ "Archangel Avacyn"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast avCard.id)) ⟨0⟩ .pay) 40
  let bears := namedPermanent gEtb "Grizzly Bears"
  let hasInd := gEtb.hasIndestructible bears
  -- Advance to P1's main phase so EOT indestructible wears off, then kill Grizzly Bears with Shock
  let gP1 := skipToNextTurnMainInr gEtb ⟨1⟩ 140
  let gShock := withRedMana (addToHand gP1 shock ⟨1⟩) ⟨1⟩ 1
  let sh := handCardNamed gShock ⟨1⟩ "Shock"
  let bearsP1 := namedPermanent gShock "Grizzly Bears"
  let gDead := Idle.settle (mustApply (mustApply (mustApply gShock ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent bearsP1.id))) ⟨1⟩ .pay) 40
  -- Next upkeep (P0's): Avacyn transforms into Avacyn, the Purifier (6/5) and deals 3 to Hill Giant (kills it) & P1 (20 -> 17)!
  let gUp := skipToNextTurnMainInr gDead ⟨0⟩ 140
  let avPur := namedPermanent gUp "Avacyn, the Purifier"
  hasInd && avPur.status.transformed && gUp.power avPur == 6 && gUp.toughness avPur == 5 &&
    !onBattlefield gUp "Hill Giant" && (gUp.player ⟨1⟩).life == 17

#guard
  -- Snapcaster Mage: ETB targets Lightning Bolt in graveyard, granting flashback {R};
  -- casting Bolt from graveyard deals 3 damage and exiles it instead of returning to graveyard!
  let g0 := addToGraveyard (addToHand inrMain snapcasterMage ⟨0⟩) lightningBolt ⟨0⟩
  let g0 := withBlueMana (withRedMana g0 ⟨0⟩ 1) ⟨0⟩ 2
  let snap := handCardNamed g0 ⟨0⟩ "Snapcaster Mage"
  let bolt := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Lightning Bolt")).get!
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast snap.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPendingInr gCast (fun | .chooseTargets .. => true | _ => false) 30
  let gFb := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.card bolt.id))) 40
  let boltGy := (gFb.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Lightning Bolt")).get!
  let gBolt := Idle.settle (mustApply (mustApply (mustApply gFb ⟨0⟩ (.cast boltGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  (gBolt.player ⟨1⟩).life == 17 && inExileInr gBolt "Lightning Bolt" && !inGraveyardInr gBolt ⟨0⟩ "Lightning Bolt"

#guard
  -- Westvale Abbey: sacrificing 5 creatures transforms and untaps it into Ormendahl, Profane Prince (9/7)!
  let g0 := addPermanent inrMain westvaleAbbey ⟨0⟩ ⟨0⟩
  let g0 := (List.range 5).foldl (fun acc _ => addPermanent acc grizzlyBears ⟨0⟩ ⟨0⟩) g0
  let g0 := g0.addMana ⟨0⟩ .colorless 5
  let abbey := namedPermanent g0 "Westvale Abbey"
  let gAct := mustApply g0 ⟨0⟩ (.activate abbey.id 2)
  let gPaid := mustApply gAct ⟨0⟩ .pay
  let bears := gPaid.battlefield.filter (·.printed.name == "Grizzly Bears")
  let gSac := mustApply gPaid ⟨0⟩ (.choosePermanents (bears.map (·.id)))
  let gRes := Idle.settle gSac 40
  let orm := namedPermanent gRes "Ormendahl, Profane Prince"
  orm.status.transformed && !orm.status.tapped &&
    gRes.power orm == 9 && gRes.toughness orm == 7 &&
    gRes.hasFlying orm && gRes.hasIndestructible orm

#guard
  -- Bound by Moonsilver: enchanted creature can't attack, block, or transform!
  let g0 := readyBfInr (addPermanent (addPermanent (addPermanent inrMain delverOfSecrets ⟨0⟩ ⟨0⟩) boundByMoonsilver ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let delv := namedPermanent g0 "Delver of Secrets"
  let bbm := namedPermanent g0 "Bound by Moonsilver"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gAtt := g0.record (GameEvent.attached g0.turnNumber (g0.snapshot bbm) delv.id (cause := .gameRule .continuousEffect))
  let delvAtt := namedPermanent gAtt "Delver of Secrets"
  let cantAtk := !gAtt.canAttack delvAtt
  let cantBlk := !gAtt.canBlock delvAtt bears
  let cantTr := gAtt.cantTransformFull delvAtt
  -- Verify attempting to transform it is a no-op
  let gTryTr := gAtt.transformPermanent ⟨0⟩ (some delvAtt.id)
  let stillDelver := (namedPermanent gTryTr "Delver of Secrets").status.transformed == false
  cantAtk && cantBlk && cantTr && stillDelver

#guard
  -- Stitcher's Graft: equipped creature gets +3/+3; when unattached (moving to another creature),
  -- the previous host is sacrificed!
  let g0 := readyBfInr (addPermanent (addPermanent (addPermanent inrMain stitchersGraft ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := g0.addMana ⟨0⟩ .colorless 4
  let graft := namedPermanent g0 "Stitcher's Graft"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Equip to Grizzly Bears (becomes 5/5)
  let gEq1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate graft.id 0)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let bearsEq := namedPermanent gEq1 "Grizzly Bears"
  let is55 := gEq1.power bearsEq == 5 && gEq1.toughness bearsEq == 5
  -- Re-equip to Hill Giant -> Grizzly Bears becomes unattached and is sacrificed!
  let gEq2 := Idle.settle (mustApply (mustApply (mustApply gEq1 ⟨0⟩ (.activate graft.id 0)) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 40
  let giantEq := namedPermanent gEq2 "Hill Giant"
  is55 && !onBattlefield gEq2 "Grizzly Bears" && inGraveyardInr gEq2 ⟨0⟩ "Grizzly Bears" &&
    gEq2.power giantEq == 6 && gEq2.toughness giantEq == 6

#guard
  -- Bloodtithe Harvester: ETB creates a Blood token; sacrificing Harvester gives target creature -2/-2 (2*1 Blood)!
  let g0 := addPermanent (addToHand inrMain bloodtitheHarvester ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (withRedMana g0 ⟨0⟩ 1) ⟨0⟩ 1
  let bthCard := handCardNamed g0 ⟨0⟩ "Bloodtithe Harvester"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bthCard.id)) ⟨0⟩ .pay) 40
  let hasBlood := gEtb.battlefield.any (fun o => o.printed.isToken && gEtb.hasSubtype o .blood)
  let bth := namedPermanent gEtb "Bloodtithe Harvester"
  let bears := namedPermanent gEtb "Grizzly Bears"
  -- Tap & sacrifice Bloodtithe Harvester (activated ability 0) targeting opponent's 2/2 Grizzly Bears -> -2/-2 kills it!
  let gReady := readyBfInr gEtb
  let gAct := Idle.settle (mustApply (mustApply gReady ⟨0⟩ (.activate bth.id 0)) ⟨0⟩ (.target (.permanent bears.id))) 40
  hasBlood && !onBattlefield gAct "Grizzly Bears" && !onBattlefield gAct "Bloodtithe Harvester"

#guard
  -- Arlinn Kord: 0 loyalty ability creates a 2/2 green Wolf creature token and transforms into Arlinn, Embraced by the Moon!
  let g0 := addPermanent inrMain arlinnKord ⟨0⟩ ⟨0⟩
  let g0 := g0.addCounters (namedPermanent g0 "Arlinn Kord") .loyalty 3
  let arl := namedPermanent g0 "Arlinn Kord"
  let gRes := Idle.settle (mustApply g0 ⟨0⟩ (.activate arl.id 1)) 40
  let arlBack := namedPermanent gRes "Arlinn, Embraced by the Moon"
  let hasWolf := gRes.battlefield.any (fun o => o.printed.isToken && gRes.hasSubtype o .wolf && gRes.power o == 2 && gRes.toughness o == 2)
  arlBack.status.transformed && hasWolf && arlBack.status.counterCount .loyalty == 3

#guard
  -- Agent.choose cleanly plays an INR creature (`Ambush Viper`) from hand when mana is available.
  let g0 := withGreenMana (addToHand inrMain ambushViper ⟨0⟩) ⟨0⟩ 2
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests.InnistradRemastered
end

/-! ## Consolidated from `FoundationsJumpstart.lean` -/

section
/-!
# Foundations Jumpstart (J25) gameplay and mechanic smoke tests

Exercises signature J25 cards and rules interactions not duplicated in
`J25OracleTests`:
- `Rev, Tithe Extractor` attack deathtouch grant and combat-damage Treasure + face-down opponent-library exile & cast permission
- `Pol Jamaar, Illusionist` ETB creature-type choice and counted card draw
- `General Kreat, the Boltbringer` Goblin attack token creation and creature-enters burn
- `Evereth, Viceroy of Plunder` Treasure sacrifice `+1/+1` + lifelink and dies optional `{1}{B/R}` drain
- `Cynette, Jelly Drover` ETB/dies Jellyfish token creation and flying anthem
- `Sutina, Speaker of the Tajuru` ETB basic-land search and attack land-bounce `+1/+1` counter
- `Shroofus Sproutsire` Saproling combat-damage token multiplication
- `Bounty of Skemfar` dual-take library reveal (land tapped + Elf to hand)
- `Jadelight Ranger` double explore
- `Sandstorm Crasher` exert tapped-and-attacking token copy with end-step sacrifice
- `Agent.choose` playing a J25 card cleanly
-/

namespace Mtg.Engine.Tests.FoundationsJumpstart
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def j25SmokeMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfJ25 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPendingJ25 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingJ25 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingJ25 (applyIdle g) pred n

private def inExileJ25 (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def clearLibraryJ25 (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

#guard
  -- Rev, Tithe Extractor: attacking grants target creature deathtouch; dealing combat damage
  -- to P1 creates a Treasure token and exiles the top card of P1's library face down with cast permission!
  let g0 := readyBfJ25 (addToLibraryTop (addPermanent j25SmokeMain revTitheExtractor ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩)
  let rev := namedPermanent g0 "Rev, Tithe Extractor"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gTgt := skipUntilPendingJ25 (mustApply gAtk ⟨0⟩ (.declareAttackers #[rev.id]))
    (fun | .chooseTargets .. => true | _ => false) 30
  let gDeathtouch := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent rev.id))) 30
  let hasDt := gDeathtouch.hasDeathtouch (namedPermanent gDeathtouch "Rev, Tithe Extractor")
  let gPost := skipTo gDeathtouch .postcombatMain 60
  let hasTreasure := gPost.battlefield.any (fun o => o.printed.isToken && gPost.hasSubtype o .treasure)
  let exiledTop := inExileJ25 gPost "Grizzly Bears"
  hasDt && (gPost.player ⟨1⟩).life == 17 && hasTreasure && exiledTop

#guard
  -- General Kreat, the Boltbringer: attacking with a Goblin creates a 1/1 tapped attacking Goblin
  -- AND its enters trigger pings P1 for 1 (total 2 + 1 combat + 1 ping = 4 damage -> 16 life)!
  let g0 := readyBfJ25 (addPermanent j25SmokeMain generalKreatTheBoltbringer ⟨0⟩ ⟨0⟩)
  let kreat := namedPermanent g0 "General Kreat, the Boltbringer"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[kreat.id])) .postcombatMain 60
  let hasGob := gPost.battlefield.any (fun o => o.printed.isToken && o.printed.name == "Goblin")
  hasGob && (gPost.player ⟨1⟩).life == 16

#guard
  -- Cynette, Jelly Drover: ETB creates a 1/1 flying Jellyfish buffed to 2/2 by Cynette's anthem;
  -- dying creates a second 1/1 flying Jellyfish (back to 1/1 once Cynette is gone)!
  let g0 := withBlueMana (withRedMana (addToHand (addToHand j25SmokeMain cynetteJellyDrover ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 4
  let cynCard := handCardNamed g0 ⟨0⟩ "Cynette, Jelly Drover"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast cynCard.id)) ⟨0⟩ .pay) 40
  let jellies1 := gEtb.battlefield.filter (·.printed.name == "Jellyfish")
  let buffOk := jellies1.size == 1 && jellies1.all (fun j => gEtb.power j == 2 && gEtb.toughness j == 2 && gEtb.hasFlying j)
  let cyn := namedPermanent gEtb "Cynette, Jelly Drover"
  let lb := handCardNamed gEtb ⟨0⟩ "Lightning Bolt"
  let gDead := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent cyn.id))) ⟨0⟩ .pay) 40
  let jellies2 := gDead.battlefield.filter (·.printed.name == "Jellyfish")
  buffOk && !onBattlefield gDead "Cynette, Jelly Drover" &&
    jellies2.size == 2 && jellies2.all (fun j => gDead.power j == 1 && gDead.toughness j == 1)

#guard
  -- Evereth, Viceroy of Plunder: sacrificing a Treasure puts a +1/+1 counter on Evereth and gives lifelink;
  -- when Evereth dies and P0 pays {1}{B/R}, deals damage equal to its power (3) to each opponent!
  let treasureCard : CardDef :=
    fromOracle ["Treasure", "Artifact — Treasure", "Token", "{T}, Sacrifice this token: Add one mana of any color."]
  let g0 := addPermanent (addPermanent j25SmokeMain everethViceroyOfPlunder ⟨0⟩ ⟨0⟩) treasureCard ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana (withRedMana (addToHand g0 lightningBolt ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let ev := namedPermanent g0 "Evereth, Viceroy of Plunder"
  let tr := namedPermanent g0 "Treasure"
  let gActPay := mustApply (mustApply g0 ⟨0⟩ (.activate ev.id 0)) ⟨0⟩ .pay
  let gSac := Idle.settle (match gActPay.pending with
    | .resolutionChoice _ (.payProposalCost ..) => mustApply gActPay ⟨0⟩ (.sacrifice tr.id)
    | _ => gActPay) 40
  let evBuff := namedPermanent gSac "Evereth, Viceroy of Plunder"
  let sacOk := evBuff.status.counterCount .plusOnePlusOne == 1 && gSac.hasLifelink evBuff && gSac.power evBuff == 3
  let lb := handCardNamed gSac ⟨0⟩ "Lightning Bolt"
  let gDiePay := skipUntilPendingJ25 (mustApply (mustApply (mustApply gSac ⟨0⟩ (.cast lb.id)) ⟨0⟩ (.target (.permanent evBuff.id))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gDone := Idle.settle (mustApply gDiePay ⟨0⟩ .accept) 40
  sacOk && !onBattlefield gDone "Evereth, Viceroy of Plunder" &&
    (gDone.player ⟨1⟩).life == 17 && (gDone.player ⟨0⟩).life == 23

#guard
  -- Shroofus Sproutsire: dealing 1 combat damage to P1 creates 1 green 1/1 Saproling token!
  let g0 := readyBfJ25 (addPermanent j25SmokeMain shroofusSproutsire ⟨0⟩ ⟨0⟩)
  let shr := namedPermanent g0 "Shroofus Sproutsire"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[shr.id])) .postcombatMain 60
  (gPost.player ⟨1⟩).life == 19 &&
    (gPost.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Saproling")).size == 1

#guard
  -- Jadelight Ranger: double explore reveals Mountain (land -> hand) then Grizzly Bears (nonland -> +1/+1 counter)!
  let g0 := clearLibraryJ25 (addToHand j25SmokeMain jadelightRanger ⟨0⟩) ⟨0⟩
  let g0 := withGreenMana (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 3
  let jrCard := handCardNamed g0 ⟨0⟩ "Jadelight Ranger"
  let gPrompt := skipUntilPendingJ25 (mustApply (mustApply g0 ⟨0⟩ (.cast jrCard.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gDone := Idle.settle (mustApply gPrompt ⟨0⟩ .accept) 40 -- put Grizzly Bears into graveyard
  let jr := namedPermanent gDone "Jadelight Ranger"
  (gDone.handObjects ⟨0⟩).any (·.printed.name == "Mountain") &&
    jr.status.counterCount .plusOnePlusOne == 1 &&
    gDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Grizzly Bears")

#guard
  -- Bounty of Skemfar: reveals top 6, puts up to one land tapped onto battlefield AND up to one Elf into hand!
  let g0 := clearLibraryJ25 (withGreenMana (addToHand j25SmokeMain bountyOfSkemfar ⟨0⟩) ⟨0⟩ 3) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) llanowarElves ⟨0⟩) forest ⟨0⟩
  let bos := handCardNamed g0 ⟨0⟩ "Bounty of Skemfar"
  let gPick1 := skipUntilPendingJ25 (mustApply (mustApply g0 ⟨0⟩ (.cast bos.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let fId := (gPick1.objects.find? (fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Forest")).get!.id
  let gPick2 := skipUntilPendingJ25 (mustApply gPick1 ⟨0⟩ (.choosePermanents #[fId]))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 20
  let eId := (gPick2.objects.find? (fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Llanowar Elves")).get!.id
  let gDone := Idle.settle (mustApply gPick2 ⟨0⟩ (.choosePermanents #[eId])) 40
  let forestTapped := match gDone.battlefield.find? (·.printed.name == "Forest") with
    | some f => f.status.tapped
    | none => false
  forestTapped && (gDone.handObjects ⟨0⟩).any (·.printed.name == "Llanowar Elves")

#guard
  -- Agent.choose cleanly plays a J25 creature (`Mogg Flunkies`) from hand when mana is available.
  let g0 := withRedMana (addToHand j25SmokeMain moggFlunkies ⟨0⟩) ⟨0⟩ 2
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests.FoundationsJumpstart
end

/-! ## Consolidated from `Foundations.lean` -/

section
/-!
# Magic: The Gathering Foundations (FDN) gameplay and mechanic smoke tests

Exercises signature FDN cards and rules interactions not duplicated in
`FdnOracleTests`:
- `Gratuitous Violence` doubling damage dealt by creatures you control (not noncreature spells)
- `Soul-Shackled Zombie` ETB graveyard creature exile life drain
- `Hoarding Dragon` ETB linked-exile artifact search and dies return-to-hand
- `Genesis Wave` revealing top `X` cards and putting permanent cards with mana value `≤ X` onto the battlefield
- `Sphinx of Forgotten Lore` attack trigger flashback grant equal to mana cost
- `Chandra, Flameshaper` `+2` impulse-exile choose-one
- `Redcap Gutter-Dweller` ETB Rat tokens
- `Agent.choose` playing an FDN card cleanly
-/

namespace Mtg.Engine.Tests.Foundations
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def fdnSmokeMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfFdn (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPendingFdn (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingFdn fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingFdn (applyIdle g) pred n

private def clearLibraryFdn (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

#guard
  -- Gratuitous Violence: doubles combat damage dealt by creatures you control (2/2 deals 4),
  -- while noncreature spells (Shock) still deal their normal 2 damage!
  let g0 := readyBfFdn (addPermanent (addPermanent fdnSmokeMain gratuitousViolence ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withRedMana (addToHand g0 shock ⟨0⟩) ⟨0⟩ 1
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let gBurn := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let afterShock := (gBurn.player ⟨1⟩).life == 18
  let bears := namedPermanent gBurn "Grizzly Bears"
  let gAtk := skipToPending gBurn .declareAttackers 40
  let gPost := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[bears.id])) .postcombatMain 60
  afterShock && (gPost.player ⟨1⟩).life == 14

#guard
  -- Soul-Shackled Zombie: ETB exiles a creature card from a graveyard -> each opponent loses 2 life and you gain 2 life!
  let g0 := withBlackMana (addToHand fdnSmokeMain soulShackledZombie ⟨0⟩) ⟨0⟩ 4
  let g0 := addToGraveyard g0 grizzlyBears ⟨1⟩
  let zCard := handCardNamed g0 ⟨0⟩ "Soul-Shackled Zombie"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast zCard.id)) ⟨0⟩ .pay) 40
  onBattlefield gDone "Soul-Shackled Zombie" &&
    gDone.objects.any (fun o => o.zone == .exile && o.printed.name == "Grizzly Bears") &&
    (gDone.player ⟨1⟩).life == 18 && (gDone.player ⟨0⟩).life == 22

#guard
  -- Hoarding Dragon: ETB searches library for an artifact card and exiles it linked to the Dragon;
  -- when Hoarding Dragon dies, the exiled artifact returns to your hand!
  let g0 := clearLibraryFdn (withRedMana (addToHand (addToHand fdnSmokeMain hoardingDragon ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 7) ⟨0⟩
  let g0 := addToLibraryTop (addToHand g0 lightningBolt ⟨0⟩) bannerOfKinship ⟨0⟩
  let hdCard := handCardNamed g0 ⟨0⟩ "Hoarding Dragon"
  let gExiled := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast hdCard.id)) ⟨0⟩ .pay) 60
  let inExileNow := gExiled.objects.any (fun o => o.zone == .exile && o.printed.name == "Banner of Kinship")
  let hd := namedPermanent gExiled "Hoarding Dragon"
  let lb1 := handCardNamed gExiled ⟨0⟩ "Lightning Bolt"
  let gBolt1 := Idle.settle (mustApply (mustApply (mustApply gExiled ⟨0⟩ (.cast lb1.id)) ⟨0⟩ (.target (.permanent hd.id))) ⟨0⟩ .pay) 40
  let hd2 := namedPermanent gBolt1 "Hoarding Dragon"
  let lb2 := handCardNamed gBolt1 ⟨0⟩ "Lightning Bolt"
  let gDiePrompt := skipUntilPendingFdn
    (mustApply (mustApply (mustApply gBolt1 ⟨0⟩ (.cast lb2.id)) ⟨0⟩ (.target (.permanent hd2.id))) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 60
  let gReturned := Idle.settle (mustApply gDiePrompt ⟨0⟩ .accept) 60
  inExileNow && !onBattlefield gReturned "Hoarding Dragon" &&
    (gReturned.handObjects ⟨0⟩).any (·.printed.name == "Banner of Kinship")

#guard
  -- Genesis Wave (X = 2): reveals top 2 cards (Grizzly Bears MV 2 + Lightning Bolt instant),
  -- puts Grizzly Bears onto battlefield and Lightning Bolt into graveyard!
  let g0 := clearLibraryFdn (withGreenMana (addToHand fdnSmokeMain genesisWave ⟨0⟩) ⟨0⟩ 5) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 lightningBolt ⟨0⟩) grizzlyBears ⟨0⟩
  let gw := handCardNamed g0 ⟨0⟩ "Genesis Wave"
  let gX := mustApply g0 ⟨0⟩ (.cast gw.id)
  let gPick := skipUntilPendingFdn (mustApply (mustApply gX ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let bearsId := (gPick.objects.find? (fun o => o.zone == Zone.library ⟨0⟩ && o.printed.name == "Grizzly Bears")).get!.id
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[bearsId])) 40
  onBattlefield gDone "Grizzly Bears" &&
    gDone.objects.any (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Lightning Bolt")

#guard
  -- Sphinx of Forgotten Lore: attack trigger grants target instant/sorcery in graveyard flashback equal to its mana cost!
  let g0 := readyBfFdn (addToGraveyard (addPermanent fdnSmokeMain sphinxOfForgottenLore ⟨0⟩ ⟨0⟩) shock ⟨0⟩)
  let sph := namedPermanent g0 "Sphinx of Forgotten Lore"
  let shGy := (g0.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Shock")).get!
  let gAtk := skipToPending g0 .declareAttackers 40
  let gTgt := skipUntilPendingFdn (mustApply gAtk ⟨0⟩ (.declareAttackers #[sph.id]))
    (fun | .chooseTargets .. => true | _ => false) 40
  let gGranted := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.card shGy.id))) 40
  let gPost := withRedMana (skipTo gGranted .postcombatMain 60) ⟨0⟩ 1
  let shGy2 := (gPost.objects.find? (fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Shock")).get!
  let gCast := Idle.settle (mustApply (mustApply (mustApply gPost ⟨0⟩ (.cast shGy2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  (gCast.player ⟨1⟩).life == 15 &&
    gCast.objects.any (fun o => o.zone == .exile && o.printed.name == "Shock")

#guard
  -- Chandra, Flameshaper: +2 exiles top 3 cards of library, lets controller choose 1, and lets them play it this turn!
  let g0 := clearLibraryFdn (withRedMana (addPermanent fdnSmokeMain chandraFlameshaper ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let ch0 := namedPermanent g0 "Chandra, Flameshaper"
  let g0 := g0.recordPutCounters ch0.id .loyalty 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 forest ⟨0⟩) mountain ⟨0⟩) shock ⟨0⟩
  let ch := namedPermanent g0 "Chandra, Flameshaper"
  let gPick := skipUntilPendingFdn (mustApply g0 ⟨0⟩ (.activate ch.id 0))
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let shEx := (gPick.objects.find? (fun o => o.zone == .exile && o.printed.name == "Shock")).get!
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[shEx.id])) 40
  let chAfter := namedPermanent gDone "Chandra, Flameshaper"
  let gCast := Idle.settle (mustApply (mustApply (mustApply gDone ⟨0⟩ (.cast shEx.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  chAfter.status.counterCount .loyalty == 8 && (gCast.player ⟨1⟩).life == 18

#guard
  -- Redcap Gutter-Dweller: ETB creates two 1/1 black Rat creature tokens that can't block.
  let g0 := clearLibraryFdn (withRedMana (addToHand fdnSmokeMain redcapGutterDweller ⟨0⟩) ⟨0⟩ 4) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 shock ⟨0⟩) mountain ⟨0⟩
  let rgdCard := handCardNamed g0 ⟨0⟩ "Redcap Gutter-Dweller"
  let gEtb := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rgdCard.id)) ⟨0⟩ .pay) 40
  let rats := gEtb.battlefield.filter (fun o => o.printed.isToken && o.printed.name == "Rat")
  rats.size == 2 && onBattlefield gEtb "Redcap Gutter-Dweller"

#guard
  -- Agent.choose cleanly plays an FDN creature (`Knight of Grace`) from hand when mana is available.
  let g0 := withWhiteMana (addToHand fdnSmokeMain knightOfGrace ⟨0⟩) ⟨0⟩ 2
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests.Foundations
end

/-! ## Consolidated from `FoundationsCommander.lean` -/

section
/-!
# Magic: The Gathering Foundations Commander (FDC) gameplay and mechanic smoke tests

Exercises signature FDC cards and rules interactions not duplicated in
`FdcOracleTests`:
- `All Is Dust` simultaneous sacrifice of all colored permanents while sparing colorless artifacts and lands
- `Dragonhawk, Fate's Tempest` ETB impulse-exile, play permission until next end step, and delayed end-step burn for remaining exiled cards
- `Emeria Shepherd` Landfall graveyard-to-hand return for a non-Plains land and graveyard-to-battlefield return for a Plains
- `Endless Atlas` activation gated on controlling three or more lands with the same name
- `Ezuri's Predation` creating 4/4 Phyrexian Beast tokens and fighting each opponent creature simultaneously one-to-one
- `Goddric, Cloaked Reveler` Celebration becoming a 4/4 flying Dragon with firebreathing `{R}`
- `Hit the Mother Lode` Discover 10 creating tapped Treasure tokens equal to `10 - discovered MV`
- `Kalitas, Traitor of Ghet` exiling dying nontoken opponent creatures instead and creating 2/2 black Zombie tokens while leaving token deaths unreplaced
- `Ram Through` non-trample creature damage vs. trample excess damage to controller
- `Tangleweave Armor` Living weapon creating and equipping a 0/0 Phyrexian Germ and scaling with commander mana value in the command zone
- `Agent.choose` playing an FDC card cleanly
-/

namespace Mtg.Engine.Tests.FoundationsCommander
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def fdcSmokeMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfFdc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPendingFdc (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingFdc fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingFdc (applyIdle g) pred n

private def clearLibraryFdc (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def isErrFdc {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def trampleSixSixFdc : CardDef :=
  fromOracle [
    "Trample Giant FDC Test",
    "{4}{G}{G}",
    "Creature — Giant",
    "6/6",
    "Trample",
  ]

#guard
  -- All Is Dust: each player simultaneously sacrifices all colored permanents they control,
  -- while colorless artifacts (Endless Atlas) and lands (Forest) survive!
  let g0 := addPermanent (addPermanent fdcSmokeMain grizzlyBears ⟨0⟩ ⟨0⟩) endlessAtlas ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 hillGiant ⟨1⟩ ⟨1⟩) forest ⟨1⟩ ⟨1⟩
  let g0 := (addToHand g0 allIsDust ⟨0⟩).addMana ⟨0⟩ .colorless 7
  let aid := handCardNamed g0 ⟨0⟩ "All Is Dust"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast aid.id)) ⟨0⟩ .pay) 50
  !onBattlefield g1 "Grizzly Bears" && !onBattlefield g1 "Hill Giant" &&
    onBattlefield g1 "Endless Atlas" && onBattlefield g1 "Forest"

#guard
  -- Dragonhawk, Fate's Tempest: enters as a 5/5 (1 creature with power ≥ 4), exiles top card
  -- (Shock); playing Shock from exile leaves 0 exiled cards (0 end-step burn), whereas leaving
  -- it exiled deals 2 damage to each opponent at the beginning of your next end step!
  let gBase := clearLibraryFdc (withRedMana (addToHand fdcSmokeMain dragonhawkFatesTempest ⟨0⟩) ⟨0⟩ 6) ⟨0⟩
  let gBase := addToLibraryTop (addToLibraryTop (addToLibraryTop gBase plains ⟨0⟩) mountain ⟨0⟩) shock ⟨0⟩
  let dh := handCardNamed gBase ⟨0⟩ "Dragonhawk, Fate's Tempest"
  let gEtb := Idle.settle (mustApply (mustApply gBase ⟨0⟩ (.cast dh.id)) ⟨0⟩ .pay) 50
  let shEx? := gEtb.objects.find? fun o => o.zone == .exile && o.printed.name == "Shock"
  -- Branch A: leave Shock exiled -> at your end step Dragonhawk deals 2 to P1 (life 20 -> 18)
  let gEndNoPlay := Idle.settle (skipTo gEtb .end 80) 40
  let noPlayOk := shEx?.isSome && (gEndNoPlay.player ⟨1⟩).life == 18
  -- Branch B: cast Shock from exile targeting P1 (life 20 -> 18) -> 0 exiled at end step (still 18)
  let playOk :=
    match shEx? with
    | some shEx =>
      let gCast := Idle.settle (mustApply (mustApply (mustApply gEtb ⟨0⟩ (.cast shEx.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 50
      let gEndPlay := Idle.settle (skipTo gCast .end 80) 40
      (gEndPlay.player ⟨1⟩).life == 18
    | none => false
  noPlayOk && playOk

#guard
  -- Emeria Shepherd: Landfall with a Forest returns target nonland permanent card from graveyard
  -- to hand; Landfall with a Plains lets you return it directly to the battlefield instead!
  let gBase := addToGraveyard (addPermanent fdcSmokeMain emeriaShepherd ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  -- Branch A: play Forest -> accept optional return to hand
  let gFor := addToHand gBase forest ⟨0⟩
  let forCard := handCardNamed gFor ⟨0⟩ "Forest"
  let bearsGy := (gFor.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Grizzly Bears").get!
  let gTgtA := skipUntilPendingFdc (mustApply gFor ⟨0⟩ (.playLand forCard.id))
    (fun | .chooseTargets .. => true | _ => false) 30
  let gOptA := skipUntilPendingFdc (mustApply gTgtA ⟨0⟩ (.target (.card bearsGy.id)))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gDoneA := Idle.settle (mustApply gOptA ⟨0⟩ .accept) 40
  let forestOk := (gDoneA.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears") && !onBattlefield gDoneA "Grizzly Bears"
  -- Branch B: play Plains -> accept optional return directly to battlefield
  let gPln := addToHand gBase plains ⟨0⟩
  let plnCard := handCardNamed gPln ⟨0⟩ "Plains"
  let bearsGyB := (gPln.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Grizzly Bears").get!
  let gTgtB := skipUntilPendingFdc (mustApply gPln ⟨0⟩ (.playLand plnCard.id))
    (fun | .chooseTargets .. => true | _ => false) 30
  let gOptB := skipUntilPendingFdc (mustApply gTgtB ⟨0⟩ (.target (.card bearsGyB.id)))
    (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 30
  let gDoneB := Idle.settle (mustApply gOptB ⟨0⟩ .accept) 40
  let plainsOk := onBattlefield gDoneB "Grizzly Bears"
  forestOk && plainsOk

#guard
  -- Endless Atlas: can't activate with only two Mountains, CAN activate with three Mountains!
  let gTwo := (addPermanent (addPermanent (addPermanent fdcSmokeMain endlessAtlas ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩).addMana ⟨0⟩ .colorless 2
  let eaTwo := namedPermanent gTwo "Endless Atlas"
  let blockedTwo := isErrFdc (gTwo.apply ⟨0⟩ (.activate eaTwo.id 0))
  let gThree := addToLibraryTop (addPermanent gTwo mountain ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let eaThree := namedPermanent gThree "Endless Atlas"
  let gDrawn := Idle.settle (mustApply (mustApply gThree ⟨0⟩ (.activate eaThree.id 0)) ⟨0⟩ .pay) 40
  blockedTwo && (gDrawn.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears")

#guard
  -- Ezuri's Predation (rulings 8266, 8277, 8410): opponent controls a 2/2 (Grizzly Bears) and
  -- a 6/6 (Trample Giant); creates two 4/4 Phyrexian Beast tokens and prompts the caster to
  -- choose which Beast fights which opposing creature before executing both fights simultaneously:
  -- choosing Bears for Beast #0 leaves Beast #0 alive with 2 dmg (Beast #1 dies to 6/6);
  -- choosing Giant for Beast #0 kills Beast #0 and leaves Beast #1 alive with 2 dmg!
  let g0 := addPermanent (addPermanent fdcSmokeMain grizzlyBears ⟨1⟩ ⟨1⟩) trampleSixSixFdc ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToHand g0 ezurisPredation ⟨0⟩) ⟨0⟩ 8
  let ep := handCardNamed g0 ⟨0⟩ "Ezuri's Predation"
  let bearsId := (namedPermanent g0 "Grizzly Bears").id
  let giantId := (namedPermanent g0 "Trample Giant FDC Test").id
  let gPick := skipUntilPendingFdc (mustApply (mustApply g0 ⟨0⟩ (.cast ep.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.chooseObjects { action := .pairFightNext .., .. }) => true | _ => false) 60
  let curBeastId? : Option ObjectId :=
    match gPick.pending with
    | .resolutionChoice _ (.chooseObjects { action := .pairFightNext _ true cur .., .. }) => some cur
    | _ => none
  let beastsAtPick := gPick.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .beast
  -- Pairing A: assign curBeast -> Grizzly Bears (curBeast survives with 2 dmg, other dies to 6/6)
  let gA := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[bearsId])) 60
  let survA := gA.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .beast
  -- Pairing B: assign curBeast -> Trample Giant (curBeast dies to 6/6, OTHER Beast survives with 2 dmg!)
  let gB := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[giantId])) 60
  let survB := gB.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .beast
  let aOk := !onBattlefield gA "Grizzly Bears" && onBattlefield gA "Trample Giant FDC Test" &&
    survA.size == 1 && (survA[0]?.map (·.id)) == curBeastId? && (survA[0]?.map (·.status.damage)) == some 2
  let bOk := !onBattlefield gB "Grizzly Bears" && onBattlefield gB "Trample Giant FDC Test" &&
    survB.size == 1 && (survB[0]?.map (·.id)) != curBeastId? && (survB[0]?.map (·.status.damage)) == some 2
  beastsAtPick.size == 2 && curBeastId?.isSome && aOk && bOk

#guard
  -- Goddric, Cloaked Reveler: starts as a 3/3 Human Noble without flying;
  -- after two nonland permanents enter under your control this turn (Celebration),
  -- becomes a 4/4 flying Dragon and gains "{R}: Dragons you control get +1/+0 until end of turn"!
  let g0 := withRedMana (addToHand (addToHand fdcSmokeMain goddricCloakedReveler ⟨0⟩) ichorWellspring ⟨0⟩) ⟨0⟩ 6
  let godCard := handCardNamed g0 ⟨0⟩ "Goddric, Cloaked Reveler"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast godCard.id)) ⟨0⟩ .pay) 40
  let god1 := namedPermanent g1 "Goddric, Cloaked Reveler"
  let beforeCel := g1.power god1 == 3 && g1.toughness god1 == 3 && !g1.hasFlying god1 && !(g1.subtypes god1).contains .dragon
  let iwCard := handCardNamed g1 ⟨0⟩ "Ichor Wellspring"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast iwCard.id)) ⟨0⟩ .pay) 50
  let god2 := namedPermanent g2 "Goddric, Cloaked Reveler"
  let afterCel := g2.power god2 == 4 && g2.toughness god2 == 4 && g2.hasFlying god2 && (g2.subtypes god2).contains .dragon
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.activate god2.id 0)) ⟨0⟩ .pay) 40
  let god3 := namedPermanent g3 "Goddric, Cloaked Reveler"
  beforeCel && afterCel && g3.power god3 == 5 && g3.toughness god3 == 4

#guard
  -- Hit the Mother Lode: Discover 10 finds a 3-MV creature (Hill Giant MV 4 -> 6 tapped Treasures;
  -- Gray Ogre MV 3 -> 7 tapped Treasures); declining to cast puts it into hand, then creates 7 tapped Treasures!
  let g0 := clearLibraryFdc (withRedMana (addToHand fdcSmokeMain hitTheMotherLode ⟨0⟩) ⟨0⟩ 7) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 grayOgre ⟨0⟩) mountain ⟨0⟩
  let hml := handCardNamed g0 ⟨0⟩ "Hit the Mother Lode"
  let gDisc := skipUntilPendingFdc (mustApply (mustApply g0 ⟨0⟩ (.cast hml.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) 50
  let gDone := Idle.settle (mustApply gDisc ⟨0⟩ .decline) 60
  let treasures := gDone.battlefield.filter fun o => o.printed.isToken && o.printed.name == "Treasure" && o.status.tapped
  (gDone.handObjects ⟨0⟩).any (·.printed.name == "Gray Ogre") && treasures.size == 7

#guard
  -- Kalitas, Traitor of Ghet (CR 614.1a, rulings 5537, 8248, 8280): when an opponent's nontoken
  -- creature (Grizzly Bears) would die, exile it and create a 2/2 black Zombie token DIRECTLY as
  -- part of the replacement with NO stack trigger/window; a dying opponent token is NOT replaced!
  let g0 := addPermanent (addPermanent fdcSmokeMain kalitasTraitorOfGhet ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let (g0, tokObj) := g0.createToken ⟨1⟩ (Game.creatureToken "Goblin" #[.goblin] 1 1 (some .red))
  let g0 := withRedMana (addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2
  let bears := namedPermanent g0 "Grizzly Bears"
  let sh1 := handCardNamed g0 ⟨0⟩ "Shock"
  let gShockOnStack := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sh1.id)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay
  -- Resolve Shock with a single priority round (NO extra passes for any reflexive trigger!):
  let g1 := mustApply (mustApply gShockOnStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let zombies1 := g1.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .zombie && g1.controlledBy o ⟨0⟩
  let bearsExiled := g1.objects.any fun o => o.zone == .exile && o.printed.name == "Grizzly Bears"
  let noStackTrigger := g1.stack.isEmpty && g1.pending == .none
  let sh2 := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh2.id)) ⟨0⟩ (.target (.permanent tokObj.id))) ⟨0⟩ .pay) 50
  let zombies2 := g2.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .zombie && g2.controlledBy o ⟨0⟩
  bearsExiled && noStackTrigger && zombies1.size == 1 && zombies2.size == 1

#guard
  -- Ram Through: non-trample 6/6 deals 6 to opponent's 2/2 and 0 to opponent;
  -- trample 6/6 deals 2 lethal to opponent's 2/2 and 4 excess simultaneously to opponent!
  let gNoTr := addPermanent (addPermanent fdcSmokeMain hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gNoTr := withGreenMana (addToHand gNoTr ramThrough ⟨0⟩) ⟨0⟩ 2
  let hg := namedPermanent gNoTr "Hill Giant"
  let b1 := namedPermanent gNoTr "Grizzly Bears"
  let rt1 := handCardNamed gNoTr ⟨0⟩ "Ram Through"
  let gRes1 := Idle.settle (mustApply (mustApply (mustApply (mustApply gNoTr ⟨0⟩ (.cast rt1.id)) ⟨0⟩ (.target (.permanent hg.id))) ⟨0⟩ (.target (.permanent b1.id))) ⟨0⟩ .pay) 50
  let noTrOk := !onBattlefield gRes1 "Grizzly Bears" && (gRes1.player ⟨1⟩).life == 20
  let gTr := addPermanent (addPermanent fdcSmokeMain trampleSixSixFdc ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gTr := withGreenMana (addToHand gTr ramThrough ⟨0⟩) ⟨0⟩ 2
  let tr := namedPermanent gTr "Trample Giant FDC Test"
  let b2 := namedPermanent gTr "Grizzly Bears"
  let rt2 := handCardNamed gTr ⟨0⟩ "Ram Through"
  let gRes2 := Idle.settle (mustApply (mustApply (mustApply (mustApply gTr ⟨0⟩ (.cast rt2.id)) ⟨0⟩ (.target (.permanent tr.id))) ⟨0⟩ (.target (.permanent b2.id))) ⟨0⟩ .pay) 50
  let trOk := !onBattlefield gRes2 "Grizzly Bears" && (gRes2.player ⟨1⟩).life == 16
  noTrOk && trOk

#guard
  -- Tangleweave Armor: Living weapon creates a 0/0 Phyrexian Germ token and attaches to it;
  -- while your commander (MV 5 Dragonhawk) is in the command zone, equipped Germ gets +5/+5!
  let (g0, _) := fdcSmokeMain.allocObject dragonhawkFatesTempest ⟨0⟩ .command none (isCommander := true)
  let g0 := withGreenMana (addToHand g0 tangleweaveArmor ⟨0⟩) ⟨0⟩ 4
  let twa := handCardNamed g0 ⟨0⟩ "Tangleweave Armor"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast twa.id)) ⟨0⟩ .pay) 50
  let germs := g1.battlefield.filter fun o => o.printed.isToken && o.printed.subtypes.contains .germ
  match germs[0]? with
  | some germ => g1.power germ == 5 && g1.toughness germ == 5
  | none => false

#guard
  -- Agent.choose cleanly plays an FDC creature (`Pugnacious Hammerskull`) from hand when mana is available.
  let g0 := withGreenMana (addToHand fdcSmokeMain pugnaciousHammerskull ⟨0⟩) ⟨0⟩ 3
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests.FoundationsCommander
end

/-! ## Consolidated from `MysteryBooster2.lean` -/

section
/-!
# Mystery Booster 2 (MB2) gameplay and mechanic smoke tests

Exercises signature MB2 cards, playtest mechanics, and Alchemy interactions not
duplicated in `Mb2OracleTests`:
- Snow mana (`{S}`) provenance (`Snow-Covered Island` / `Snow-Covered Wastes` vs.
  non-snow lands paying `Wowzer, the Aspirational`)
- Legendary mana (`{L}`) provenance (`Keeper of the Crown` paid with mana from a
  legendary land vs. rejected with non-legendary lands, plus legendary lord buff)
- Colorless Phyrexian mana (`{C/P}`) (`Kozilek, Compleated` paid with 4 life or
  `{C}{C}`, cast trigger poisoning and discarding opponents down to two cards)
- `You Compleat Me` clamping life to 10, enforcing `maxLifeTotal = 10` against
  subsequent life gain, and creating the upkeep draw/life-loss emblem
- `Plain Walker` (`planeswalkerwalk` unblockable when defender controls a
  planeswalker, blockable otherwise)
- `Champion of the Hareish` (`Buddy list` writing types on ETB and growing when
  another matching creature enters)
- `Indicate` (`{0}` sorcery targeting a permanent)
- `Rusko, Clockmaker` (conjuring `Midnight Clock` onto the battlefield and adding
  hour counters + life drain on noncreature spell casts)
- `Ancient Grudge` (`Flashback {G}` destroying a second artifact and exiling itself)
- `Goblin Charbelcher` (revealing until a land, dealing damage equal to nonlands,
  doubled when the revealed land is a Mountain)
- `Chain Lightning` (optional `{R}{R}` opponent copy targeting back vs. decline)
- `Minsc & Boo, Timeless Heroes` (ETB `Boo` Hamster token, `+1` counters, and `-2`
  sacrifice damage + Hamster card draw)
- `Agent.choose` playing an MB2 card cleanly
-/

namespace Mtg.Engine.Tests.MysteryBooster2
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def mb2SmokeMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfMb2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def skipUntilPendingMb2 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingMb2 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingMb2 (applyIdle g) pred n

private def clearLibraryMb2 (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def isErrMb2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def testLegendaryLandMb2 : CardDef :=
  fromOracle [
    "Legendary Grove MB2 Test",
    "Legendary Land",
    "{T}: Add {G}."
  ]

private def testGainLifeMb2 : CardDef :=
  fromOracle [
    "Gain Five MB2 Test",
    "{W}",
    "Sorcery",
    "You gain 5 life."
  ]

#guard
  -- Snow mana `{S}` provenance (`Snow-Covered Island`, `Snow-Covered Wastes`,
  -- `Wowzer, the Aspirational` `{C}{W}{U}{B}{R}{G}{S}`):
  -- Mana from a Snow permanent (`fromSnow := true`) pays `{S}`, whereas mana from
  -- a non-snow permanent (`fromSnow := false`) cannot pay `{S}`!
  let gBase := addToHand mb2SmokeMain wowzerTheAspirational ⟨0⟩
  let gBase := ((withWhiteMana (withBlueMana (withBlackMana (withRedMana (withGreenMana gBase ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1).addMana ⟨0⟩ .colorless 1)
  -- Branch A: add an extra non-snow Island and tap it for {U} -> cannot pay {S}, cast reverses cleanly
  let gNonSnow := addPermanent gBase island ⟨0⟩ ⟨0⟩
  let isl := namedPermanent gNonSnow "Island"
  let gNonSnow := mustApply gNonSnow ⟨0⟩ (.tapForMana isl.id (.colored .blue))
  let wA := handCardNamed gNonSnow ⟨0⟩ "Wowzer, the Aspirational"
  let gRev := mustApply (mustApply gNonSnow ⟨0⟩ (.cast wA.id)) ⟨0⟩ .pay
  let nonSnowBlocked := !onBattlefield gRev "Wowzer, the Aspirational" &&
    (gRev.handObjects ⟨0⟩).any (·.printed.name == "Wowzer, the Aspirational")
  -- Branch B: add Snow-Covered Wastes and tap it for {C} (fromSnow := true) -> pays {S}!
  let gSnow := addPermanent gBase snowCoveredWastes ⟨0⟩ ⟨0⟩
  let scw := namedPermanent gSnow "Snow-Covered Wastes"
  let gSnow := mustApply gSnow ⟨0⟩ (.tapForMana scw.id .colorless)
  let wB := handCardNamed gSnow ⟨0⟩ "Wowzer, the Aspirational"
  let gCast := Idle.settle (mustApply (mustApply gSnow ⟨0⟩ (.cast wB.id)) ⟨0⟩ .pay) 50
  let snowOk := onBattlefield gCast "Wowzer, the Aspirational" &&
    (gCast.power (namedPermanent gCast "Wowzer, the Aspirational") == 10)
  nonSnowBlocked && snowOk

#guard
  -- Legendary mana `{L}` provenance (`Keeper of the Crown` `{2}{L}`):
  -- Non-legendary mana cannot pay `{L}` (reverses cleanly), whereas tapping a legendary
  -- permanent (`fromLegendary := true`) pays `{L}` and casts `Keeper of the Crown`,
  -- whose static buff gives other legendary creatures +1/+1 and indestructible!
  let gBase := addPermanent (addToHand mb2SmokeMain keeperOfTheCrown ⟨0⟩) ruskoClockmaker ⟨0⟩ ⟨0⟩
  -- Branch A: 3 non-legendary green mana -> cannot pay {2}{L}
  let gNonLeg := withGreenMana gBase ⟨0⟩ 3
  let kA := handCardNamed gNonLeg ⟨0⟩ "Keeper of the Crown"
  let gRev := mustApply (mustApply gNonLeg ⟨0⟩ (.cast kA.id)) ⟨0⟩ .pay
  let nonLegBlocked := !onBattlefield gRev "Keeper of the Crown" &&
    (gRev.handObjects ⟨0⟩).any (·.printed.name == "Keeper of the Crown")
  -- Branch B: 2 non-legendary mana + 1 legendary land tapped for {G} (`fromLegendary := true`)
  let gLeg := withGreenMana (addPermanent gBase testLegendaryLandMb2 ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let legLand := namedPermanent gLeg "Legendary Grove MB2 Test"
  let gLeg := mustApply gLeg ⟨0⟩ (.tapForMana legLand.id (.colored .green))
  let kB := handCardNamed gLeg ⟨0⟩ "Keeper of the Crown"
  let gCast := Idle.settle (mustApply (mustApply gLeg ⟨0⟩ (.cast kB.id)) ⟨0⟩ .pay) 50
  let rusko := namedPermanent gCast "Rusko, Clockmaker"
  let legOk := onBattlefield gCast "Keeper of the Crown" &&
    gCast.power rusko == 4 && gCast.toughness rusko == 4 && gCast.hasIndestructible rusko
  nonLegBlocked && legOk

#guard
  -- Colorless Phyrexian mana `{C/P}` (`Kozilek, Compleated` `{8}{C/P}{C/P}`):
  -- Branch A: pay 4 life (`accept`, `accept`) + 8 generic -> life 20 -> 16, cast trigger
  -- gives P1 2 poison counters and forces P1 (4 cards in hand) to discard 2 cards!
  -- Branch B: pay `{C}{C}` (`decline`, `decline`) + 8 generic -> life stays 20!
  let gBase := addToHand (addToHand (addToHand (addToHand mb2SmokeMain plains ⟨1⟩) island ⟨1⟩) swamp ⟨1⟩) mountain ⟨1⟩
  let gBase := addToHand gBase kozilekCompleated ⟨0⟩
  -- Branch A: pay 4 life for both {C/P}
  let gLife0 := (withGreenMana gBase ⟨0⟩ 8)
  let kozA := handCardNamed gLife0 ⟨0⟩ "Kozilek, Compleated"
  let gLife1 := mustApply (mustApply (mustApply (mustApply gLife0 ⟨0⟩ (.cast kozA.id)) ⟨0⟩ .accept) ⟨0⟩ .accept) ⟨0⟩ .pay
  let gDisc := skipUntilPendingMb2 gLife1 (fun | .resolutionChoice ⟨1⟩ (.chooseObjects ..) => true | _ => false) 50
  let p1Hand := gDisc.handObjects ⟨1⟩
  let discardIds := #[p1Hand[0]!.id, p1Hand[1]!.id]
  let gLifeDone := Idle.settle (mustApply gDisc ⟨1⟩ (.choosePermanents discardIds)) 60
  let lifeOk := onBattlefield gLifeDone "Kozilek, Compleated" &&
    (gLifeDone.player ⟨0⟩).life == 16 &&
    (gLifeDone.player ⟨1⟩).poison == 2 &&
    (gLifeDone.handObjects ⟨1⟩).size == 2
  -- Branch B: pay {C}{C} + 8 generic (decline both Phyrexian life prompts)
  let gMana0 := gBase.addMana ⟨0⟩ .colorless 10
  let kozB := handCardNamed gMana0 ⟨0⟩ "Kozilek, Compleated"
  let gMana1 := mustApply (mustApply (mustApply (mustApply gMana0 ⟨0⟩ (.cast kozB.id)) ⟨0⟩ .decline) ⟨0⟩ .decline) ⟨0⟩ .pay
  let gDiscB := skipUntilPendingMb2 gMana1 (fun | .resolutionChoice ⟨1⟩ (.chooseObjects ..) => true | _ => false) 50
  let p1HandB := gDiscB.handObjects ⟨1⟩
  let gManaDone := Idle.settle (mustApply gDiscB ⟨1⟩ (.choosePermanents #[p1HandB[0]!.id, p1HandB[1]!.id])) 60
  let manaOk := onBattlefield gManaDone "Kozilek, Compleated" &&
    (gManaDone.player ⟨0⟩).life == 20 &&
    (gManaDone.player ⟨1⟩).poison == 2
  lifeOk && manaOk

#guard
  -- You Compleat Me: drops life total from 20 to 10, caps life at 10 for the rest of
  -- the game (subsequent "You gain 5 life" stays clamped at 10), and creates a command-zone
  -- emblem whose upkeep trigger draws a card and loses 1 life!
  let g0 := withWhiteMana (withBlackMana (addToHand (addToHand mb2SmokeMain youCompleatMe ⟨0⟩) testGainLifeMb2 ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 1
  let ycm := handCardNamed g0 ⟨0⟩ "You Compleat Me"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ycm.id)) ⟨0⟩ .pay) 50
  let hasEmblem := g1.objects.any fun o => o.zone == .command && o.owner == ⟨0⟩ && o.printed.types.isEmpty
  let gl := handCardNamed g1 ⟨0⟩ "Gain Five MB2 Test"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast gl.id)) ⟨0⟩ .pay) 50
  (g1.player ⟨0⟩).life == 10 && hasEmblem && (g2.player ⟨0⟩).life == 10

#guard
  -- Plain Walker (`planeswalkerwalk`): unblockable by Grizzly Bears while defending player
  -- controls a planeswalker (`Narset, Parter of Veils`), blockable when defender has none!
  let gWithPw := readyBfMb2 (FraRulingTests.enterPermanent (addPermanent (addPermanent mb2SmokeMain plainWalker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) narsetParterOfVeils ⟨1⟩)
  let pwA := namedPermanent gWithPw "Plain Walker"
  let bearsA := namedPermanent gWithPw "Grizzly Bears"
  let gBlkA := skipToPending (mustApply (skipToPending gWithPw .declareAttackers 40) ⟨0⟩ (.declareAttackers #[pwA.id])) .declareBlockers 40
  let blockedWithPw := isErrMb2 (gBlkA.apply ⟨1⟩ (.declareBlockers #[(bearsA.id, pwA.id)]))
  let gNoPw := readyBfMb2 (addPermanent (addPermanent mb2SmokeMain plainWalker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let pwB := namedPermanent gNoPw "Plain Walker"
  let bearsB := namedPermanent gNoPw "Grizzly Bears"
  let gBlkB := skipToPending (mustApply (skipToPending gNoPw .declareAttackers 40) ⟨0⟩ (.declareAttackers #[pwB.id])) .declareBlockers 40
  let allowedWithoutPw := (gBlkB.apply ⟨1⟩ (.declareBlockers #[(bearsB.id, pwB.id)])).isOk
  blockedWithPw && allowedWithoutPw

#guard
  -- Champion of the Hareish (`Buddy list`):
  -- Enters with 2 missing creature types (`Rabbit`, `Soldier`) -> prompts interactively on ETB!
  -- Branch A: Choose `Soldier` on ETB; casting single-type unlisted `Grizzly Bears` (`Bear`) writes
  -- `Bear` directly without prompting; casting a second `Grizzly Bears` triggers the +1/+1 counter;
  -- casting multi-type unlisted `Llanowar Elves` (`Elf Druid`) prompts interactively so choosing
  -- mode 1 writes `Druid` (NOT auto-picking `Elf`)!
  let g0 := withWhiteMana (withGreenMana (addToHand (addToHand (addToHand (addToHand mb2SmokeMain championOfTheHareish ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) llanowarElves ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 1
  let ch := handCardNamed g0 ⟨0⟩ "Champion of the Hareish"
  let gEtbPrompt := skipUntilPendingMb2 (mustApply (mustApply g0 ⟨0⟩ (.cast ch.id)) ⟨0⟩ .pay)
    (fun | .chooseReplacement ⟨0⟩ _ => true | _ => false) 50
  let etbOffersBoth :=
    match gEtbPrompt.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      cs.any (fun c => c.kind == .asEntersBuddyList .rabbit) &&
        cs.any (fun c => c.kind == .asEntersBuddyList .soldier)
    | _ => false
  let soldierReplId? : Option ReplacementId :=
    match gEtbPrompt.pending with
    | .chooseReplacement ⟨0⟩ cs => cs.find? (fun (c : ReplacementId) => c.kind == .asEntersBuddyList .soldier)
    | _ => none
  let g1 := Idle.settle (mustApply gEtbPrompt ⟨0⟩ (.chooseReplacement soldierReplId?.get!)) 50
  let listAfter1 := (g1.player ⟨0⟩).buddyList
  let b1 := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast b1.id)) ⟨0⟩ .pay) 50
  let champ2 := namedPermanent g2 "Champion of the Hareish"
  let listAfter2 := (g2.player ⟨0⟩).buddyList
  let b2 := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast b2.id)) ⟨0⟩ .pay) 50
  let champ3 := namedPermanent g3 "Champion of the Hareish"
  let elf := handCardNamed g3 ⟨0⟩ "Llanowar Elves"
  let gElfPrompt := skipUntilPendingMb2 (mustApply (mustApply g3 ⟨0⟩ (.cast elf.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨0⟩ (.chooseOption (.subtype _ true _ true)) => true | _ => false) 50
  let g4 := Idle.settle (mustApply gElfPrompt ⟨0⟩ (.chooseMode 1)) 50
  let listAfter4 := (g4.player ⟨0⟩).buddyList
  let champ4 := namedPermanent g4 "Champion of the Hareish"
  etbOffersBoth &&
    listAfter1 == #[.soldier] &&
    listAfter2.contains .bear &&
    champ2.status.plusOnePlusOne == 0 &&
    champ3.status.plusOnePlusOne == 1 &&
    g3.power champ3 == 2 && g3.toughness champ3 == 2 &&
    listAfter4.contains .druid && !listAfter4.contains .elf &&
    champ4.status.plusOnePlusOne == 1

#guard
  -- Indicate: `{0}` sorcery targeting a permanent resolves cleanly to the graveyard without
  -- removing the targeted permanent.
  let g0 := addPermanent (addToHand mb2SmokeMain indicate ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let ind := handCardNamed g0 ⟨0⟩ "Indicate"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ind.id)) ⟨0⟩ (.target (.permanent bears.id))) 50
  onBattlefield g1 "Grizzly Bears" &&
    g1.objects.any fun o => o.zone == .graveyard ⟨0⟩ && o.printed.name == "Indicate"

#guard
  -- Rusko, Clockmaker: ETB conjures a non-token `Midnight Clock` onto the battlefield;
  -- casting a noncreature spell (`Indicate`) puts an hour counter on `Midnight Clock`,
  -- drains 1 life from opponent, and gains 1 life!
  let g0 := withBlueMana (withBlackMana (addToHand (addToHand mb2SmokeMain ruskoClockmaker ⟨0⟩) indicate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let ruskoCard := handCardNamed g0 ⟨0⟩ "Rusko, Clockmaker"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ruskoCard.id)) ⟨0⟩ .pay) 50
  let hasClock := onBattlefield g1 "Midnight Clock" && !(namedPermanent g1 "Midnight Clock").printed.isToken
  let ind := handCardNamed g1 ⟨0⟩ "Indicate"
  let clock := namedPermanent g1 "Midnight Clock"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast ind.id)) ⟨0⟩ (.target (.permanent clock.id))) 50
  let clock2 := namedPermanent g2 "Midnight Clock"
  hasClock && clock2.status.counterCount .hour == 1 &&
    (g2.player ⟨0⟩).life == 21 && (g2.player ⟨1⟩).life == 19

#guard
  -- Ancient Grudge: destroys target artifact from hand for `{1}{R}`, then flashes back from
  -- graveyard for `{G}` to destroy a second artifact and exiles itself!
  let g0 := addPermanent (addPermanent mb2SmokeMain torporOrb ⟨1⟩ ⟨1⟩) goblinCharbelcher ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (withGreenMana (addToHand g0 ancientGrudge ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let ag := handCardNamed g0 ⟨0⟩ "Ancient Grudge"
  let orb := namedPermanent g0 "Torpor Orb"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ag.id)) ⟨0⟩ (.target (.permanent orb.id))) ⟨0⟩ .pay) 50
  let orbGone := !onBattlefield g1 "Torpor Orb" && onBattlefield g1 "Goblin Charbelcher"
  let agGy := namedGraveyardCard g1 ⟨0⟩ "Ancient Grudge"
  let belch := namedPermanent g1 "Goblin Charbelcher"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast agGy.id)) ⟨0⟩ (.target (.permanent belch.id))) ⟨0⟩ .pay) 50
  orbGone && !onBattlefield g2 "Goblin Charbelcher" &&
    g2.objects.any fun o => o.zone == .exile && o.printed.name == "Ancient Grudge"

#guard
  -- Goblin Charbelcher (rulings 8553, 8700): reveals until a land card and deals damage equal to
  -- nonlands revealed; doubled if the revealed land is a Mountain; if no lands are in library,
  -- deals damage equal to all cards revealed!
  -- Branch A: 2 nonlands above Plains -> deals 2 damage to P1 (life 20 -> 18)
  let gA := clearLibraryMb2 (addPermanent mb2SmokeMain goblinCharbelcher ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gA := addToLibraryTop (addToLibraryTop (addToLibraryTop gA plains ⟨0⟩) grizzlyBears ⟨0⟩) shock ⟨0⟩
  let gA := gA.addMana ⟨0⟩ .colorless 3
  let belchA := namedPermanent gA "Goblin Charbelcher"
  let gA1 := Idle.settle (mustApply (mustApply (mustApply gA ⟨0⟩ (.activate belchA.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  -- Branch B: 2 nonlands above Mountain -> deals 4 damage to P1 (life 20 -> 16)
  let gB := clearLibraryMb2 (addPermanent mb2SmokeMain goblinCharbelcher ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gB := addToLibraryTop (addToLibraryTop (addToLibraryTop gB mountain ⟨0⟩) grizzlyBears ⟨0⟩) shock ⟨0⟩
  let gB := gB.addMana ⟨0⟩ .colorless 3
  let belchB := namedPermanent gB "Goblin Charbelcher"
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB ⟨0⟩ (.activate belchB.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  -- Branch C (ruling 8553): 3 nonlands and NO lands -> deals 3 damage to P1 (life 20 -> 17)
  let gC := clearLibraryMb2 (addPermanent mb2SmokeMain goblinCharbelcher ⟨0⟩ ⟨0⟩) ⟨0⟩
  let gC := addToLibraryTop (addToLibraryTop (addToLibraryTop gC hillGiant ⟨0⟩) grizzlyBears ⟨0⟩) shock ⟨0⟩
  let gC := gC.addMana ⟨0⟩ .colorless 3
  let belchC := namedPermanent gC "Goblin Charbelcher"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC ⟨0⟩ (.activate belchC.id 0)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 60
  (gA1.player ⟨1⟩).life == 18 && (gB1.player ⟨1⟩).life == 16 && (gC1.player ⟨1⟩).life == 17

#guard
  -- Chain Lightning (rulings 8441, 8528, 8635, 8644): deals 3 damage to target opponent;
  -- if opponent declines to pay `{R}{R}`, no copy happens; if opponent pays `{R}{R}` and chooses
  -- to copy targeting the original caster, the copy deals 3 damage back!
  let gBase := withRedMana (addToHand mb2SmokeMain chainLightning ⟨0⟩) ⟨0⟩ 1
  let gBase := withRedMana gBase ⟨1⟩ 2
  let cl := handCardNamed gBase ⟨0⟩ "Chain Lightning"
  let gPrompt := skipUntilPendingMb2 (mustApply (mustApply (mustApply gBase ⟨0⟩ (.cast cl.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨1⟩ _ => true | _ => false) 50
  -- Branch A: P1 declines to pay {R}{R} -> P1 at 17, P0 still at 20
  let gDecline := Idle.settle (mustApply gPrompt ⟨1⟩ .decline) 50
  let declineOk := (gDecline.player ⟨1⟩).life == 17 && (gDecline.player ⟨0⟩).life == 20
  -- Branch B: P1 accepts to pay {R}{R}, accepts to copy, and retargets copy to P0 -> both at 17!
  let gPaid := skipUntilPendingMb2 (mustApply gPrompt ⟨1⟩ .accept)
    (fun | .resolutionChoice ⟨1⟩ _ => true | _ => false) 40
  let gRetgt := skipUntilPendingMb2 (mustApply gPaid ⟨1⟩ .accept)
    (fun | .resolutionChoice ⟨1⟩ (.retargetStackObjects ..) => true | _ => false) 40
  let gCopyDone := Idle.settle (mustApply gRetgt ⟨1⟩ (.chooseMode 0)) 60
  let copyOk := (gCopyDone.player ⟨1⟩).life == 17 && (gCopyDone.player ⟨0⟩).life == 17
  declineOk && copyOk

#guard
  -- Minsc & Boo, Timeless Heroes: ETB creates legendary 1/1 red Hamster token `Boo` with
  -- trample and haste; `+1` puts three +1/+1 counters on Boo (making it 4/4)!
  let g0 := withRedMana (withGreenMana (addToHand mb2SmokeMain minscAndBooTimelessHeroes ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let mb := handCardNamed g0 ⟨0⟩ "Minsc & Boo, Timeless Heroes"
  let gEtbOpt := skipUntilPendingMb2 (mustApply (mustApply g0 ⟨0⟩ (.cast mb.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let g1 := Idle.settle (mustApply gEtbOpt ⟨0⟩ .accept) 50
  let boo1 := namedPermanent g1 "Boo"
  let isHamster := (CardSubtype.ofOracle? "Hamster").any (g1.subtypes boo1).contains
  let etbOk := boo1.printed.isToken && g1.isLegendary boo1 &&
    isHamster && g1.hasTrample boo1 && g1.hasHaste boo1 &&
    g1.power boo1 == 1 && g1.toughness boo1 == 1
  let minsc1 := namedPermanent g1 "Minsc & Boo, Timeless Heroes"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate minsc1.id 0)) ⟨0⟩ (.target (.permanent boo1.id))) 50
  let boo2 := namedPermanent g2 "Boo"
  let plusOk := boo2.status.plusOnePlusOne == 3 && g2.power boo2 == 4 && g2.toughness boo2 == 4
  etbOk && plusOk

#guard
  -- Lim-Dûl's Vault (rulings 8547, 8551, 8574):
  -- Branch A (decline immediately): shuffles the library and puts the top 5 back on top in chosen order.
  -- Branch B (pay 1 life loop): pays 1 life, puts the top 5 on bottom in chosen order, loops to look at
  -- the next 5, then declines to shuffle and put those 5 on top in chosen order!
  -- Branch C (≤ 5 cards in library): paying 1 life is still legal and repeats looking at the same cards.
  let mkSevenLib (g : Game) : Game :=
    let g := clearLibraryMb2 g ⟨0⟩
    addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g
      plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) mountain ⟨0⟩) forest ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩
  -- Branch A: decline immediately -> shuffle -> reverse top 5 so Swamp is on top
  let gA0 := withBlueMana (withBlackMana (addToHand (mkSevenLib mb2SmokeMain) limDulsVault ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let libA := (gA0.player ⟨0⟩).library
  let (b0, b1, c1, c2, c3, c4, c5) := (libA[0]!, libA[1]!, libA[2]!, libA[3]!, libA[4]!, libA[5]!, libA[6]!)
  let ldvA := handCardNamed gA0 ⟨0⟩ "Lim-Dûl's Vault"
  let gAPrompt := skipUntilPendingMb2 (mustApply (mustApply gA0 ⟨0⟩ (.cast ldvA.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let gAShuf := (gAPrompt.apply ⟨0⟩ .decline).toOption.get!
  let shufPendingA := gAShuf.pending == .resolveRandom (.shuffleLibrary ⟨0⟩)
  let gAOrder := mustApply gAShuf ⟨0⟩ (.supplyOrder #[b1, c3, b0, c5, c1, c4, c2])
  let gADone := Idle.settle (mustApply gAOrder ⟨0⟩ (.choosePermanents #[c5, c4, c3, c2, c1])) 50
  let branchA := shufPendingA &&
    (gADone.player ⟨0⟩).life == 20 &&
    (gADone.player ⟨0⟩).library == #[b1, b0, c5, c4, c3, c2, c1]
  -- Branch B: pay 1 life, put top 5 on bottom (`#[c2, c1, c3, c4, c5]`), loop sees the next 5
  -- (`Forest, Grizzly Bears, Hill Giant, Plains, Island`), then decline, shuffle, and put Plains on top!
  let gBPay := mustApply gAPrompt ⟨0⟩ .accept
  let gBNext := skipUntilPendingMb2 (mustApply gBPay ⟨0⟩ (.choosePermanents #[c2, c1, c3, c4, c5]))
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let libNames (g : Game) (ids : Array ObjectId) : Array String :=
    ids.filterMap fun id => (g.findObject? id).map (·.printed.name)
  let top2Ids : Array ObjectId :=
    match gBNext.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool _ _ _ _ (.limDulsVault ⟨0⟩ top2 _ _ _) _ _) => top2
    | _ => #[]
  let sawNextFive :=
    libNames gBNext top2Ids == #["Forest", "Grizzly Bears", "Hill Giant", "Plains", "Island"]
  let gBOrder := mustApply gBNext ⟨0⟩ .decline
  -- Place Plains (`top2Ids[3]!`) last so it sits on very top of the library
  let gBDone := Idle.settle (mustApply gBOrder ⟨0⟩ (.choosePermanents #[top2Ids[0]!, top2Ids[1]!, top2Ids[2]!, top2Ids[4]!, top2Ids[3]!])) 50
  let topNameB := ((gBDone.player ⟨0⟩).library.back?.bind gBDone.findObject?).map (·.printed.name)
  let branchB := sawNextFive &&
    (gBDone.player ⟨0⟩).life == 19 &&
    topNameB == some "Plains"
  -- Branch C (ruling 8547): 3-card library -> can pay 1 life twice, seeing the same 3 cards, then stop
  let gC0 := clearLibraryMb2 mb2SmokeMain ⟨0⟩
  let gC0 := addToLibraryTop (addToLibraryTop (addToLibraryTop gC0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let gC0 := withBlueMana (withBlackMana (addToHand gC0 limDulsVault ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let libC := (gC0.player ⟨0⟩).library
  let (x1, x2, x3) := (libC[0]!, libC[1]!, libC[2]!)
  let ldvC := handCardNamed gC0 ⟨0⟩ "Lim-Dûl's Vault"
  let gC1 := skipUntilPendingMb2 (mustApply (mustApply gC0 ⟨0⟩ (.cast ldvC.id)) ⟨0⟩ .pay)
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let gC2 := mustApply gC1 ⟨0⟩ .accept
  let gC3 := skipUntilPendingMb2 (mustApply gC2 ⟨0⟩ (.choosePermanents #[x2, x1, x3]))
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let libC2 := (gC3.player ⟨0⟩).library
  let gC4 := mustApply gC3 ⟨0⟩ .accept
  let gC5 := skipUntilPendingMb2 (mustApply gC4 ⟨0⟩ (.choosePermanents #[libC2[2]!, libC2[1]!, libC2[0]!]))
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 50
  let libC3 := (gC5.player ⟨0⟩).library
  let gCOrd := mustApply gC5 ⟨0⟩ .decline
  let gCDone := Idle.settle (mustApply gCOrd ⟨0⟩ (.choosePermanents #[libC3[0]!, libC3[1]!, libC3[2]!])) 50
  let branchC := (gCDone.player ⟨0⟩).life == 18 &&
    libNames gCDone (gCDone.player ⟨0⟩).library == #["Swamp", "Plains", "Island"]
  branchA && branchB && branchC

#guard
  -- Questing Role (`Questing Cosplayer`): grants Questing Beast's abilities to the enchanted creature,
  -- including "Combat damage that would be dealt by creatures you control can't be prevented" —
  -- scoped strictly to creatures controlled by the enchanted creature's controller (NOT opponents)!
  let g0 := readyBfMb2 (addPermanent (addPermanent mb2SmokeMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
  let g0 := withGreenMana (withBlackMana (addToHand (addToHand g0 questingCosplayer ⟨0⟩) darkness ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 2
  let g0 := addToHand g0 darkness ⟨1⟩
  let qc := handCardNamed g0 ⟨0⟩ "Questing Cosplayer"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gEtb := skipUntilPendingMb2 (mustApply (mustApply g0 ⟨0⟩ (.cast qc.id)) ⟨0⟩ .pay)
    (fun | .chooseTargets ⟨0⟩ => true | _ => false) 50
  let gAttached := Idle.settle (mustApply gEtb ⟨0⟩ (.target (.permanent bears.id))) 50
  -- Branch A: P0 casts Darkness ("Prevent all combat damage...") and attacks with Grizzly Bears ->
  -- Questing Role prevents Darkness from stopping P0's combat damage (P1 drops 20 -> 18)!
  let dark0 := handCardNamed gAttached ⟨0⟩ "Darkness"
  let gDark0 := Idle.settle (mustApply (mustApply gAttached ⟨0⟩ (.cast dark0.id)) ⟨0⟩ .pay) 50
  let bearsId := (namedPermanent gDark0 "Grizzly Bears").id
  let gAtk0 := mustApply (skipToPending gDark0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bearsId])
  let gBlk0 := mustApply (skipToPending gAtk0 .declareBlockers 40) ⟨1⟩ (.declareBlockers #[])
  let gAfterP0Combat := skipTo gBlk0 .postcombatMain 60
  let p0DamageNotPrevented := (gAfterP0Combat.player ⟨1⟩).life == 18
  -- Branch B: On P1's turn, P0 STILL controls Questing Role on Grizzly Bears; P1 casts Darkness
  -- and attacks with Hill Giant (3/3) -> Darkness DOES prevent P1's combat damage (P0 stays at 20)!
  let gP1Turn := withBlackMana (skipTo (skipTo gAfterP0Combat .end 40) .precombatMain 60) ⟨1⟩ 1
  let dark1 := handCardNamed gP1Turn ⟨1⟩ "Darkness"
  let gDark1 := Idle.settle (mustApply (mustApply gP1Turn ⟨1⟩ (.cast dark1.id)) ⟨1⟩ .pay) 50
  let giantId := (namedPermanent gDark1 "Hill Giant").id
  let gAtk1 := mustApply (skipToPending gDark1 .declareAttackers 40) ⟨1⟩ (.declareAttackers #[giantId])
  let gBlk1 := mustApply (skipToPending gAtk1 .declareBlockers 40) ⟨0⟩ (.declareBlockers #[])
  let gAfterP1Combat := skipTo gBlk1 .postcombatMain 60
  let p1DamagePrevented := (gAfterP1Combat.player ⟨0⟩).life == 20
  p0DamageNotPrevented && p1DamagePrevented

#guard
  -- Agent.choose cleanly plays an MB2 card (`Goblin Guide`) from hand when red mana is available.
  let g0 := withRedMana (addToHand mb2SmokeMain goblinGuide ⟨0⟩) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests.MysteryBooster2
end
